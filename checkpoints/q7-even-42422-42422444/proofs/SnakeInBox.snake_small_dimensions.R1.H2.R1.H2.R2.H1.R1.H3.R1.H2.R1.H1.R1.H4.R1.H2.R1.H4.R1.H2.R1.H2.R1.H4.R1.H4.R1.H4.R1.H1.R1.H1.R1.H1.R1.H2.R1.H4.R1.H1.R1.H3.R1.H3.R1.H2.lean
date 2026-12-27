import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s28991 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506533) (lf 57349) (lf 57349)) (node (lf 837765199679471754) (lf 918836583665713196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939107644646129676) (lf 8486457149184428113996) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315497005)) (node (node (lf 253963) (lf 139646432804875) (lf 253963) (lf 253963)) (node (lf 105015777091763) (lf 1035930175722176564) (lf 105015777091763) (lf 105015777091763)) (node (lf 1744981) (lf 1103475377529241626) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 12282159251) (lf 1026937269984591883) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 1008916279908171830) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584816600607743361050) (lf 765688909446594572) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195139)) (node (node (lf 10625612834976808763408) (lf 123157785034776) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377215173) (lf 9372062984415078187066) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806307) (lf 7453340379872779288612) (lf 6778806307) (lf 6778806307)) (lf 3408183))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 918844280247222316) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 8412697198885266473044) (lf 5302214727) (lf 5302214727)) (lf 17114718439)) (node (node (lf 1695919) (lf 126450682724363) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 1035937872303685684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9002984002601856041108) (lf 134704671424600) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693419988130267224)) (node (node (lf 12550627475) (lf 125359358771211) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028272) (lf 9150566945342316298294) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 6272586620770541846548) (lf 14832853205) (lf 14832853205)) (lf 3211535)) (node (node (lf 11208532131) (lf 1144024264971190296) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 8486457142587358347328) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678058756990325784612) (lf 972878685722574886) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 1035944469373550636) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1117015867520909402) (lf 1712209) (lf 1712209)) (lf 974931)) (node (node (lf 11879587985) (lf 1026922976333217803) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 123159932780596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16577716375) (lf 7674512144379207122956) (lf 16577716375) (lf 16577716375)) (lf 2105565)) (node (node (lf 12684894357) (lf 105557411594264) (lf 12684894357) (lf 12684894357)) (node (lf 9445602264933327044768) (lf 8412580091001303466042) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 140202833862875) (lf 855785094336987158) (lf 140202833862875) (lf 140202833862875)) (lf 3490073)) (node (node (lf 55528894275589) (lf 1144034160575987736) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852101) (lf 9371981922920320254016) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526599) (lf 936853188446388286) (lf 131407143526599) (lf 131407143526599)) (lf 3342667))) (node (node (node (lf 352267) (lf 3490021387) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 1144050653250650156) (lf 12282388643) (lf 12282388643)) (node (lf 15101206729) (lf 9372063007504822370404) (lf 15101206729) (lf 15101206729)) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 123158724673543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356211759) (lf 7527109351664846848054) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564368585) (lf 6272631652368769122316) (lf 14564368585) (lf 14564368585)) (lf 140203773386943)) (node (node (lf 6375596059) (lf 119852807651352) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 8412670162993851039802) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025179297) (lf 8191093047033168429088) (lf 123710025179297) (lf 123710025179297)) (lf 3522857)) (node (node (lf 3288653861) (lf 116553870114860) (lf 3288653861) (lf 3288653861)) (node (lf 99739700883462732043010058) (lf 8412697192288196706376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274569) (lf 999907975907491910) (lf 7047274569) (lf 7047274569)) (lf 3277145)))) (node (node (node (node (lf 286731) (lf 3457383) (lf 286731) (lf 286731)) (node (lf 24741897609229) (lf 1026922976333217836) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 9150566957436944203852) (lf 121510062301381) (lf 121510062301381)) (lf 1648378493358686254)) (node (node (lf 647199) (lf 105557411659787) (lf 647199) (lf 647199)) (node (lf 105015777091735) (lf 918839882200645684) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 1103475378200330276) (lf 48933972254741) (lf 48933972254741)) (lf 2040055)) (node (node (lf 48929945346069) (lf 1117009263874179083) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200551866543) (lf 7822338321638029361206) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066907) (lf 909828289194442764) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 12953329823) (lf 900825483422728216) (lf 12953329823) (lf 12953329823)) (node (lf 117111747289221) (lf 8412616123096857378880) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 7453376408669798318116) (lf 15369789603) (lf 15369789603)) (lf 3391803))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 7449468967) (lf 1026930672914726956) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1026943874570682452) (lf 7449731143) (lf 7449731143)) (lf 17114718383)) (node (node (lf 3288473613) (lf 864791188308672523) (lf 3288473613) (lf 3288473613)) (node (lf 12886417590) (lf 981896874993221684) (lf 12886417590) (lf 12886417590)) (node (lf 14564352199) (lf 5534689831825006821388) (lf 14564352199) (lf 14564352199)) (lf 1153058410315284664)) (node (node (lf 120409073868947) (lf 1035953265466703883) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691389105) (lf 1117015865104990262) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101305037) (lf 6493992585651732906004) (lf 15101305037) (lf 15101305037)) (lf 3326223)) (node (node (lf 11476983971) (lf 1035940071326973976) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 8412697187890150195264) (lf 127007486189767) (lf 127007486189767)) (node (lf 134155788370116) (lf 7305766428382346068006) (lf 134155788370116) (lf 134155788370116)) (lf 3260741))) (node (node (node (lf 188423) (lf 2952986635) (lf 188423) (lf 188423)) (node (lf 12953460911) (lf 1026940568519524396) (lf 12953460911) (lf 12953460911)) (node (lf 1513254010252492816) (lf 9371972930014716657754) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 1007667)) (node (node (lf 1543675923) (lf 1144016568389681163) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 1144034160575987764) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108007568621060246) (lf 8781316788803793485836) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1810621)) (node (node (lf 846764701211852940) (lf 119852807585816) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 5033730115) (lf 7822320309438543102010) (lf 5033730115) (lf 5033730115)) (node (lf 15101321375) (lf 7231862351899992031258) (lf 15101321375) (lf 15101321375)) (lf 3293467)) (node (node (lf 125355399856260) (lf 139653010145304) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101532535098593321028) (lf 1008918480139419720) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 135805726941351) (lf 972886383511928902) (lf 135805726941351) (lf 135805726941351)) (lf 3211601))) (node (node (node (lf 1400971) (lf 105557411594251) (lf 1400971) (lf 1400971)) (node (lf 29140480991253) (lf 981884780365135924) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265082710607389065360) (lf 1103463281961631756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 991349)) (node (node (lf 10182981044251920580612) (lf 1117002666804314119) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823216705591) (lf 8486340043499488362550) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711885001) (lf 8781388846397831544844) (lf 16711885001) (lf 16711885001)) (lf 1153061708313116862)) (node (node (lf 10805829787) (lf 136347495333912) (lf 10805829787) (lf 10805829787)) (node (lf 97926090784102505085681668) (lf 8412697184591615311930) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890961617) (lf 101165808025632) (lf 123709890961617) (lf 123709890961617)) (lf 3375405)) (node (node (lf 1333122667527847972) (lf 136347495333932) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13758980291) (lf 1035951073020133448) (lf 13758980291) (lf 13758980291)) (node (lf 8121032777) (lf 1071978764487688286) (lf 8121032777) (lf 8121032777)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532859376786292772) (lf 918839882200645676) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 990906280989769868) (lf 1117015866581385292) (lf 990906280989769868) (lf 990906280989769868)) (lf 2089199)) (node (node (lf 1302673) (lf 116553870114823) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 1026926274868150324) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974708232082422267924) (lf 1103500666968145956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17114783927)) (node (node (lf 1269787) (lf 123159932780555) (lf 1269787) (lf 1269787)) (node (lf 7084410014100092207262) (lf 9371864823832450269238) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867162) (lf 1071957875780075532) (lf 999920078253867162) (lf 999920078253867162)) (lf 3547567)) (node (node (lf 15100813457) (lf 1035933474257109016) (lf 15100813457) (lf 15100813457)) (node (lf 7822338331541218279556) (lf 8043699256020504772672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859779) (lf 828755801064947750) (lf 1859779) (lf 1859779)) (lf 3211583))) (node (node (node (lf 2483200005) (lf 3375485) (lf 2483200005) (lf 2483200005)) (node (lf 12819243183) (lf 981896874993221676) (lf 12819243183) (lf 12819243183)) (node (lf 14966989007) (lf 8486529211176512684116) (lf 14966989007) (lf 14966989007)) (lf 17248690353)) (node (node (lf 5436219409) (lf 1026920777309929483) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 1117004865827602484) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967054487) (lf 6124985642184786214924) (lf 14967054487) (lf 14967054487)) (lf 1040507)) (node (node (lf 12684894363) (lf 1144039658134208523) (lf 12684894363) (lf 12684894363)) (node (lf 106115557171361) (lf 9150620988537844842550) (lf 106115557171361) (lf 106115557171361)) (node (lf 1810637) (lf 828753600833699860) (lf 1810637) (lf 1810637)) (lf 3277077)) (node (node (lf 15235113123) (lf 123159530078232) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278210) (lf 1026943873228505152) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1892455) (lf 999890383721447462) (lf 1892455) (lf 1892455)) (lf 3227975))) (node (node (node (lf 1179780) (lf 15032582151) (lf 1179780) (lf 1179780)) (node (lf 3691421747) (lf 126458870415404) (lf 3691421747) (lf 3691421747)) (node (lf 123709085573321) (lf 1035953273654001764) (lf 123709085573321) (lf 123709085573321)) (lf 111830139851395718072385586)) (node (node (lf 10403094675) (lf 1026926274868150283) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 139653010145332) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1777753) (lf 6272586616372495335436) (lf 1777753) (lf 1777753)) (lf 14093884496544902529118)) (node (node (lf 990895282450497676) (lf 136347495268376) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161584323) (lf 8486403096093294919738) (lf 14161584323) (lf 14161584323)) (node (lf 17114587355) (lf 7453250302382673575962) (lf 17114587355) (lf 17114587355)) (lf 3244321)) (node (node (lf 88859811120685952352403462) (lf 1117019159478976536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 9371864833728054919240) (lf 14027399367) (lf 14027399367)) (node (lf 1108016365720846502) (lf 114361558171728) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3342673))) (node (node (node (lf 9887797105876965343236) (lf 119852807585799) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1387172460461588500) (lf 1116992771199516724) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14698586323) (lf 1103478675124649996) (lf 14698586323) (lf 14698586323)) (lf 2040053)) (node (node (lf 116558232961156) (lf 1144024265844047944) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691405495) (lf 8043645207327418089526) (lf 106115691405495) (lf 106115691405495)) (node (lf 136904298930377) (lf 7453232280287582666764) (lf 136904298930377) (lf 136904298930377)) (lf 17249067233)) (node (node (lf 10671579287) (lf 954863182198259736) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 1035951072080609338) (lf 117111478853827) (lf 117111478853827)) (node (lf 8302034753247350751392) (lf 7674593222366639472676) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522861)) (node (node (lf 1400875) (lf 900819985864507436) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 9150611991234194735176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040681643) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 1026926274868150316) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 9371972922318135263308) (lf 5436465227) (lf 5436465227)) (lf 16040911055)) (node (node (lf 1433739) (lf 15032811527) (lf 1433739) (lf 1433739)) (node (lf 135802505322663) (lf 954873077803057204) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237829) (lf 1103500667370799146) (lf 121510599237829) (lf 121510599237829)) (lf 2039929)) (node (node (lf 10404369013426299748362) (lf 1035947770391609434) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 9371810785588483047582) (lf 9371900852629469298742) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6241869909) (lf 8781541968785162420236) (lf 6241869909) (lf 6241869909)) (lf 3244301)) (node (node (lf 1335331) (lf 123158724673560) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167501956) (lf 9150503900445091135552) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 59930430971941) (lf 882806693175001126) (lf 59930430971941) (lf 59930430971941)) (lf 3375425))) (node (node (node (lf 1351813) (lf 3473789) (lf 1351813) (lf 1351813)) (node (lf 16040452267) (lf 1144026463994478636) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 9371981933915436531796) (lf 16040714443) (lf 16040714443)) (lf 140753461969072)) (node (node (lf 14026940557) (lf 918836583665713163) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 1026937269984591924) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005383) (lf 7010429357724455305228) (lf 14967005383) (lf 14967005383)) (lf 1007709)) (node (node (lf 14832328853) (lf 1144040757645852683) (lf 14832328853) (lf 14832328853)) (node (lf 7121298999747529801888) (lf 7527136375461634375738) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1576329145188204574) (lf 101165002719252) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3227927)) (node (node (lf 3557138469) (lf 123159932780568) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 8486529200181396406336) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 972878686393663536) (lf 57731273252903) (lf 57731273252903)) (lf 3490121))) (node (node (node (lf 1638544) (lf 126450682494987) (lf 1638544) (lf 1638544)) (node (lf 3959873587) (lf 1117018059967332396) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 1144040764222718054) (lf 14027432137) (lf 14027432137)) (lf 2007219)) (node (node (lf 12013723795) (lf 918844284475113544) (lf 12013723795) (lf 12013723795)) (node (lf 1581245) (lf 1117019159478976564) (lf 1581245) (lf 1581245)) (node (lf 66526426767385) (lf 8781343810401557757964) (lf 66526426767385) (lf 66526426767385)) (lf 141304358887647)) (node (node (lf 4228128799) (lf 105557411659800) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8412634134196832010298) (lf 14161633475) (lf 14161633475)) (node (lf 17114587295) (lf 972862188887408666) (lf 17114587295) (lf 17114587295)) (lf 3309863)) (node (node (lf 126455515504802) (lf 102258474123308) (lf 126455515504802) (lf 126455515504802)) (node (lf 14564270277) (lf 8486457146985404858440) (lf 14564270277) (lf 14564270277)) (node (lf 57731273498697) (lf 891817186803892286) (lf 57731273498697) (lf 57731273498697)) (lf 3473749))) (node (node (node (lf 13758505101) (lf 125351036813323) (lf 13758505101) (lf 13758505101)) (node (lf 11437512784544503578662) (lf 954865381221548084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 134700107366420) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 10256524826167014998022) (lf 1035940071326973963) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691372719) (lf 9150449851752004452406) (lf 106115691372719) (lf 106115691372719)) (node (lf 51133398278171) (lf 7305676342096147333132) (lf 51133398278171) (lf 51133398278171)) (lf 17249018049)) (node (node (lf 14966579351) (lf 1035927976698888216) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182403) (lf 9150611983537613340730) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746396616225063072) (lf 828759099465662500) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3473717)) (node (node (lf 10994520702000933650442) (lf 1026920777309929516) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 42336231399437) (lf 9372062992111659581512) (lf 42336231399437) (lf 42336231399437)) (lf 15973564586) (lf 3375461))))) (node (node (node (node (node (lf 548869) (lf 3539301) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 954865381221548076) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 9150539935839179931724) (lf 114912724082885) (lf 114912724082885)) (lf 1957999)) (node (node (lf 385035) (lf 139647305891884) (lf 385035) (lf 385035)) (node (lf 101717107957927) (lf 1116994970222805044) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972369429) (lf 1103492969715548186) (lf 48933972369429) (lf 48933972369429)) (lf 7986798647)) (node (node (lf 12282224791) (lf 1026937272601968724) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309487) (lf 8412616117599299239990) (lf 105015911309487) (lf 105015911309487)) (node (lf 104576584825607806998102042) (lf 8781415867995595816972) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227907)) (node (node (lf 1297054836638023696) (lf 1026922976333217816) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 117111478853765) (lf 7822320312737077985344) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504023779) (lf 8191210142822503530532) (lf 15504023779) (lf 15504023779)) (lf 3424567))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 954873077803057196) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8486484175180238897236) (lf 6375989323) (lf 6375989323)) (lf 16040911055)) (node (node (lf 927837191354318986) (lf 136347495333899) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9076653869361651826838) (lf 1117002666804314164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 16443179112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775325369)) (node (node (lf 14698111123) (lf 126458870415371) (lf 14698111123) (lf 14698111123)) (node (lf 175926223028256) (lf 9371927874227233570870) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853197) (lf 7453178241490100633620) (lf 14832853197) (lf 14832853197)) (lf 3244303)) (node (node (lf 11476967587) (lf 954875276826345496) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347334) (lf 9150539929242110165056) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076771388835266596) (lf 999900283486847014) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3408255) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 1117009263874179116) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396576851988690042896) (lf 1144037465285181530) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 974899)) (node (node (lf 14027071633) (lf 1035930175722176523) (lf 14027071633) (lf 14027071633)) (node (lf 105016045559963) (lf 1026940568519524404) (lf 105016045559963) (lf 105016045559963)) (node (lf 16577519767) (lf 7969660049559096819724) (lf 16577519767) (lf 16577519767)) (lf 2105533)) (node (node (lf 12684894349) (lf 109955994976280) (lf 12684894349) (lf 12684894349)) (node (lf 9445602263833815416992) (lf 8486367067296275890234) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025195679) (lf 101165136936982) (lf 123710025195679) (lf 123710025195679)) (lf 3195163)) (node (node (lf 11074289796) (lf 125359358771224) (lf 11074289796) (lf 11074289796)) (node (lf 57729796874309) (lf 9372062987713613070400) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526567) (lf 972881985465417790) (lf 131407143526567) (lf 131407143526567)) (lf 3391821))) (node (node (node (lf 614411) (lf 100059182366731) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 837769590141796404) (lf 12282388627) (lf 12282388627)) (node (lf 123709085524113) (lf 9372063008604333998182) (lf 123709085524113) (lf 123709085524113)) (lf 1859763)) (node (node (lf 1220629) (lf 123158725222472) (lf 1220629) (lf 1220629)) (node (lf 69823350956087) (lf 8043618185729653817398) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711885013) (lf 7010501415318493364236) (lf 16711885013) (lf 16711885013)) (lf 1153061708850118878)) (node (node (lf 4228112407) (lf 15032811544) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 9150539925943575281722) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345490641) (lf 8781388857392947822624) (lf 141302345490641) (lf 141302345490641)) (lf 3195179)) (node (node (lf 7046750245) (lf 119852807651372) (lf 7046750245) (lf 7046750245)) (node (lf 12175202411205714526218) (lf 9150566955237920948296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 66527500738633) (lf 8781650087062056714310) (lf 66527500738633) (lf 66527500738633)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3309929) (lf 548875) (lf 548875)) (node (lf 59926403964965) (lf 1035930175722176556) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 9371927886321861476428) (lf 114912724033677) (lf 114912724033677)) (lf 1648386740299874350)) (node (node (lf 647215) (lf 109955995041803) (lf 647215) (lf 647215)) (node (lf 135802505339063) (lf 954868679756480564) (lf 135802505339063) (lf 135802505339063)) (node (lf 51132995510293) (lf 1103478676735262756) (lf 51132995510293) (lf 51132995510293)) (lf 16712130743)) (node (node (lf 48930482233367) (lf 1117009265149542484) (lf 48930482233367) (lf 48930482233367)) (node (lf 140200551866527) (lf 8043699250522946633782) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245001371) (lf 972878683977744396) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 15100813471) (lf 981890277923356696) (lf 15100813471) (lf 15100813471)) (node (lf 125907840311429) (lf 9150485886046581620800) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892579) (lf 8191264186018032074788) (lf 1892579) (lf 1892579)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 1117002666804314156) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1035951073825439828) (lf 7449862223) (lf 7449862223)) (lf 17248936145)) (node (node (lf 5435957261) (lf 918834384642424843) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 123158993141812) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564352151) (lf 5682263784414951669772) (lf 14564352151) (lf 14564352151)) (lf 9445854497302812229816)) (node (node (lf 8043618172539877081226) (lf 1035953267949748324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691323553) (lf 1144037462869262390) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843421) (lf 828752501322055700) (lf 1843421) (lf 1843421)) (lf 3178773)) (node (node (lf 12013854883) (lf 1117004865827602456) (lf 12013854883) (lf 12013854883)) (node (lf 15503794375) (lf 8486484164185122619456) (lf 15503794375) (lf 15503794375)) (node (lf 134155788370084) (lf 855775195645329446) (lf 134155788370084) (lf 134155788370084)) (lf 3342661))) (node (node (node (lf 319495) (lf 9328558104) (lf 319495) (lf 319495)) (node (lf 12953460881) (lf 1117012562409111596) (lf 12953460881) (lf 12953460881)) (node (lf 1513254010118275088) (lf 9150621008329054142554) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 811091)) (node (node (lf 1812111379) (lf 954868683447631936) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 125359358771252) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108004269683425430) (lf 6272568601973985820684) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 140753864720572)) (node (node (lf 990879889287708812) (lf 15032746008) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5033746499) (lf 8043681238323460374586) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 7453223280784909303834) (lf 140202833862863) (lf 140202833862863)) (lf 3326235)) (node (node (lf 15302172804) (lf 1035953265466703896) (lf 15302172804) (lf 15302172804)) (node (lf 114912455614661) (lf 8412634141893413404744) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407143297191) (lf 108864000032838) (lf 131407143297191) (lf 131407143297191)) (lf 3244369))) (node (node (node (lf 1663115) (lf 105562444922924) (lf 1663115) (lf 1663115)) (node (lf 1387172460461703204) (lf 123157516566580) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1728595) (lf 1103466580496564236) (lf 1728595) (lf 1728595)) (lf 958565)) (node (node (lf 83418980840614172431630340) (lf 1117002666804314123) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 96111964126363120197550110) (lf 9150422830154240180278) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622493385) (lf 6272640659568023879692) (lf 123709622493385) (lf 123709622493385)) (lf 1148553160883421374)) (node (node (lf 10805829783) (lf 139646432870424) (lf 10805829783) (lf 10805829783)) (node (lf 97926681079912863791333380) (lf 9150566947541339553850) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441489) (lf 828753601907441700) (lf 141302345441489) (lf 141302345441489)) (lf 3391789)) (node (node (lf 162734700544036) (lf 139646432870444) (lf 162734700544036) (lf 162734700544036)) (node (lf 14698520779) (lf 1117015866312949832) (lf 14698520779) (lf 14698520779)) (lf 13282196222757368004680) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 954868679756480556) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 990904631520952460) (lf 1144037464345657420) (lf 990904631520952460) (lf 990904631520952460)) (lf 1958095)) (node (node (lf 1433745) (lf 116553870114827) (lf 1433745) (lf 1433745)) (node (lf 105015642841239) (lf 1035933474257109044) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726246480931749908) (lf 134701181108260) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023655)) (node (node (lf 50031738740763) (lf 123159933182042) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588751548590) (lf 8043735279319965663286) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 999920078253801626) (lf 7453340366678639755276) (lf 999920078253801626) (lf 999920078253801626)) (lf 3383707)) (node (node (lf 15101075617) (lf 1116998268757737496) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 1008918479602548800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 828759099599880230) (lf 1859747) (lf 1859747)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 3391869) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 123158993141804) (lf 16040468655) (lf 16040468655)) (node (lf 16040730831) (lf 9150611997831264501844) (lf 16040730831) (lf 16040730831)) (lf 17181819088)) (node (node (lf 1187981) (lf 1035927976698888203) (lf 1187981) (lf 1187981)) (node (lf 16644571321) (lf 1144026463994478644) (lf 16644571321) (lf 16644571321)) (node (lf 16577667271) (lf 6272559594774731063308) (lf 16577667271) (lf 16577667271)) (lf 1007707)) (node (node (lf 14832378011) (lf 1117019159478976519) (lf 14832378011) (lf 14832378011)) (node (lf 106115557105825) (lf 9371981917422762115126) (lf 106115557105825) (lf 106115557105825)) (node (lf 1826911) (lf 828755799856988180) (lf 1826911) (lf 1826911)) (lf 3326229)) (node (node (lf 8338730055520019054755) (lf 1026937269984591896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1035951072483262528) (lf 1646665) (lf 1646665)) (node (lf 57731273482279) (lf 8781650069469870669862) (lf 57731273482279) (lf 57731273482279)) (lf 3260743))) (node (node (node (lf 13422952580) (lf 15032582155) (lf 13422952580) (lf 13422952580)) (node (lf 3959857203) (lf 136354475212844) (lf 3959857203) (lf 3959857203)) (node (lf 14027448521) (lf 1117018066946818148) (lf 14027448521) (lf 14027448521)) (lf 2023669)) (node (node (lf 12013707411) (lf 1035933474257109003) (lf 12013707411) (lf 12013707411)) (node (lf 846779546229620890) (lf 1035953265466703924) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426865737) (lf 828747003226963980) (lf 66526426865737) (lf 66526426865737)) (lf 14093884496544902529086)) (node (node (lf 990895282853150860) (lf 139646432804888) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 15235326147) (lf 9150485882748046737466) (lf 15235326147) (lf 15235326147)) (node (lf 14967070879) (lf 7674611231267590848538) (lf 14967070879) (lf 14967070879)) (lf 3277089)) (node (node (lf 127005875298467) (lf 1144040757645852696) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 8043735289215570313288) (lf 14564270279) (lf 14564270279)) (node (lf 1108012517094375590) (lf 999917876880851032) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375445))) (node (node (node (lf 81000834017446539126980612) (lf 119852807585803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 1144014369366392884) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1103472078591655956) (lf 14295916739) (lf 14295916739)) (lf 2007269)) (node (node (lf 1237015) (lf 981896874993221643) (lf 1237015) (lf 1237015)) (node (lf 106115691405487) (lf 1008911881861595190) (lf 106115691405487) (lf 106115691405487)) (node (lf 1117015867454554312) (lf 747674510937079820) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 17249067201)) (node (node (lf 12819095707) (lf 981884780365135896) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 1117015865373425722) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397716005191840) (lf 8191102056431446442020) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3375413)) (node (node (lf 32438747504683) (lf 918834384642424876) (lf 32438747504683) (lf 32438747504683)) (node (lf 1679437) (lf 9371972920119112007752) (lf 1679437) (lf 1679437)) (lf 15235375275) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 1204363) (lf 1204363)) (node (lf 3288719403) (lf 1035933474257109036) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 9150621000632472748108) (lf 5436465223) (lf 5436465223)) (lf 16040911023)) (node (node (lf 1695883) (lf 15032811531) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 981894675969933364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 1103500667773452336) (lf 119311307415701) (lf 119311307415701)) (lf 13872496543863466164312)) (node (node (lf 85232590957989897410068490) (lf 1117012562409111563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371806279240076607646) (lf 1008926175512969270) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869901) (lf 909804097522712588) (lf 6241869901) (lf 6241869901)) (lf 3260685)) (node (node (lf 2885984291) (lf 1026930672914726936) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 9371864829330008408128) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 891813892429758502) (lf 57731139018789) (lf 57731139018789)) (lf 3408193))) (node (node (node (lf 1613957) (lf 3506557) (lf 1613957) (lf 1613957)) (node (lf 12819226791) (lf 981901273039798316) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 9372062998708729348180) (lf 14966972615) (lf 14966972615)) (lf 17181573296)) (node (node (lf 1319057) (lf 954865381221548043) (lf 1319057) (lf 1319057)) (node (lf 11585104751532957909034) (lf 1035944469373550644) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14161600663) (lf 7231790286609372577804) (lf 14161600663) (lf 14161600663)) (lf 893021)) (node (node (lf 12684845197) (lf 1144050653250650123) (lf 12684845197) (lf 12684845197)) (node (lf 9445602264933595545776) (lf 7822284280641524072506) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12913288357382577569822) (lf 7674755343157132083220) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277079)) (node (node (lf 6778363941) (lf 1026940568519524376) (lf 6778363941) (lf 6778363941)) (node (lf 48933703852103) (lf 9150611986836148224064) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 101166881767472) (lf 61029808136231) (lf 61029808136231)) (lf 3162443))) (node (node (node (lf 1138699) (lf 126453166161944) (lf 1138699) (lf 1138699)) (node (lf 3959840803) (lf 1144039658134208556) (lf 3959840803) (lf 3959840803)) (node (lf 114912724066449) (lf 1144050659827368056) (lf 114912724066449) (lf 114912724066449)) (lf 2023651)) (node (node (lf 14161207443) (lf 954873077803057159) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1144040757645852724) (lf 1564735) (lf 1564735)) (node (lf 1549287205720621080) (lf 6272613637970259607564) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 141304358887615)) (node (node (lf 6375612447) (lf 109955995041816) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 9150503897146556252218) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 6125057710773940551712) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3408169)) (node (node (lf 126456052375714) (lf 105557411659820) (lf 126456052375714) (lf 126456052375714)) (node (lf 14564335817) (lf 9150539933640156676168) (lf 14564335817) (lf 14564335817)) (node (lf 7047274597) (lf 972881980096708670) (lf 7047274597) (lf 7047274597)) (lf 3490133))) (node (node (node (lf 13758472325) (lf 126450682658827) (lf 13758472325) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 981886979388424244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 1103472078725873686) (lf 1728659) (lf 1728659)) (lf 8121147495)) (node (node (lf 10256632915856673923078) (lf 1117004865827602443) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106115691372703) (lf 9371810780636921724982) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909840411) (lf 7453250294686092181516) (lf 52232909840411) (lf 52232909840411)) (lf 2105569)) (node (node (lf 14966841503) (lf 1116992771199516696) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 9371972912422530613306) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859683) (lf 855785095276511268) (lf 1859683) (lf 1859683)) (lf 3506485)) (node (node (lf 11745452195) (lf 1144014369366392876) (lf 11745452195) (lf 11745452195)) (node (lf 44535388872717) (lf 8043735291414593568844) (lf 44535388872717) (lf 44535388872717)) (lf 15168258218) (lf 3391845))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 26941055131661) (lf 981886979388424236) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 1008926176989364300) (lf 114912724082829) (lf 114912724082829)) (lf 69826438291535)) (node (node (lf 647179) (lf 100059182432267) (lf 647179) (lf 647179)) (node (lf 101717107957911) (lf 1144016568389681204) (lf 101717107957911) (lf 101717107957911)) (node (lf 46734814781461) (lf 1103472079396962336) (lf 46734814781461) (lf 46734814781461)) (lf 17114800375)) (node (node (lf 100066162565266) (lf 1035944469373550603) (lf 100066162565266) (lf 100066162565266)) (node (lf 105015911309471) (lf 9150485880549023481910) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610379350171) (lf 7453277316283856453644) (lf 122610379350171) (lf 122610379350171)) (lf 3252619)) (node (node (lf 1297071879269629968) (lf 1035930175722176536) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125907571875973) (lf 8043681241621995257920) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876195) (lf 8781505953182282924068) (lf 1876195) (lf 1876195)) (lf 3522871))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 981894675969933356) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 9150566961834990714964) (lf 7449731147) (lf 7449731147)) (lf 16040911023)) (node (node (lf 1187857) (lf 136348770959412) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1144024264971190324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002018649834291348) (lf 134703328591940) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 141303956054201)) (node (node (lf 14698373275) (lf 136354475212811) (lf 14698373275) (lf 14698373275)) (node (lf 175926222913568) (lf 1026943872557416502) (lf 175926222913568) (lf 175926222913568)) (node (lf 1810651) (lf 6051252713483388846100) (lf 1810651) (lf 1810651)) (lf 3260687)) (node (node (lf 12013838499) (lf 981896874993221656) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 9371900858127027437632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304034852) (lf 101166210678822) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 4362477613) (lf 1144030862041055276) (lf 4362477613) (lf 4362477613)) (node (lf 12396576851988690042896) (lf 8486529214475047567450) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1007715)) (node (node (lf 14027202705) (lf 1116994970222805003) (lf 14027202705) (lf 14027202705)) (node (lf 103916399648939) (lf 1035947767908483124) (lf 103916399648939) (lf 103916399648939)) (node (lf 1108007568621060294) (lf 8191020978444014092300) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 2007261)) (node (node (lf 14832377997) (lf 112155286667288) (lf 14832377997) (lf 14832377997)) (node (lf 1597507) (lf 9150449853951027707962) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 972859989864153110) (lf 15101321423) (lf 15101321423)) (lf 3244315)) (node (node (lf 15302172834) (lf 126458870415384) (lf 15302172834) (lf 15302172834)) (node (lf 57730333745221) (lf 7822338331533634011208) (lf 57730333745221) (lf 57730333745221)) (node (lf 127008828350631) (lf 104465953521726) (lf 127008828350631) (lf 127008828350631)) (lf 3490125))) (node (node (node (lf 1155211) (lf 102258474057739) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 900819985864507444) (lf 12550824099) (lf 12550824099)) (node (lf 14027399313) (lf 134700510175258) (lf 14027399313) (lf 14027399313)) (lf 1728691)) (node (node (lf 46732801155093) (lf 1026930675532202056) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823350956079) (lf 1008908583326662710) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272265) (lf 7453223273088327909388) (lf 15101272265) (lf 15101272265)) (lf 1153061708850118846)) (node (node (lf 6375596055) (lf 125351036878872) (lf 6375596055) (lf 6375596055)) (node (lf 55531042054213) (lf 9371900854828492554298) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025113761) (lf 828753601639006240) (lf 123710025113761) (lf 123710025113761)) (lf 3260715)) (node (node (lf 7046832167) (lf 15032811564) (lf 7046832167) (lf 7046832167)) (node (lf 12175256455500754599946) (lf 9371927884122838220872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032805) (lf 972888577166475338) (lf 8121032805) (lf 8121032805)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 1116994970222805036) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 1026943874033811532) (lf 121510062301325) (lf 121510062301325)) (lf 13503584176538181550126)) (node (node (lf 81605370723245044590002182) (lf 109960491499572) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107859607) (lf 981890277923356724) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 134702523777060) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114783975)) (node (node (lf 48930482233365) (lf 1144030862041055243) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551833775) (lf 1008918478931460150) (lf 140200551833775) (lf 140200551833775)) (node (lf 120410684874907) (lf 999900281742016524) (lf 120410684874907) (lf 120410684874907)) (lf 3449251)) (node (node (lf 123708011454623) (lf 123158187737112) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 9371846814931498893376) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 8781559996377811468324) (lf 15504007363) (lf 15504007363)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 3187075) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 1144024264971190316) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 1117015867118256212) (lf 14027448523) (lf 14027448523)) (lf 17248936113)) (node (node (lf 3288604689) (lf 981884783653765174) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 1026932871938015284) (lf 136352328261814) (lf 136352328261814)) (node (lf 14967054535) (lf 5903624713299868942348) (lf 14967054535) (lf 14967054535)) (lf 1121531563521802424)) (node (node (lf 10805797013) (lf 1117018059967332363) (lf 10805797013) (lf 10805797013)) (node (lf 141300197744817) (lf 8486529194683838267446) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832804045) (lf 7010501419716539875348) (lf 14832804045) (lf 14832804045)) (lf 3195157)) (node (node (lf 15235080355) (lf 1144026463994478616) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 9150566950839874437184) (lf 15503777987) (lf 15503777987)) (node (lf 1099004218327990436) (lf 8191246172719034187814) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162439))) (node (node (node (lf 581639) (lf 102258473893899) (lf 581639) (lf 581639)) (node (lf 105564995960976) (lf 1144034160575987756) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 9371981937213971415130) (lf 114912858317001) (lf 114912858317001)) (lf 811059)) (node (node (lf 1812127763) (lf 981890281211904064) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221098) (lf 126458870415412) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1108007568620961942) (lf 6051225687487578062860) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2089087)) (node (node (lf 990895282853200020) (lf 125351036813336) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 13356277955) (lf 1008916280176607290) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862815) (lf 828753601236353050) (lf 140202833862815) (lf 140202833862815)) (lf 3178785)) (node (node (lf 1368103) (lf 1117018059967332376) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 8486421118188385828936) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 1071965575314260038) (lf 135805189808295) (lf 135805189808295)) (lf 3260753))) (node (node (node (lf 1155085) (lf 112155286667275) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703188) (lf 1026920777309929524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6107603027) (lf 1103472078054785036) (lf 6107603027) (lf 6107603027)) (lf 958549)) (node (node (lf 14295408787) (lf 1117002668079775816) (lf 14295408787) (lf 14295408787)) (node (lf 96114251527134608588390430) (lf 7379562420672666271798) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136904298930389) (lf 828753600296828940) (lf 136904298930389) (lf 136904298930389)) (lf 17249067257)) (node (node (lf 12819112095) (lf 900819985864507416) (lf 12819112095) (lf 12819112095)) (node (lf 97926681115941660810297348) (lf 9371927876426256826426) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709622460577) (lf 7010510435711887654948) (lf 123709622460577) (lf 123709622460577)) (lf 3440941)) (node (node (lf 162734700625958) (lf 837769590141796396) (lf 162734700625958) (lf 162734700625958)) (node (lf 14698537163) (lf 1144037464077221960) (lf 14698537163) (lf 14698537163)) (lf 16040878283) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 11068532857727317475340) (lf 981890277923356716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990906280989720716) (lf 8486529206778466173004) (lf 990906280989720716) (lf 990906280989720716)) (lf 1958063)) (node (node (lf 1695889) (lf 119852807651339) (lf 1695889) (lf 1695889)) (node (lf 100617327796375) (lf 1116998268757737524) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400518164) (lf 134702523793446) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16577781943)) (node (node (lf 10404224882845061103626) (lf 1026940568519524363) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9371810785588751548574) (lf 1008922876978036790) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 990912328639266970) (lf 7453376395475658784780) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178765)) (node (node (lf 123708011454609) (lf 918844280247222296) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 8412634137495366893632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 792724800862027814) (lf 1876069) (lf 1876069)) (lf 3326271))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 11745452199) (lf 1026932871938015276) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 9371972926716181774420) (lf 13893198023) (lf 13893198023)) (lf 17181819056)) (node (node (lf 10805715085) (lf 864793387331960843) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 981901273039798324) (lf 1531963) (lf 1531963)) (node (lf 14564253847) (lf 6493920523659648335884) (lf 14564253847) (lf 14564253847)) (lf 1007675)) (node (node (lf 10403094669) (lf 1117019159478976523) (lf 10403094669) (lf 10403094669)) (node (lf 106115288670369) (lf 9372062982216054931510) (lf 106115288670369) (lf 106115288670369)) (node (lf 69825364451407) (lf 7453250299084138692628) (lf 69825364451407) (lf 69825364451407)) (lf 3162391)) (node (node (lf 1351717) (lf 1117009263874179096) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 1117015865776078912) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 972870984980430890) (lf 61029942616135) (lf 61029942616135)) (lf 3293511))) (node (node (node (lf 13422952580) (lf 15033524248) (lf 13422952580) (lf 13422952580)) (node (lf 3557187619) (lf 139653010145324) (lf 3557187619) (lf 3557187619)) (node (lf 15101206735) (lf 1144039664711090276) (lf 15101206735) (lf 15101206735)) (lf 2007267)) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 1117018059967332404) (lf 12953559227) (lf 12953559227)) (node (lf 48933972287513) (lf 7305604284502109274124) (lf 48933972287513) (lf 48933972287513)) (lf 14093884496544902398014)) (node (node (lf 2214846491) (lf 100059182432280) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 9371846811632964010042) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 7969759136447480545306) (lf 140202699612319) (lf 140202699612319)) (lf 3326241)) (node (node (lf 127005875364007) (lf 1144050653250650136) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 1008922878185996360) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870067985174806694) (lf 118759604682840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391829))) (node (node (node (lf 9887797121270329483274) (lf 15032745995) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 34638307581975) (lf 900822184887795764) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (lf 2007253)) (node (node (lf 30238247673875) (lf 123158993657932) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115691405471) (lf 8412580088802280210486) (lf 106115691405471) (lf 106115691405471)) (node (lf 1794139) (lf 8781397853597086302220) (lf 1794139) (lf 1794139)) (lf 2105593)) (node (node (lf 14966579355) (lf 123157516566552) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1144037463137697850) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746397716005126304) (lf 8781397866791225835556) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391797)) (node (node (lf 90067113590792198824411146) (lf 954863182198259756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 9150620998433449492552) (lf 44535388921925) (lf 44535388921925)) (lf 15973761226) (lf 3342687)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 4228259887) (lf 1116998268757737516) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 9372062994310682837068) (lf 6376005711) (lf 6376005711)) (lf 17114718415)) (node (node (lf 1433759) (lf 15033524276) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 123158724673588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 134702926594110) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693419988264583272)) (node (node (lf 12550660251) (lf 1117012563684425818) (lf 12550660251) (lf 12550660251)) (node (lf 1581121) (lf 8412697182392592056374) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 972854492306014220) (lf 6241820749) (lf 6241820749)) (lf 3326221)) (node (node (lf 2886000675) (lf 1035937872303685656) (lf 2886000675) (lf 2886000675)) (node (lf 12027628456416746422278) (lf 1008922877649125440) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304280644) (lf 909828290939273254) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440961))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 123159530078252) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1026943874973335642) (lf 16040714439) (lf 16040714439)) (lf 1007735)) (node (node (lf 1450129) (lf 981886979388424203) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957909018) (lf 1117009263874179124) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577716423) (lf 7305577262904345001996) (lf 16577716423) (lf 16577716423)) (lf 1711434936395595868)) (node (node (lf 14832328845) (lf 3490021400) (lf 14832328845) (lf 14832328845)) (node (lf 9445602264933595545760) (lf 8043645209526441345082) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101321435) (lf 972858890352525332) (lf 15101321435) (lf 15101321435)) (lf 3293463)) (node (node (lf 6778429477) (lf 1035947767908483096) (lf 6778429477) (lf 6778429477)) (node (lf 57729796874311) (lf 9371972915721065496640) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 972874283515314224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195211))) (node (node (node (lf 106507) (lf 136347495104519) (lf 106507) (lf 106507)) (node (lf 3959840787) (lf 1117019159478976556) (lf 3959840787) (lf 3959840787)) (node (lf 15101206733) (lf 9150621013826612281444) (lf 15101206733) (lf 15101206733)) (lf 2023635)) (node (node (lf 12013756563) (lf 954873081494143048) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 1144050653250650164) (lf 35738356244535) (lf 35738356244535)) (node (lf 12691900403601361141784) (lf 7453205258689818394636) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 140204310388959)) (node (node (lf 2080595991) (lf 112155286732824) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 8043735281518988918842) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025212113) (lf 7010501426313609642016) (lf 123710025212113) (lf 123710025212113)) (lf 3424553)) (node (node (lf 126456052433063) (lf 109955995041836) (lf 126456052433063) (lf 126456052433063)) (node (lf 972891882211819716) (lf 9371900862525073948744) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66527500755017) (lf 972885278631592004) (lf 66527500755017) (lf 66527500755017)) (lf 3539285))) (node (node (node (lf 918813498284261508) (lf 136347495268363) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437512780695877238806) (lf 123157785034804) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 134700241584150) (lf 14698569923) (lf 14698569923)) (lf 8121147447)) (node (node (lf 10256632915856606773254) (lf 1144026463994478603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117047) (lf 7527172402059630149686) (lf 140200686117047) (lf 140200686117047)) (node (lf 104576584825608357357961290) (lf 7969759128750899150860) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105537)) (node (node (lf 8191210140627843104918) (lf 900822184887795736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 9150620990736868098106) (lf 125907840344261) (lf 125907840344261)) (node (lf 6913040483) (lf 882806693040783396) (lf 6913040483) (lf 6913040483)) (lf 3522869)) (node (node (lf 12550791339) (lf 864793387331960876) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939109294114947140) (lf 1008922878454431820) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693645) (lf 3424613))))) (node (node (node (node (node (lf 155659) (lf 3424615) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 123157785034796) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 8412697194487219961932) (lf 112713566560397) (lf 112713566560397)) (lf 69826438291503)) (node (node (lf 385055) (lf 102258474123275) (lf 385055) (lf 385055)) (node (lf 105015777091751) (lf 900825483422728244) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133264076821) (lf 134700912672800) (lf 51133264076821) (lf 51133264076821)) (lf 16712130791)) (node (node (lf 18143619768341) (lf 1035944471856726100) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551866551) (lf 9371846809433940754486) (lf 140200551866551) (lf 140200551866551)) (node (lf 122610245066955) (lf 855785093665898508) (lf 122610245066955) (lf 122610245066955)) (lf 3260675)) (node (node (lf 10625612834976808763408) (lf 1116994970222805016) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377247941) (lf 1008916280579260480) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 882795693897973796) (lf 15369789635) (lf 15369789635)) (lf 3359035))) (node (node (node (lf 873787397950750852) (lf 3473785) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 4228243495) (lf 123158724673580) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 9371927890719907987540) (lf 6375989319) (lf 6375989319)) (lf 17114718415)) (node (node (lf 2214731789) (lf 139646432870411) (lf 2214731789) (lf 2214731789)) (node (lf 136902151184567) (lf 954875276826345524) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967054547) (lf 134704670769240) (lf 14967054547) (lf 14967054547)) (lf 1153058410315284696)) (node (node (lf 120409073901723) (lf 139653010145291) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691421873) (lf 1035951071812173878) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305045) (lf 6125057704176870785044) (lf 15101305045) (lf 15101305045)) (lf 3293455)) (node (node (lf 15235063971) (lf 1026932871938015256) (lf 15235063971) (lf 15235063971)) (node (lf 13490512067) (lf 1008926176184057920) (lf 13490512067) (lf 13490512067)) (node (lf 125909316706469) (lf 1071957877524906022) (lf 125909316706469) (lf 125909316706469)) (lf 3227973))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 35737416605713) (lf 123159932780588) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513254010252525584) (lf 9150612001129799385178) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 1007699)) (node (node (lf 1204243) (lf 1116994971498381370) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1117012562409111604) (lf 103916399583387) (lf 103916399583387)) (node (lf 999917878626533526) (lf 666609717644263436) (lf 999917878626533526) (lf 999917878626533526)) (lf 2007229)) (node (node (lf 12684796045) (lf 116553870049304) (lf 12684796045) (lf 12684796045)) (node (lf 4765294659) (lf 7527172404258653405242) (lf 4765294659) (lf 4765294659)) (node (lf 17114603743) (lf 6272613645666841002010) (lf 17114603743) (lf 17114603743)) (lf 3277083)) (node (node (lf 125355399856260) (lf 136354475212824) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333810761) (lf 8043699260418551283784) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941383) (lf 107764488405060) (lf 135805726941383) (lf 135805726941383)) (lf 3178833))) (node (node (node (lf 1269899) (lf 102263909990444) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 954863182198259764) (lf 12550824083) (lf 12550824083)) (node (lf 15101206673) (lf 134703328747588) (lf 15101206673) (lf 15101206673)) (lf 1108019663920054450)) (node (node (lf 46732801122309) (lf 1035937872303685643) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956063) (lf 8412553067204515938358) (lf 69823350956063) (lf 69823350956063)) (node (lf 16711950553) (lf 738667311682322444) (lf 16711950553) (lf 16711950553)) (lf 1153061708849987774)) (node (node (lf 6375858207) (lf 126450682724376) (lf 6375858207) (lf 6375858207)) (node (lf 55531042086981) (lf 1008926175781404730) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 855785095008075808) (lf 141302345490593) (lf 141302345490593)) (lf 3309867)) (node (node (lf 7046832165) (lf 125351036878892) (lf 7046832165) (lf 7046832165)) (node (lf 13893214411) (lf 1026943873765376072) (lf 13893214411) (lf 13893214411)) (node (lf 7047258185) (lf 972891875701358672) (lf 7047258185) (lf 7047258185)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 11068262641749675245580) (lf 1144016568389681196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 990906280989769924) (lf 1035951073288568908) (lf 990906280989769924) (lf 990906280989769924)) (lf 1958119)) (node (node (lf 1187979) (lf 112155286732811) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 123158187737140) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 1103489671851704356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2089207)) (node (node (lf 1261056275853262868) (lf 123159932780551) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 140200551833759) (lf 8412634131997808754742) (lf 140200551833759) (lf 140200551833759)) (node (lf 999920078253867210) (lf 101164465848332) (lf 999920078253867210) (lf 999920078253867210)) (lf 3514795)) (node (node (lf 12953329809) (lf 1026926274868150296) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167502018) (lf 7822338327135587500096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 972867686445547556) (lf 15504007331) (lf 15504007331)) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3219847) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 954875276826345516) (lf 11879702695) (lf 11879702695)) (node (lf 14027448519) (lf 1144037464882528340) (lf 14027448519) (lf 14027448519)) (lf 16040730801)) (node (node (lf 5436088337) (lf 123157516566539) (lf 5436088337) (lf 5436088337)) (node (lf 16644513974) (lf 1035940071326974004) (lf 16644513974) (lf 16644513974)) (node (lf 16577716441) (lf 6051198665889813790732) (lf 16577716441) (lf 16577716441)) (lf 1153058410180837560)) (node (node (lf 10805797005) (lf 1117018061242564708) (lf 10805797005) (lf 10805797005)) (node (lf 106115557171377) (lf 9371972910223507357750) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810645) (lf 7453223277486374420500) (lf 1810645) (lf 1810645)) (lf 3227925)) (node (node (lf 12013887651) (lf 981901273039798296) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 9371927879724791709760) (lf 15503843527) (lf 15503843527)) (node (lf 134155788124324) (lf 972868785957175334) (lf 134155788124324) (lf 134155788124324)) (lf 3211591))) (node (node (node (lf 13490069637) (lf 105557411430407) (lf 13490069637) (lf 13490069637)) (node (lf 1466419) (lf 125359358771244) (lf 1466419) (lf 1466419)) (node (lf 14027448525) (lf 9372063002007264231514) (lf 14027448525) (lf 14027448525)) (lf 679987)) (node (node (lf 10134659219) (lf 123158187737099) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221082) (lf 136354475212852) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568218308758) (lf 6125012663782550487052) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 69826438225983)) (node (node (lf 990895282853200012) (lf 126450682658840) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 13624713411) (lf 8412616119798322495546) (lf 13624713411) (lf 13624713411)) (node (lf 14967070927) (lf 7231889373497756303386) (lf 14967070927) (lf 14967070927)) (lf 3211553)) (node (node (lf 6912663591) (lf 1144039658134208536) (lf 6912663591) (lf 6912663591)) (node (lf 119311039013063) (lf 9150503904843137646664) (lf 119311039013063) (lf 119311039013063)) (node (lf 1108016365720846534) (lf 972891881070067792) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3293521))) (node (node (node (lf 9887652990688889487364) (lf 116553870049291) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363716796102272647188) (lf 1035927976698888244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1745107) (lf 1103475376589717516) (lf 1745107) (lf 1745107)) (lf 958517)) (node (node (lf 14295408773) (lf 1144024264971190283) (lf 14295408773) (lf 14295408773)) (node (lf 96114251522628260181950494) (lf 7527136373262611120182) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136903762026697) (lf 7305658327697637818380) (lf 136903762026697) (lf 136903762026697)) (lf 2105599)) (node (node (lf 14966595743) (lf 918834384642424856) (lf 14966595743) (lf 14966595743)) (node (lf 97926681115943860034904068) (lf 1026943872825851962) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9445746397716005191888) (lf 7453232293481722200100) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457325)) (node (node (lf 162734700625956) (lf 864791188308672556) (lf 162734700625956) (lf 162734700625956)) (node (lf 14698504387) (lf 8486529204579442917448) (lf 14698504387) (lf 14698504387)) (lf 16040878251) (lf 3244383)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786243596) (lf 123158187737132) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (lf 17114718439)) (node (node (lf 1302667) (lf 119856096297012) (lf 1302667) (lf 1302667)) (node (lf 105015642742935) (lf 918844280247222324) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 1103478677137915946) (lf 119311307530437) (lf 119311307530437)) (lf 2023607)) (node (node (lf 10404368998033136959498) (lf 1035947767908483083) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9371810785588751483038) (lf 8412670160794827784246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1810525) (lf 891789699013197836) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 1008911880453079184) (lf 954873077803057176) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 8486421113790339317824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520101) (lf 855785095410728998) (lf 59930162520101) (lf 59930162520101)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (node (lf 12819226795) (lf 1117004865827602476) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 9150621005030519259220) (lf 14966972619) (lf 14966972619)) (lf 15973613744)) (node (node (lf 11879456909) (lf 900822189384204346) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115739) (lf 123159530078260) (lf 34638576115739) (lf 34638576115739)) (node (lf 16577667223) (lf 828743704692031500) (lf 16577667223) (lf 16577667223)) (lf 1007725)) (node (node (lf 12684845205) (lf 1117019160754192486) (lf 12684845205) (lf 12684845205)) (node (lf 141300197630113) (lf 7379562422871689527354) (lf 141300197630113) (lf 141300197630113)) (node (lf 1576312102422429726) (lf 855785094202769428) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3211543)) (node (node (lf 3557072931) (lf 1144030862041055256) (lf 3557072931) (lf 3557072931)) (node (lf 48933166964805) (lf 1144037463540351040) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029942616103) (lf 855785096081817648) (lf 61029942616103) (lf 61029942616103)) (lf 3342663))) (node (node (node (lf 1638532) (lf 125351036649483) (lf 1638532) (lf 1638532)) (node (lf 3557187603) (lf 1035953265466703916) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556937) (lf 1117019166458445926) (lf 123709085556937) (lf 123709085556937)) (lf 2007251)) (node (node (lf 10403111059) (lf 1144019866924613643) (lf 10403111059) (lf 10403111059)) (node (lf 1548475) (lf 1144039658134208564) (lf 1548475) (lf 1548475)) (node (lf 66526426865689) (lf 7453178237092054122508) (lf 66526426865689) (lf 66526426865689)) (lf 14093884496544365527102)) (node (node (lf 2214846487) (lf 102258474123288) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1008918479199895610) (lf 15235342531) (lf 15235342531)) (node (lf 17114587343) (lf 909828290133966874) (lf 17114587343) (lf 17114587343)) (lf 3260711)) (node (node (lf 100067236438178) (lf 100059182432300) (lf 100067236438178) (lf 100067236438178)) (node (lf 14027399365) (lf 8412670170690432434248) (lf 14027399365) (lf 14027399365)) (node (lf 66527500755045) (lf 1071975470918910040) (lf 66527500755045) (lf 66527500755045)) (lf 3424597))) (node (node (node (lf 112709673787525) (lf 125351036813319) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437260579116744491030) (lf 918836583665713204) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794259) (lf 1103500665894404116) (lf 1794259) (lf 1794259)) (lf 2023543)) (node (node (lf 84022336846697872777953286) (lf 1026932871938015243) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200686117051) (lf 8486367065097252634678) (lf 140200686117051) (lf 140200686117051)) (node (lf 52233044189211) (lf 828755799320117260) (lf 52233044189211) (lf 52233044189211)) (lf 17249018081)) (node (node (lf 12819095703) (lf 1026920777309929496) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311491) (lf 8486529196882861523002) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397715736690848) (lf 7453250307880231714852) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3424565)) (node (node (lf 10994466657705893576714) (lf 123157516566572) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 44535388921869) (lf 9371981927318366765128) (lf 44535388921869) (lf 44535388921869)) (lf 15973761194) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 1144019866924613676) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1008926177526235220) (lf 7449747535) (lf 7449747535)) (lf 17114718383)) (node (node (lf 1695903) (lf 125351036878859) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 1026930672914726964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406036) (lf 134703329247300) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693419988264583256)) (node (node (lf 14698143899) (lf 1144034161448697946) (lf 14698143899) (lf 14698143899)) (node (lf 35738356162593) (lf 8486484158687564480566) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 1071933684510949388) (lf 15101305051) (lf 15101305051)) (lf 3162383)) (node (node (lf 3422904355) (lf 1117002666804314136) (lf 3422904355) (lf 3422904355)) (node (lf 98531217785703672605851654) (lf 8412670166292385923136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 936849888703545382) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881))) (node (node (node (lf 11074117765) (lf 3359103) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1026937269984591916) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 1035951074228093018) (lf 16040845519) (lf 16040845519)) (lf 974947)) (node (node (lf 1712273) (lf 123157785698362) (lf 1712273) (lf 1712273)) (node (lf 11585104751532957843482) (lf 1144030862041055284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14966907031) (lf 7453151215494289850380) (lf 14966907031) (lf 14966907031)) (lf 2105589)) (node (node (lf 10805747853) (lf 102258474057752) (lf 10805747853) (lf 10805747853)) (node (lf 9445602264933595480224) (lf 1008911882130030650) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025195727) (lf 828753600967917590) (lf 123710025195727) (lf 123710025195727)) (lf 3326231)) (node (node (lf 55528894341157) (lf 1117012562409111576) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745223) (lf 9150620994035402981440) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214755541699262988326) (lf 882809992917844030) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244363))) (node (node (node (lf 221195) (lf 136348770959384) (lf 221195) (lf 221195)) (node (lf 12550856883) (lf 1144040757645852716) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 9371981942711529554020) (lf 14027432081) (lf 14027432081)) (lf 2023603)) (node (node (lf 14161240211) (lf 981894679258415176) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956091) (lf 7379535399074901999670) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101272277) (lf 6125057699778824273932) (lf 15101272277) (lf 15101272277)) (lf 140204310257855)) (node (node (lf 4228112411) (lf 116553870114840) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1008922877246472250) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 7305649331493499338784) (lf 123710025179345) (lf 123710025179345)) (lf 3457321)) (node (node (lf 1035927981531652258) (lf 112155286732844) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663051) (lf 1008926176720928840) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 972886378143219782) (lf 8121032807) (lf 8121032807)) (lf 3178841))) (node (node (node (lf 139275) (lf 136348770959404) (lf 139275) (lf 139275)) (node (lf 11437512784544503480342) (lf 1026922976333217844) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698569875) (lf 1103472078994309146) (lf 14698569875) (lf 14698569875)) (lf 8523800679)) (node (node (lf 10671546515) (lf 123159530528852) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117039) (lf 7822320307239519846454) (lf 140200686117039) (lf 140200686117039)) (node (lf 104576584825608357357961242) (lf 8191120057635816423436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17248821441)) (node (node (lf 1318945) (lf 981886979388424216) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 9371981919621785370682) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778806339) (lf 101166076461092) (lf 6778806339) (lf 6778806339)) (lf 3359031)) (node (node (lf 12550758563) (lf 900822184887795756) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947084) (lf 8412670172889455689804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315693613) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p28991 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4702449f8cea127a2d7c6730b5d16b633985ac894b19d425244a18cea128224ec6750939128e33a84a28d5319c435446ab8ce21aaa7a5c6871d11387e01c8e1e9c4b00ec7124f49847e3b6a7a3c16b1d693cae02f8f2a9e8b16440134f438ef21dbe409876e9e831bec31d414b82d604120a4c14b0d92052279fc4e91c613c8e0b58f2283f301840af82b903f204520c0c0ad03011d1e01a80b300a107e63a381f89e7b156c79dc4770a291e4e30887658dde1ba23a3c7650e8d0d063f9879286730d0436183388f831e5c3e04f398072390279bc06702ea3c9a79ac1bd1c051c961d584ca811b0234392880d0fe214da3b1c76303f13cce01c80549e6300d47134f2f8e4a0232796c0391c4d3cae06581149e53031421780a29e4f0314792c43101453c8e08280151c4d1cc6406873083030c7c0c04f1588c218ea38fc08d1e2a1c7a790c7430f5d3c7e3d787bd905e1ef278ec069045a028a78dc22f01453c6622e863a9e2f057c02f80cd04ea1c1278ac82d0f8e1112394c72901193c4e367853a85df1b3c177470b8e160e8a788c71f0119205e41a88170ca10bb636782ec9e1f1ce43a24ebf8022023475f87008ecf1fcc3b347a7903a1e9a3dbc7970f6d3c360d181c28e431c840464f0b866a0aca70ec08d0892387438f4f09846618ca0fac2b903e93c1e77681e90ebe209a776c6691dd939ee12283248ebb39ec3ae4f0585be0c82781c16502c63a5415e8f0190861e2641a87889dff1ce43a84765901a1d9277ec7d10f2e1c7277dc0b704993be6411879c9def00fc0a84ef58d3a3bce35e8821106a20ca3afc8130ebd3bc60488ec48e1f1c3c3ed4eef845e3ab2776c6790d391f9e41a87e69dd719f434e827903ca0c82740c2410c0618d23c3ce810f0d208e41288228e4f1c9c0464ee988c215e23eac8350fa93b9e337825304d93b961908e859d0a1e1a771c45d0c713b86129826a9dbf175c7014edd84b20ba415e483f908220fc74a4edb8866028a76cc43f0ab53b463378ed09daf05dc14481049da3094c7684ed580961c943ab808d0c0a07420fbc1f70ec7023475f87629da7157c26540f9809203e2382c0490e093b461358e7705793b3e42087869d9b027c18d4ea18cde09ac749869c8e2f20bc38b46d59d421b523fcc6691d423a52389c713107e39f2384c6510e121fe2765c19306853b2601a803702a11c2e3db808d0e161ca2391c72301191ec640e87b09d8f0d2c1d24ec5806e0142761c06b085a028a39cc81d0e711c1604687230e0a1ce407e4735905a1cd275cc0491d713b06406874681ef057407b4743905e1d0a3d6c82d0f593afe41787209d7b1d340c14eb183020234758874c9d7702441264eb9819a3ade04687230e0a1ce407c4eb5819e041239dc73b101a1d5a759c74f0e5b20bc396475987a21312384c8411029072e3848758838b071400b81ca8257019c06b812a9d6320b438f4eaf8122024c18d4ead8342075a755c23b1d5306840ec4ea780323a9601281c29c2300ec7084ea38da63a8641f8713106320c435e4df980ce04aa18ac6791bf10c4e18a809d06253a7e37786170dc91e1633a837b0a5a1272388c7110f0939de73b87869d3b19d427186aa835706ac0d686669caf0b642988e568d4f19c427786a68e1f1c3c4144e9b8cea1b2a74cc07908293a5e33d85dd0d353a5633c8e7c9cd339a43c34e9390421dd641a87748e1b208c386879d06413a4612083209d1f1a2c7324e8d8d1619c437c82a70d553a2e34b8e898ce21bd43534e879c66009a742c7130f313a0e34086d49d031c4c3cc83229cff0c8c13d87990eff21043bf4e7d8d621b523bbc777064639ee386879c9cf320fc73bc8410ee539d629786ca9ce709b471ac6bd1c6a1dda34fc6690d3d39c637c8e649cdf09440e78278903320643284e6d88be18e23ebc8250fad39ae34286e48e831c3c3a047d38fa61f9642087e49cd3210440f4e6781820932732c6710d4d398e0c985789cc31c343c1827a9cbf20943bb4e5d867e396e12582490145396629880790322053a72bc18f00f2053a704c6551c11395616c86ca9ca708dc1004e518a460fac20745a98ce616a2727c6ed0d51393634082e304f1392e00a8023072139260d281a305a5391e0d182009c8b0bdc1674e43897e12e40704e41817a0142266c35509991ab634486ac9c7f1a4c1d84e3d8f6638ee406873a9c7319ac2d28e378d7a1ff471ac825106d38ce0d281a70ccd38c634486a680a7030c1ed80529c5f18cc31d82331c5b10fc0514e2b8a521042714c65b0cc21322357c6f90d5d389e05d80509c4b02ec1ec80528fd720b43f54e238a521052710c6710d5d387e05e80549c3b20b43e344cd80d610d41f844c7899a197426345638ac615743654e1b8992131c3498e189c1f01ac1a78e0e9c3310bc1e58e17869a0ec270ac4310ab5384e21783d10761384605f83d700a5383e201842d07e1383635e8321106620d43cd4e0b8cae382616c8e078a621b2a27ec4fd0d7a1f9442088309c0b06a41004e038cd21a742cf8e0190421fee41a87fa9bff1acc28d86011bfb084435e876f102620e26fdc5290d9511462288463014537e634e86d31bef207c6fac841107d37ce334867d0d3d37c62398475004d37be334869f0c8609aa6f6c6b504b20b7415d4deb839e07a234dc6690d35) (ReplayFast.packedGroup 6 0x40be3c58e5f1dcd166629582d70b322414814c6750fd31bec3654599a00624e433c805f00c63f6423687e91cbe208c3eb82710d3a124c0da859906be16bc494500f8ff2245c0719003127219a4358805f00c620c440a87e51cbe1404327900e8ff311dc81489230a3e400c49c86690d6220c47678fe11186234c09287f90a661442814c4771246147c29e85110a1e40a449486730df604dc36550298bfa40a2816c5ff125240ae2c285f4a0530fac47c48d385b6147c801893905ae0494167865904be1b2c45986ff05c6234a7f0c05f00c23f82813c19306794096127900ea0470b6c16750218a460fac287501f8a4a0494288501d8d8618ca80dc52f0939406602f80631fb211b43f487d7091d405e8018939202b19e434f501390421a7a808c6fd0d95400e3779002a01f09b4450500d86be1672805c0ef094540262c48587004d401e092900588ee1442801c9230a8e18447aa4fd98a323f62800c61f0c3a028c7fc84670ae93ffe30f80a29ffb3be41914ffb89be15ca7fcc1910316028a7fbc4d10d3d3fd60bf85749fe7017c03185170a3e149c48b8fd912093fc616d83229fdf24a42ff887a9fdb1af431e869e9fd706e410a4fe98b0a16aa7f3cef30d353f9616b88c29fc718443724fe191423f7e12982c089df13bc7444fdd9de61a7a36fc6df059d3f6e218846701453f6623685009faf00540e14fd58a4614527e9c043038d3f4638b87ae9f9f05bc0618f249f9b01244168e3d01f93f2e2c585f49f931c9c1a082ea8aef14ac0a9454f8a9e11dc28745058d8214142ae855b0d1e1b922b8c5770d8215c2196c32d0d953f1e3338e33004e161c0e44fc588ee147c29e850e8287050c3654fc385ae0b4a7e0c3db00b13d162c98f448b8f17042e386669f7f1a443714fbd8dee1b2a7ddc5470add1d8e030822305721d8a7dcc529081d3ede1a88390866f0cdc19986ca9f6b10bc1d84fb381e214bc0a74fb188de12727d7ce890565362e7a182109b13362c21d8d889f5b10743dd4fab8aca065a7d4c68f0de2151c3734fa782f20412313c6270dc53e9605e8ec49daf3b5c7d1c01500a13e862c285a89f3f18442fc4f93862e0c6416b8f929f3b15f42d14f9b814211a27ccc6f30dc93e5e29686ca9f2b0ae40af81149f27097c1694f918462093217ac2f501453e3e118817b1e4d3e360bd8f7e9f17162c2fd478588de1e127c4c34707393e1e30980a29e9305dc7a44f858b620ec23a7c18300e21c5c3a74f8386a20e527c0c51d0d793dfe11f8e2c9efb16142fd4f7b8e5e1c627bcc25305753dde1fd80709eeb0f6402b4d1b8a5a127a68acd150b72346a7b9c7351ea13dc613587750f360c827b7c0f91c7600427b6c34d07213dae01283928007000c1ce4f6983063bfe77f80f89ecf02bc75e4f65891203a27b1c6c30c753af63dd8ebc9ec303e478781169ebf1fcc3054f5d856a0c427adce330391385e21e8e169eb300e40284f57868e0e7a7aac68f0dc53d4e0bb8eb49ea3057406680f89e9f00ac0374f3f86fa16a278bc4590c753c4e71b85a29e2302e4205807c9e071ce407c4edd8d7a1e7c191435186a60d4433346db847e1b6c18c4ed58de21a3c2a386e29da31dfc3b94ec78a361fda75cc0bb1d893a0e06184688f8b0ff43e288368eaf1d5c71d80fc9c631a5c15242a38d2e0a720fcc0cb03f10a6e14d865f0545210606680fc907b058475c46d58d621b5241dc2291da920e60ae8f0283f3088c0fc41f580c207d241ac41d089120ce2158f12905f089c78b482d88463b1a3fcc6b10ff10c563588314904b19c471846ad8ce21ab240ec6b51da1206635a8edc9027010c0e148118d623a0a281c6b30a05168633585a08b4719ac2d1411580be0452039c05d00e5045e02f81168237017c08d43a1809a0e821cfc04d073d01be02e806e87c7018c1f1439d809a0e721d2c04d07490e8e02683a283a3012c0e840fd809203f207dc04901f50f8603183e080e30174038407580ba01d2137c66f04dd09b6337826c84e319bc13844918cda124224ac66d0929124e3368492891f19b4247426b8cde09aa1f2c06307c91a76334869c8da31ac436842bb8d6a0aea280c6b30a0113fe35984fe85831ad416042bf8d6a0afa15ec6b505791a8633486a0891b19b424646d38d621b4a36bc6b10dad046602f81188b4b19ac2d2459d8cd616722cfc66b0b3d203e3388f3e901b209440c4807904a201a3c1c8250f051ff641287fc8fef20d441947c3906a1f0a3b5c8350ed51c0e40e87028e5f207439747bb905a3c423d0c82d0f751e7e3d0879e8f1f1e843c7477d8f421df23b8c7a10ee11d863d087608fb71fdc3ed47c58fee1f123dcc7f70f71202640988088fff204c3ff470790821c1a402c84110091e5e3cb88108feb1e5c3fa47e38f2e1f8a3e8c7970fa11eae3cb87aa8fe71fcc407480b8fe6202a3f8c80d0fe11f8640687e08ea720343a94701905e1c023d2c82f0f491af641e86bc906f20ec35e483390661af240dc8390d79205641b86bc8ca3206c3284707902a1942008c70700211c0e38180108e031c040084f4d8572057c11182ea81ef033402480f69e5705547954ee18cde3b82353c6870d4d3a763448e9c9ca701a47294e4f8ce2393a723c0691c8d1abe33886ae87e301ac1f8407d80ca01f22d5c6730b55080603482009c0b)) (q (ReplayFast.packedGroup 6 0x44a63088634a24f14943655125a1323b9a727c6851c9d448e2c185d2a243014400b81d6a23f17c42f985ce9cff05740af8e7ea23b0d1c1db839ca237406c0785101806a44027bac03b1ee9446621e83b0a22f1bbc3135115813e02540cb51138c46162c2e75111880e443e1a783f0a21b1a4437245098a1237e2885c2d71c0d442627d811a85df059c11582ee90830574420510780920594393510588f20d6c333510384420742880c0b300a943fe1c680430b5943f62f68666a18f151c76a8fa90de2137c81a9089218e15bc7a3829308de19d4262849d1c3217043334feb85aa3faa87dc8210ff6167287cc2d50d9543de30b868d0dc543d633d869aa1e711bc878c6970ccd43be01b8056a07f0d9481f84910c96193c2d190b304d940fe3ec87dd0ffe1df481f50ed8c9a09ba84ec6410c864272875c52b0ae9425634882fd212943a623b850f2082133a873c16d20ad439633c869a890b192c24285a2a08b16147be90450be9438e1f58412a1c3160c2d44ff38b5616a40238ff2a1bf1a5c262437386e60e1401350dd8bfe06ec1228216a1b70b8c1914f8b80d601a47c550ab8cde42aa86cc1cf1b49435e2c190d58756174a869c68721a31be435450cf902a397c1354e9f8d1a3a7a866c1bb0b49432e37c90c98d121aa2853c529214d431e23785470d1e1322862c4570af142f603580691efa019400f80132179194632887db0919430e032801b0026019c0788150a17714bc16c90baa183180c36950a58a3e429285fc2db1f5142f6209841108ae0e5285dc675202142e613690b78efa20ac34f50b58b3e42ce3ff8778a163094413650a385b2019403390a2a15f11bc392c6930e4940d62939034a15b19a417483149257177c2f2892aa15738d477050a990421dd477050a780d6019422e8410a14b01ac03385410a25428e2958193029d4286047801300a1427e236848ea12f01ac0338521212d4276247909b84da42663be87dc9f67019400d801300ce3ecc0a4509788e2145284ac6f30dcd424e40d87ff0b39424603580691f3d423633e908c9cc33984422508fa11609ea83fc77d20fd423613d869f21171c4441550898a8e15ca79dc06b00ce3cea843c67d04b209b4768827aa10b20dc24650838d920d0a840c6110c7141fe415869ca0fb08d40d481d8a0f708bc7545079808201f283bc1af0362199a83ac0c1066a0932212c425069616ec1d250738b760e8a838c06308461eea837c67f0da541b6060906b82da028a834c0c120cf05bc0514e47845a391a41fc83f103d4196700869ca0c7415c051806705a5418633e869a8d5719a47798df284ff0aa4355427784ee190c13f505f87ee01c282ec04301e1416e2e581de822b05740668114a0b308c41884f6580663d9282bc069046e028a0a2c72f01d1050e0a28142a0ab03746fc4eb780923ada829c047004d414637886e2a09f163434a8666a09b10a42da839ea097028404a81d9002e0152820c435208141260b982cb046e0c42823c2cb1ca5410e16d81f1059940b605b807c9fdf397c3ce4feb85e2097c166493585d237cc6fb8e7c925308c418d492386863e3c2bc49178afa167a482c6f90d9523e629386ca9143149c24e48598d16166637a86a885830b042cc89350dea3fba160c9230b3224d4160891709a213b442c89050a32406407288a0918708dc18c487b88e21272160c2c10a4a410a160c05f00ba018416b887b1142230c12982c10f1a1dbc7f585ff0c0224a447c83eb1fd23df481690458472391a821c599126a40ce3389032a0830d541d8503f84de0e6632685a2871f0e3c00c8398a0671bd43655003817201f27f9c34f07213fbe2cc882512693f86128877d04d520de3ed8836927305fc2b947f98a4211c424f45998ff2208480189391dda16642f289288ff31fe42cc8fee8ff3400c49c86690d621fdc49186fb0fce3fcc3c487f9122e1464482867520651fe649186fb0fce3fcc3c48fe10d96195c33a87f9120a147447c503d8d621fda81dc7d50ff6167481cc64b0919100628e8367080140d623784df093d166649186fb0b3220843f389231fe619cc365859910421e247f050339fc21b2a7f2c47109453f867f08fe4a0630b7c15f50178ce61fa27fbc12502a13ba634b829e8b33166449148b388de12822ccc599116614ac7748ff7120a40c480b4ff787021292774d003127219e47fb48e78df63ba2469c25105c609ea459d003127219e4473869f0b32134426989050a4e1e16237849e8b331e1448b88b3120a40cc469846b0cc211fc23e8599125240d44109016a06b038c02d87890faa3f8424888c306be0b5c09285ad00863924013459991a611ac81985991166241428e88f912461e1448b80e3206a20843ea849106be0d9447384571ca11fe63c48fe10ff1234e2cc89230f0a245c28b9003127240d4410881f0f1237d47f088c3024a234c28890378a663a5281ad017206722cc482903189ae2162812c3870b59403e1f58fc491671e1448b84710b32145c07188a1124640c446181250a7a14423fcc8c3024a0fac28a47858b32145c071805b0a36146449188f9120a19d407680ef10b222843c288210eea409413682511166137c2378697093a199c1a88593004d1e1680189390cf21a7c26884d90f0a239a2ccc0e312461fe448b900f1142166446190319fc2) (ReplayFast.packedGroup 6 0x18ea842c66d21094a9e16b9032a54b06fc89ed13d1be54a0e16b812525054a8e22e8574a54311742b7529f88b218ca94ec47709894a6e34286e2a5331a0c33585d71de94a5e2788e88a4eb19ec93a5295848218da949c0bd04994a460df928f84a209aa8f2c52505ae47928b2d1650d7946e637a86329ddf45448a2863723723bba946c2d512094a2e0df8270a513407431a822f250f0314126528588c218ca941c5112503195c3654fe19fc21af293fc2d504be0bc4167527d9002200c3be87db24f749ec13750f58bae43d291bd09d246d49ee32784929c03467470090e4a40340ec9005279885a10e431c5277837a245a242c485091949d62eb869ca4e71dec3be87db0d7a191c249527186ce49be2fe90faa4db0c1c34886e6a4d719bc7ee526980760f72933c25f060a0b32932ce370b3d44f6128913ca4c71a4c3335261a4521a7a92fc0ed004d49765f384d91385496e3478666a01714b41c4900aa4b319a43358ad4a4af04b42b952558dda47ea929c2e3241d4946011801901e1493e0108df8a49b038c136524b84a209ba22dc45b01454926072826c9f7b19c47de524785663232922c68105c61b4a921c45d0df618ca920c6930ba939de73b8f789cd30b7c7768e691ef148fe3ed8800a47b3b9c7498eec86b70d6c1a785a8a41b4834422523b9cf21b4a91cc37d21c148de34f91f790421dd43ea91f6a46b44f435052058d624812919c8210d4148c62c1922c906f20dc249522f83c216f2916c6870b9d48ae72f8270a453452c4105227804e099c912c47b0ccd1f4e23687d31fb1488e06b84c68fa71f4c2465221a076208290fc101243b11ec070521b8bc6457a90cc0b10e3d3cd62f28f34a42f1bec2ba52158ca61b2a8dec3ab2379241633889049fbf3f7c73b8ee0907f20fc34f521385be2de2387c70f091948461bf8414a2ab45546f9520f9ffa37ca906c8231dd9482e334866d157948260b480a2a40f0e2c20a52058fee2084776520385be2072900c82121c947fe410869aa3fb125484c8270a3f71a1437351f985d2206478086d2a3ef123c327826ca3eb1ac433c8fdca3e73bcc3504a738cf219f4539518982fe462249ac68112693da60ad8f688ec7057c3b150fb8bae43ea037c0ad00dd43662ef90d8a3e3107429c450582ea14127e6c1651f9920e635888389eff01947bf5177819645da039c02d00e51c060258700a3df08bc890510982c24422871c52321c543ce33a90f2a0e710a48394f7781563dda836c23120d9422637890889e2b1bec78a41f5844607d241ac0af106920ce0b38832905b013441643158cd20c528f3c52523cd47b629091d4a34f05d48d350bd8a5242f2863c68f218d416e11e905aa3d70b8c40850078a4a401a80cc5192031391616a8e44a3d316ec16051cd8de64732284c1750a11456e376915aa1ef1bbc87b4e6b8dda39aa702c2351c09479e0928512a3cb0494288866505a5478e2708fb0a3c3017c0308fdea3bf10fc11c80a2a3bb06fc10a51db81c609c28ecc4eb0add475e0c990eaa3ab04948d851d384be0a728e8c53d09ca15ba8e7c4eb08e222828e6c2fd2219472e2ed81bb0bfe245a8e4c22f03b9471e2ed81bb0bfe07ac48b87fb0eb53e663478f98a38b0b5c16651c38342076a8e0c6630ba50e861a383a0a37f10fc0bd86e10ab5440e0ce9102a37b1a3c23b8551098946ee37886e6a3731a542c185cea36f1a5c25f82a0a36b30dc1b38c1a8a13037c2844f7f81663dfa8d9c3db220146c62388510a35f163c01351ad8dfa18e28d5c31b06320b5416951a981be14346fc4fbf862e3efc18851a7886e142c2ad51a58b220fa42fa511b80320d3c88d51a3819e0a1408251a18d26173a8cfc22f03b146762fe859ca1f719ec2be90fb0d39466e2be85d70d3a20843fd88170d6e16728ccc53102a5465e33a867109e5465629784a2a3271464236848ca317208428c846d231546463688df70d3d463e0719034a31b1bbc3714eff8306055c0648efea2f318341949178a3171f54246518981c605228c3c6ef0d9546160ab9183819203e28c0c16501f145fe2018e0f0ff20e42037c20d00dd3c0e29184108ad7032478145698ad215aa8bec0af03051c06030819d0e0145ee01580a700e145e63668318a2ef00ac0744f7b8056029c7bd51758cc2128a8b9c46f094515ae2b586caa2e314c4251516f8d26133a039c20d00e545b63ea8490a2d71e7c19051698f5e1ef63de83e2888f1ca43e88446a2cf1fd429b51658efa09c28b1c5ff037e09c48b0d0b30b49457e41f8eeca2bb11bc450515b8d0a39920c3c10b02ae061a8acc12504be0b3a8abc519213d42de85b8ee6a2ab20843ba90b0a2a71a2427386f71cc91c3e387869aa2a3160c2d5514f8cc2196c265514d8dfa43e28a5c77504e1452633986caa28f19e436851458d26162c2ea514387d617d28a0c2df1d2944fe16b831687c30d2c1f0513d904244ee3ba826aa27306f477051378dfa39527bdc0711ef603a289ac6f5219144ae16b912aa19b17fc86651338f5a0e72868c68b054e43427b8c0e5092939c63448e709bd309447b84de3a16609aa6f0c6891d1136ce37c880e8eaf1d5c0e84db185b2065a6d6cde11b6236b42da8db29bc337a46f085b71bc537a62dc85bb1bd144c61718811225f0c84896c79f108d44ae29281250299))) (q (q (ReplayFast.packedGroup 6 0x1df44148def15a150762999146a46b316ca0e8c2ea317491416f8ae4a0df41bc62b42f58d420bd48c59234a83f2ed45ce84d3170d50762698bec9d2f2f0c5e08b8d174a2ebc8c58e96a8370b7c15d5419808a03c2575c2e305be2baaa0bc525023e145206ac7831089034e06980d50ccd5056159829ca82714942874e779dc20b7c73b5411a1523bb29c4d38924891d8e0ce8762a81f2cfc770877d10561a74776867b178150360e78c56a81719cca04c52b0fd1501e23f8510a80b134c55f53398d3a3bb499c520d85ba37a28a3d20d228d500e166811d0db548d691a8abe85eb48d456442f385e60bd2a00c9c109aa2f929ffc95f09b22a629fed3fd09a6135c4a153fd944613644a353fb8d2617429fcd16104d54fde2658fa709894c0e0df9302a7eb049428a53f3937e146c4d553f185660a6a9f7ca5d037e2b62585c5190a3a2c2a9f6c52b27d70b5c3f4516b848a45aa875c53321d54fa61188318a76b4ed474f53e7860e3a7a9f2c2e306414f2e1b393caa7c7151c87b50c589ca43129f0c541203d4f7e27288e69f771bc47dd50078a7a401a9eec0e5207d4f6e16b93d98a5640ca9ebc4f111cd4f563459296a70f4e1c10b53d3a25a1b4a9e8d3d10a32146c60153d1984a147460453cf8a66485a9e6c2d70616047416753cb86ca2f3a9e4c3630bce4332184c3090c3e1b92374c54b0dd14006378852b20021b8a9e3c51916354f1637e8e5b0685433e33590cea6034c042cf51af8b1a46ba9c6c5ff27194f0e3e887549fdb19ac7f653c188da408e410881f0fce37d481184fe907f19e441f53bf85ae04949df9006a71b19ac0df88150ffa397c138826b01c619349c684a2a77f154c46153bd89c21e129ddc24104214ee61d583dca76f1dac3cd4efd9dfa110a7f6c1bf1fd94ed6377861721ee18d49d9cf8f0c654ec637786e4a75f1bbc88648178cfa205a9d6c1f104214eae1b190faa7530d9c1b28bc8a74f1bd49c753a58756451295ad2b5185d4e8e03d9198a7430aa4727539f8a2e40ca924c25124914e760df9394a7370b5c9b152d5837e4b529ccc11102990f262f383c921994e5e2718784a72b06f44f55393837e4e461228210a71f1a242718e64a25f0914897538d86be168a9c5d1eb271339e4947522b837e48ac10a53878ee2200a8e3c1cf238d4e1605d815288b73fbc136444d889a116a867c1bf219d4e0e2ec8916a70342cc2d1537f837e40fa9a8c0e526a11ee61b28a96879320043dc83c8a6fb0494994537b817601629bcc367232648fc2d2537781ca426a9bac5a926e7011c0e153718d3e37dc369536f813e11a29b6c2391f3111e623c925aa3eb19a48fa536b8dea203a9b4c4790ccd4d9e39687aea6cb01040a853638a4a40ca9b0c35f23254d7e1b985a8a6bb16ac2d4935b808e3a96752839091870b4c46182cea6b3091489853578a6240ca9a5c5832695397616b8e5ca6ab18742298632a1ab1a4c86a5353847a075a9a8c2511ce548de26b9236a6970eac8d04c05980a4d2a72ec11d026639729a7c0e5133d4d360a68151016a01f28e9c2f123a54d2e5fe851b183d3fb67f6877d04d619243218fdca683177c9a053498aa2401a9a3c2d70a624c5299fd33f138d4d16269934389ae2662387c64f0c861c3a9a0c5e917b1481e298807b240d4cfe26a8bea9e8f094433e82789c373d1c70d533d8a32310299dc1b914794ce633d8adaa66f09141905335959e2a742698ab6a1b32bcc86c8bb2a66714645d3533180ce4c923e9c5190fa54cbe13382cca65b19e433e867b16654cae21b843925354ca616b931d059e4c9e0b6814ca3e719a48f95325859e0b440348266a647019c03482d0a64311bc92d426784ca099c013531f80ce01940a84e738cde39ca98ec14d02a202d40cb4fed90563fb298dc2cd0bde199a98cc0e91d66060a98bc6f305ee1b9a98ac673230d4c4e33c90b8a49b063c19f51d38d2e474a235c46b0c9e4932988d12f0da54c3e0dc826aa61b08f42e9530b8ce6442a926d24d094548ae915876ca613097c18382cca60f06e4947526b8cfa49aa809c6b320254c162c185aca5371bb494d53039dda44ee70188210c9a44ea980c6431bc548a691486a0a5ff42cc48b52fd8bfe43ea97bc5ff25ed4bee2718f4aa5f3310428d8c10a5ef06fc7f052f58d2a163c3334ac19556146c56052f38a5a01ec1c48414a3af1bf48eb52f18cd23f72977cb930a362e9a976c6ef22153f9e3348fe6a5d7097c87952e98a4211c424e87f9069e4b9e0228392a5cb038c85852e383722952970c52108e2011c02184a2a0473a5408890229fc319bc7f052df85c6383296ec2451c194b6e33886f522154b6661491cb14794b5e338825f0d16199a96ace5f251d4b4e37e8632a5a319bc3fb470d8e1a1a72967c1bf259b0b8c6f452cb8ffe472a964c5ff0fed3a662988e98a58f146428e8c06a58b146428e8aa8a5871fcc3da52c183ae175295fc0e5091d4af63fe879ca57714ac2b752b98a624532809c46d2109205e1288817202540ee1b3903aa56f14645604c058a32147460252b58a32310a91bc0e5246d4a8629492a0a567197c33185cea3df02f48f7509ba1361252958c51d10354abe093830b0a2219743734805900a207a7f8c17f1fe14ab62ff92ab837e3b7e2be867b1dbd3a4616d8e90a553180c94a4f099e12) (ReplayFast.packedGroup 6 0x41fa2d6d16b28fa0bd4268947322024ca485e887b283e4cd48c484770b0a16b40da945f16e54626a0f933529163bb4410882b0eea1e243cf9189267542f685e935aa653510c8b5c2f50b0a4ca42d48387246a4ca4a3982f528fa44041c5838706ee50c499f941f29163bb4415879f00d60b5c13394a1059a45aca195329a8fa51cc2c285a926524d6a9aec2530c61462691e825328a2462431842f585ea481e7d090bd871a015a17ac2f50b0a51cc880935d217a1174715920707ce19cc37d85ab1e12070c7fc9456a6bb16149ae544f8ce6502416b94438b0a510c2d5543985be47929adc58526b616aa8f2c1b9289d3f1e101832085eb16142d491e528fa0bd4a398387071a4ca4a1c8c5b08e2425c2c286730b563f5c9ba8fc70cee1a7c410877525c72dd49718ad0a8730bd41c3943896db1acc35a8b6ca8d33c34a2ec60f0bed511e1018f78a3cb0bd42c294470b0a16a48f282f528fa51cc9948bb50b0a50e42388b73159e5174a2fc2df1cee480c77081f102221dcc2fb85111bea513630185330dad50e61c69438a3cb161417a91e5288f0e1c2d451e58b0a47942d45443a08a5184a2f81a328d14796a3e901528e60bd499491e5071a207c6fa85850ce650e42d593751e1a17dc3019371248a0b7c8788ae4a87352147f451e5a8fa51cc17a91e5202a20849948775167e51045475329871a0de416b943100d64ca41339461024a0b4a8f2c5850b5216141c68a170b564dd478694850bee180c8c893710a664794879870ea65301ac0ff8267284637bc24d9328a81f38149fd5341a08a3fa2927c06700d20b4a8b5c2db266d44be3618152a0df0b7c99b47d3985a147460842f585ea51f42c2948d0b5616a41ef8ff307d606d49ba835f008e3c342fb860f0fa62b7461d92b5288e03944ea47d38c061f4c8378bb5225e0b7c5b9512fa91e2ed2837ca0d143a50e416f944c8fa70b5c16682d305b60444837916b225e1f4a8c4c11123111f4e5d187d3175945ae52187d314953a5e9278200982730bc28e8c129bdf01aca364b858ab6469c5b2c17b059d1f7636186348e1f0b8c16f89ec8c630b7c15e42f58c6251f42c2948d0b5616a47f981b526ea0d7c1c5840307d6070c786863b0c6e068436186030c1e1c3c16d82cd170a37bc3ee82f52886094c5b24b8585b60d7c0da90150cf2207c6fa8b85292a462a5c2d01510421f54a078b8523264d02387d371256a3a5c6f786a105ea45ac3874b6596da464c5b254a183fe009c090814f1fe24c92a4fc53320094b8e9718ee0a93b023c04c824c8e1f1c3c52254979e2243c2a03c123280d43c623b90f0a90f3cf4289547f814251fa318d47328fa1614a3b90d9049a117c90386310c5a16ac78685f68c6351cca3b910128fa161486c824d08be10541af841107d6399c75d930b293218c42d581b51fae37bc3ee8df92886052407192288c6351cca3b947d0b0a4364126845f26165264a4386730d9618c480a8679103e37d480e8603292e462a86cc22d046617da318d47328ee161486c862d0c6216ac2fb92071e194366a3994772616526486c549b87d65232a4cc58522a2183c72385f6a1b351f4a4c82ab23924362a4cd47d28e651dc98594870b0a525e2d5937520f6525634b9414a8ef161433994770d9618b47f9902aa8ef0b5ca3b5493845a0802a48c1cf1755523e897906ea6df02449b7547ba8f63fa2a46c5850b5651bca18548ba682134c2ef8be8a91309140f74ebb813a3aeaa3bd4771fd1521ea1e8f90a90b3c34a305483a8c252047864b858bd22e12a40c58528dd51fe04a824c9eef00bc7bb547d8dfa0b6433994730d9551ee822947b28bd4dd633181a526e951ee3099279205551e60b880d7020951de2c28ff3208951d60b98df89faf00847eb54738b0a14c42928fe928c251c6786946f808e16a2a36c34f004d51ae5a684d316bd51a60508200a8cf073c61554658c161e5c3ca546381f2001c3dd54618b0a17dc2fd861328bf0d6c1f8545d94a606e4567545b8dfa0b648a4545986b20fc23bbc77704d5482e337920aa8af485ca1d8578a8ab08ec0ec545388760ec2a07d40f151d234e34088d2966b2e0416e8b34a8a30b7c191544da89a0c548378843108e1dd43cf94511dc22dcaa28d33713d1513691a944d0d42298456e8b81289f4cdc7f78ee0a89b208441587750f3e0c84a268ee1048a283aa26c24513d5374e6e986cf1bad3b469478ed111a5512e08f8510a89303b4994c1212651423e33c908f20292be634a8f110ccd2bae5758af8a88f2b748fe8c3aa88b0b7c56f5443957e464c564542183723f7a742c2df266e3a1415f41e9837207a299dd421267551060dc8ee0a87f2e8c16f8b62a6772adc99d8ee116bd45ae8b5882aa87b024c0488316a877129c2578e32a44b1a5c91254399456178452e54378bf6185410054318b0a17ec78685aa9fbb19a49968fdc9e230984a1844b780823c42255c4b70956199aa1ac477282550ce9fe933ea863098c013542f886211a2a16c23d03b14d0e9a18bd4a6e319e49b8542b9b6a376c15c8d58a32319e48c854298c821232a13c5890b552be65a282e915f14cfe99f8c2ca84b0e442c385aa9f9f3f3c263518ba3161b4aa11c52f1be2009c076849ea843134c5a64def9bde2fe42f08c629bdf4d043ee91930bbe31323eec7dd0fb6)) (q (ReplayFast.packedGroup 6 0xc04a5055418e2e45ea652c3cb194954fe0b19182aa7b15242b9553b8d8a1afc2a284550add445e2ab9116aa73134c614553780d201ac2fd4e2f8d7e18cc78486530cae38bc051843d098954d633880e5159d54ce329865702de05ac264553192d206fc4e6552f8ce20ab464f49c589ae2712a95c0e30d8a1b1c98f534fa0d218ca485c4650c75240e26889031216176c2f285e7269e54b4934c6530caa0eac2e78657098a10fc26581790d7e186ca959268aa5b19c4a94c9d101ca2b629a7c671261b4d3c551490b89a2240c33986711216135426989cc9217134448186730ce2242c56a80e51399242e26889030ce6177c26b890b1336134448184d70bbe19cc1d589ca921719cc4cd86570ca6134426284cb02f219544858465086249a4986867308c23142934c0e30d8a1b1c98f80a292171b1433986bf24d2389c2bc89c2920719cc32a86530d7e19c433a86571216240c61985df0bd230c45eb95292a59242e32a86530d7e19c433a86570bb617942f38c3712162f6c1d5952d8996173c2628179087e186c051952b88ca02f431d55298ce619d45eb83ab1861531601994c4aa4f1a5415255258b1617daa87c1bd282146e630886ed2372543c31a55238b1618842fb552181a6009a89dc1bf22754c3698685ce9ed7005c7b55509aa121e12a8fc1bd2275547631091ccaa3714b41c3849ca8d351a40135069887e41a28f3c3eb23cd546634785590dcd422e174867d0bbe52d48458eeca4030d8428e85fd0bc64802a8bc43f086e3f2a5b2c17516c9545634686210ba1544e23b9458a96b073ca5a4fbd9f7a0aca981c6790bfe4c0aa88c6750a421b2aa87d29b1f1e39aa98cc0c902ae4c62a27c035289d543650481bd13b1542e81a852709be5426022849caa0f0ba412c82baa8bb162ca2e4fb988ba3ee25e0c60f1f952bde5e08b4305d22bdaa82c159015e1ca2a81cded05ba3b926bccd791afe36ec0f08da49af335e40f381e31b2535e66bc81e51ad5540629684a4a33b0d8c8ce50dba25a436aa7fc6f709da3992a7ec01900a953ee0dc81bb15a9275e4eb8a6d037227e24ebc1bd0376275aa7cc92f10fe06fc45254f783ba076414781aa83f718940fd85f6a9eb0b640a75077a0ee0802a79c437221d53c683b8e52857b096415e4cd180c2017c66854e18b4e5382a77c107196d53b63d5871c9f8302fc7e041c7807216a40e354eb817605ac0cb54e98dee15e270ac1791c2906a60d4823503ad3bc60678ef1020903c601b80f0a9cf02ec0cb54e58776110a961d2c30c1109f6024804b04f93f561f58fd4a9c7147c2a08510a60308f40ee513ba27618fc980513ba2761a7240bc66f102d111620c8444a9c3011c0e454df8a4e118437d91d8a9bb16341d685d2a9b710dc1f854d98cca197c264494b9296135c51e47ed8a6e045c3a187eca9af162c2e85279a4f2184c2fa54d587de143aa69c0471bdd53462a894349da31a047684e618d02398440854cf8356076aa66c1652305532e213911c81d71cdc39680ea9e4b02fc0bd8f24a99310841a5839ca98f032c0aa8116836308040d885f481fb059407e54c5868e0edca61c48906d153062c285f6a97f18442fb51b18a4246c2a5cc665059d407ea5c82a49cf339e477346df8cbe1974092901f05ae1b7a9bec52526f952f609294bb85ae0b3aa5cc2db107d52de12982bca96b096413c54b38a5e3952a58ce372339035692280d51c9952be3ba86b504a61c1c3fb851708d552b612c82dd04f140ae308902aa957198c15253f587024382037c02b00dd14162188504a30b041c8c243098dde0c227bfc52527e902a60bd8f7e80e702a40394f4f814e3d3a8fdc6ed23f53ec628f8fb0a80f1494a034b6d8d622db292cc66f24b1446e1ac911a9dd719a477554a984ca47128cdc66b233539fe0aa8e7e907b017c41e43bf80620efc1a3859b09120db2743c0391d0d4b2633592c8a94f146c40a50c78a4e431aa3ec6f10a3e51f28fdc6850dc608fc8fd54a5806e0152a51c54d0ae952860618eda9ffb3ff434e4fff8c3a3ffaa47c54b222d41a61199068a9170c0417f80a2a90b065419f547d8a8215d222dc45b28a151ee01d80568bab17dc70285d4a8ef01940358412a8e7019c0358514a8db04048a754699e224892a2fc65d0cbe0382a2bc07908214cc616b806700d2025c04c8f932661513e059807c86f3161c1bc85a88a9f14942a75425a84a16ba809c5192025512616f8a7490ab215426c88e2a887198c32d829ea8671724333543185b2064c2bb541f88da124aa09c5330ae5153ea0985150a9e05d4051536997aa14745e4535b84ce14bca248026a67705a46fc532984c637e26e2c1e51b892cd659a8bc2a5c717c431b52c5804e0484992523ba6de156a8c4c69726d10bd617a887ba1c245442c1804728d116b616f923b1dc10a46148866685eb16b437d82f509a251cca3e887b08ba15e47848e670c7545ae30a90d90c7121ee17a84d110f645ac87787f8a2d7513c2d649398a6624e4191487b8ce616b437d82f509a251cc43d9409217b14f47d881310ae53ec629e900490f719cc2d693ed0df651cc43d4ab5a58a2ad428d8aa690f751dca3d45ada2d621ec2d682f509a251cc7d885ad28fa45ac880947305ea4cfc26891891f630e1c7d845ada2d616b443dcc5b17da316497185e90cf6) (ReplayFast.packedGroup 6 0x32c466395970eaf4d0c65a4009800e00243ab470b8b620ecc1d58cbd009a1c2a0e8c219045e08c46588cb9033a09d40e8873b108156b60ab815919520a5c65c55ab847631a401080dd2b56199c912869303bd56ae010823b0b86566c0ef4e1d883a3872ad4c0bf1981518e3e587c70e72518aad3c0bd0145569603082230e45414e1a89052ab470e7c82685b10b723324658942d2b43005c02854a581620ed43e594a4a0eb0ed4792ccbb00760ecc02b4f0b995e389e0f38cb4901702f465a87b583ce331a2f5c4271e4a33121cdc1e7196a32dc1cd823320e90eee65f85f119650e6e1cd8cc31c4a32ec1a383bb19924b0c2da904d196a1ed479c880b2a9617ac34c8f0b196d0e6e05d839b0882134471383dd00b1389e01d8e26ab3f02c422443bb87760ed46618e25197556761468cb6874710a41d1559b850e32daaccc3cd2ab9565e0f28cc6ab1f563c3e555959256331a792c421083632fc660806b1e49564e3f987ceab230b5c8cc52c3843e16d41de841b2585563e3d883a28abf08fc370855ea68b331c9a1c1e31e7232ba787c5bb068e10a41d2411590823c3c08a533fa66e3fbc98749b1a67e4d0c9a284d9136156364a6958b8c02269aac4c5ff0bfa28e2ac3c5fd1289484e26b8c2896ff484c5dd4b33973e0b7c5b04af795ee2dfc16e8b32ab0b2cbc5de82dd16f5560eac18af505d22d02ac1c2e305be2b9a59acaf705c60b7c5744a1f896612a4333470f8e1e27bc4fe82e9143d1c3e38789fb05ba283a575caeb166956066f98b2eaaff154c69d55198986199aa25c531082934ee292944a872f1bbca8c42e18a62103a0d6c1ad1a760fe466041ad87f60fd465f4187804a06b42d5839681ef02bc024810b078e11243e587c70f9a1ce43dd875301ee0b840c3557d868e413263acc75194155ee3078632aaf3106c1dd8448aaef00641d840fb82ae03eaab9c6bf0c6555c61fa94a529af1ef43e452478ce2491aa52c3f5088931d615b8c74a6ff0acc77452d78d0e0cc630794d68587555caaf82c306611aa69ba81c4881b02e4206942e8abf198c2f791aa866319c42b1843126c64d5c91d42c581ca17fc9bf42c385b21bd43448e65094e4b5c30a8671058617bc83b82c50ccd0b0eaaf86f50d1239942af84312aae1aa4a5283312ae64b5c258957108d202e415486f51cca12c42539557058555c630a86c90862117caba817b02ea55c42fd8663054a0aa2abac55b2662028a96bd55f0dea1a24732855f0d5210c4aab92d70c6955ce37a86890d52557caba95730c6955d637a8e650d52185430784a70ce253daab9c0c5065e08bc12652d7818a0cbca178ebb0ab63c741f585f88663157c061833102de065a161c149234e0b0c96b5571880a0522a52d55f017e5292ab7c489076e265aab6c59b17ad51161719444aad7180410a5569a1b2559e30a8634aacb1ac435a8b54aac72a747738b4caac317f451054ab978a17f43fb52d7a9564b5a161c2c328794b5e338866725ae0984a1b555f8dea556c31d555d80760152aadc0bd00b155667f9838eaaaf42448dc492b9efa24aa931c46f24c524ae034945d1255555603280670a5e53d2483c4eb11cd216e42d84d7120d24be33c8ea29227007c331953691eb23d428d8912925724ac49755538bfa20da86dd0db23d555461c091e2a90f1bbc94f53318136025c0358067290d007e16a924e8027007c0099330a94314aca50445b84a6116aaa7c2a92269553612f924e925f3df4aa6892ea383197c8e0554d811e004c9b58054aa9732bc2cd8cba925f24bc03485db28ba24daaa4c49b072954163d8839ea2eb1edca8245998d0e1662790c06900ce0b54168482d905a3c8488450258b16199a1c3c52d070e45d481255458d76547e2f2951eaa7b009c09493249efb01a40358f7c9eab15447aa53d385be4f4ca28553b8ce60712a9ac23f0bed52862728fbaa4d30f9c2fa519b8bba2b4a7dec67d20fe4a3a652cacb03762792649c6551949240e0de81b9149d1f7e326826a89071eb43ef42b792060adc0868c87056e240c7de84d701c6324c24186730cea30a40de8ab6a047049493f4fbd81c63ef4a9a90230d8a1b1c3a38152a04719d43388abd0ce630cc0de8c939e5a324a7dec0e3090719c4aa6874728610ade15b867109a254ac24189c6994b10dc21f85f4890719c44b48673139a06f436286bf0906062ca9e44838d8a1b1c35f86712a76120c7de82af1cb6064c2bc8573067e0be47ed44838ce6071464642b7aa56240c26886730cb21b1c33a954512be25944b184890906121c26994a112b625ac65286790a6614f44b0926912ce3bb48af919b1042408c3f38957056e13faaa2c9032a965514268952b0cea26c4a5089b72606251aaa2c4d32a9654ac48186752a8a552498193fcaa8b552c481954f09061224268954524d22712aa7c4d112061b144738671032655361598ca2a5874b0c1d1554baa56240c26880e30d8a19cc32c86c70cea26cc2448483090e134c4cd89c32942273c77688210fce3294299853d22be26ec81184ff1306044416f814d0326263a652c6c50ca61afc32b84c5194a15baaa4c4d10cea4d0ca5089a09de73bcc93a55338bfe44eaa50c6c51f523b547dd9089047e54cca505547832615caaa2c57d0cf61a748cd882104d21fec2d055439f523b547dd908905fe)))) (q (q (q (ReplayFast.packedGroup 6 0x32c406d8ca9105e112c65e801b0eae1f0208dd30503a233241f28cb101b60444a2f8ca902ba112c65e80c70eae08fc11c8cb9196609d415c81f50ece046c213841b09ea331466086291db211ec76941d187ca32c44198763089632f41f28cb10b76036c654822d03a232ca3b1c44b197a0f9465885bb01b632a4063801b0eae1d8c3f880a522424c1422680a3198232d413a8431085a32e465b8cc5197e0ca47ae882c8fe30f9465887f11067565c65a47f181b632a41f28cb10fe232dc13a8cb9089632f4214815d010e017c02487270fe61d8c2dd875722f11fc622587f119791d8e2258cbd08520f9465885bb01b632a40ae805f010e031c1398705089b112c65e80db1952031c00d8757014a44840518cc1086210b46628fcd197d0f96010876307ca4c148cf8cb487cb04443b183e5004211343b343e5889632f406d80210852332411e83e503bd1fc6214876781b632a402f815d018e021c38247638222112c65e80db00361d5c3b3823d0ec61f0620b841b0fe11d8e06d844b02221d9c11e84251952057402f8049010e3cbc71d876310811d9ea2f92b30b9e1984070444b88960eac00a80568897008c3e083b108960f44660444b80461f044198cc5095a330c1d883b301b632a404380c700360a3c1e68767195a331c65d81572b4603e4664873f2b2a1f443fa8cb5089656ca419d12100461f041d883b301b632a4024808702ca10741478767195a518c41a47c181b632a404380c7002a025420b843b086a10bc6628cbf1982059403191211d6e01546548767851e0f4cacd8cac8e771cec8814763804203ea2e1c087018e0084382844d84e6076a1f2c263243907d63a483410ece067413a81f5048a3d321eed3451961036e06d80931f45036e00d80db0b8632c40af8cc681b7025406d8cb91dae32da0afc75703ca568206dc3dd02be109406b8cab0b8632c406c80db1066012c63484c10cce17bc3b1415f87ba109406b8cab00be021c0af85c31962012c06c80db10661ca43e0844d1d82031c6348cc51c8632fc27d9109057232cc2f7866707ca0d2c2618cbc9c8732ac02585f10ec71d8c659483398d220cc6628427084632f465f85ed2a3120ce63484bf197a20cc2108cbe906717b42608666889b0f7421280d71956057c2e18cb10096017c043801b0eae3cbc20b80a3089a3314419841b097e32f2419c3dd01ae32ac0af805f010e170c658804b084a3cbc00d8757082e1fc6ad480a2889b1074ad4442580361d5c0529121014610cc66043dd81ae32ac2e18cb100361d5c664844d014a44840518cc1085e10c42168cbd198a32fc27d842507ba20ca226ccc901ae32ac0af85c31962012c02f80871f9e390c79787230fe21ec42268cbd1e1e3c94839444d81ae32ac0af802300361d5c25f8cc50d9e20cc8f884f509f6330465f8fb5089a13327e7c69301b6036463490249c87036406b842b085233147218cbc8b8756742e145cd8b8a17343334087810e459c7e7826318d208ac1118cc9196617bc9125167810e08642e1c02103ad08868848cbe8117170ca194087996208846598227197256e416580230036005413382291992008463485ef010e331423d922709820382043ccb1044232cc1148cc90be232fc1138cb92b720b2c65582b50116021c06384fb2212459c3a555b99962089c65c82211966008472955b78dc6196c2fa54d7a5360ac20d6c41f088232fc0d695b30692535a70ec15b1c3956d665e95b50b6a331aadaccbd068e106c1d995b1873e416e3d887cb10691ed665d8cbd068e106c026806b076644843ab84370f6a33241478cad017a569c78d8f1d046232c46598cb90b760564a8295a48f6b10dc3ab84bd8466569a148c26301b60a42225c3b32242112c662841d02b6110c1f995b10999112e1aa83b32242331cacf844b083e0fcc66485ed099a1ed42838caf007231a425e94971c66416caa555b3a24211162208cbf035a1112acac43d0eae08ccaca95a6ab6313d429b461d847e1d5c05e83292b2a0c6430e80a29db708cc76d41e383c632d466380bf1e6656be0f38cae83c710c405f8757198e24ac78d81e31961568e20f8157009244841e3946308915686ad38cb483c7078c0f28caf1c3e32d2acdc10b1985448605791208777018403183ba9f5f0ed47c447579f5e32c46638757198e3ebcaa5c1e5196153f62f88cbea60b02b4890c28f19593f3eacd8cb89f5f3ebc6548091013a014400b959d03ad3ebe7d78091013a44827d7cfaf0122074c0798cc7005232d40f38f59195d3ebe048809d2b4207621eec7f10f650ea60058cb3074a16c483e40fb84e6075a07bc4531e3500a605e822f03b2014434a8ca9051e32b4ad68cc7005200e401d954b260a32dc1438cb901f632ec6638cc107860a3c65680af009202f4117805901ee0f4c65e841b068e568c3d787b10f4a56941b58cb3223e06b207bccc1195a331c4958cc307ba042c2e583a91386215c66480a30ae2107c0ba80f7195503ee01d8cbb0b620a3c65680bd198e09cc7e08cc3078a042c02c83d1197a03ec71e83a09e4710641a483e28737106c3e587b122390a3e791828f197a4d0c663892b1e5a32bc0f3839b196a33041178fc11f9d0a3e9a18cc7017632dc7968059195e0f4c0f38cb523de0cd41478fae9e474d0cace8f229c270f44a7e8e12a687) (ReplayFast.packedGroup 6 0x1bec8a881f521c111362378c26888b111433c867b0c1e3132225c35f06ca309c26f88a0888b185c33d8c3f0cf619f458f85471f520c3c48c8677200110f64e28c2a884b01ac21b906687cb115c71143dd82ea37e21ddc25f26510ea6a1685f6874b1bfc16c9026873f11bca8d4359841e0d5e7a1826a86ab0deca8042998c065302147d307156d09d671a9306846b03347b04233a52a0c82110c2e3266d07d67088f390c75078e013859303fe077e1f585fa838f0dd48ca41aba67a30b20b1c2d70cea39d20afc6630cb60a7207ec23f20d503ee16c833e81bf1b0489740db815e3eb2014c3e71f95002e0d581d880131d5c663892b01be33240148009001632d411986190145002e00480df1992331c49587570016330421980fc8017002401485b102c632f406f8cc9198e24ac3ab841b077a002c11e80a30872036c65f87cb06965412004c0290b62058c65e80df1992331c495800918d2024c05e80bf196a330420d83bd01f632c42e481e7195e32dc01c8ead03420a0c013808b20a60d141ac8cbb073e32fc3d894a481f7331c04a80931256057a014ccc71256071c6588029012602540af402982c632f466381c7196216e406f8cc912560a3c6568757001632d4014823301f633040518cbf08360ef421f834b2b6233120e8c03b00a1071e06f8cc9047a50b47548017195e202c0284163998e037c6649595196a56bc0e38cc701be3324aca8cb502c6024c754954a838f331c06f8cc92b2a32d42e5954a835b00e4786416381be3324aca8cb5087a331c495875701fb028c11e954a81bf331c495800901be16c42db85b5196232f407b8cc12242107c0b18caf00720684754802701260d141a6835501fa32ec65f83b32ae1058e4058cc701be16c42da8cbd01ee33042db8cb112561d5c07e83b3079a32ec0d684351e36389a07ec055209655da07bc0bf1c25037e9a181c70582058c07e8cbd0852331c06f8cc11c2232ec1dc8347073e1edc05f804d12560a3c656875720fa32cc11281d12b5a1ca498280f71969074666391c923863c2a0e3c0fd198e180c4958009228a071c01c81a1004e16348d041c78c0603f48a28cc701be33040b180bf12561d5c07b8f0a82c7037c660811b817e016206fc0fd197a331c9618cb52ab6046c66180fd197a331c9618cb5077a44841478cad07b232ec06f95b50f6233143e587b50889046e07e8cbd198e0ef489084292b1e55e207ec0fd085e0a3c301901d0c661b040a940fd998e24ac00480fd196a07940f38cb1195e00e40d08027069a0d5c0e340fd998e24ac3ab80bd1e360f7207dc4390979037e20d83b51ead036e20d90752b3d021e8208fb506ae17d2014c0c51db500266348023089632f408d8cab01ba037c00484170852109c210841b1992331465f8cc10a160fc42f686670dba469c22b81e2801300540048e4119690026004800bab2e32c2004c009001608d46598061010e08bc65a930501b632a411d8cb902c600543858056801700241178cb5260a036c654823b1972058c11a8cb300c2170a004c009198a046c65580df01ba036c6548087018e0084634800b0052332404583bb03be09cc38281632b5632e2014c0fb089632f406d802103ae331c01492c3196903ee0048cc500361d5c6608431017e028a005c01b0eae029489080a308623302004c021001232c40e8823b01f6002465881d10476036c6548165089632f408d8cab01be037404380c7004231a407e873f0f6e07d4382806100c6002c6598cbf074a16c40ef85f30532199a0fac021044107460048cb1004207440fa9305196a08bc110c44d0b6207620faccb903ea112c65e80c701b632a40e880fd0e7e1edc39c80091962059408d8cab01ba012404380210e0a56940058cb3074a08d42d88ee903bd07d62258cbd018e036c65481d101fa1cfc3db8739001232c40b28049010e07d438295a5075107d608d8cab01be31a49828cb5045e53dc2d8844c83a30024658827301b6112c299811b1956037c010916f03b5002606d8ca9001209d41108cb88013565c65a844b197a074466485bb03ea036c6548165010e031c22680090e090886acb8cb5089632f40e88cc90b7607d4299875704e632dc19494d7063107d606d8ca9018e08b41188cb3197209d439d80fc83a3565c65a80db1952059408d8cab010e031c3ab8233084a0eec38281d104e609d46568cb90656048418841d1ab2e32d4119842501b632a40b28087018e3adc38294ef04e609d430e8cb88237046c0e88cc900361d5c11984252b4e074466480db1952057402f844b197a01240438417087210cc3948cbf19821edc1a590750739046e65a930501b632a40ae808700be01242f587290fea0f9465881f504ea32e4139811b03a23324088945f0046005400d875718d2157c662822108f6036c654815d0d9a14e2110c0db195231a43ab811128be07446648cb5023607d413983e5196209d465c855f198a4c140ae808700be01242f587290fea1c843a180c704421b3429d84fb29f908863ab831b0be20ad4110455f8036008c00a80210dc2157c913831a8bd7036c65483e5196207d413a8cb904e632d408d81d1199204442258cbd0046005400d8757084e10846628cbf0dc217c423dc31b04ce46aa0faccb50236112c65e81f5197217ac65a93050ecd07d608d930507ca)) (q (ReplayFast.packedGroup 6 0x4abe37f857299af4abc529460d80ba018c66b45078a0e10dca2c441fa586564c20f821f0c194bfe030805d00c633ea97acdf109454b868c4946886db1224019836ca58b11fc23e8026a0bf00ac82f52c3883e112295dc57902de15ba844c6f121114a2635886b51701477e3619288982b01a48ef4c01979a30041b28c14a15342a434d4f978cea3e5a8a7c2d5059937de6f98df7248938a68a78e28a55f134c5134fe18d623f82951c0372a414a860df90aaa53f06ec9ca529588ee1322941c6b11c6d3c7e1f68f1ea4e7144433085f6a4c719842fa4f1f8a3e14fc28946e78dca41a43734cf980c2017467c43e187c23c7ca6451298dde44a2314c5ff048a06ec31445d18cbe198c2e85257a4ae305c3008a58a4af17fc2fe8a36a4a306f489c85db25fd1c268ce857d0e11493621c910ea33b17642be919ca4630fac7e5522b8c224a6a3c3c2dd0f0e44fa8b7d16f10414896307929ea4430df47d0521da88a2d5290cc67b1589483e78880270b2643ca902c67b0bbe1a72900c2df1df147c69da8bd8a3c70b7412c8df3241e4234415810702b646143cf873906421d448eec0ad0305473621c83f0a2e31b24361879b10860c8c8b891409dd70b7412c826d0ee61df43ba877f10561e6c77551c38a8a15ca77cc3231df23bb28dfc1f12a4946ae0f8945ca2f317942f48b88a29f514c8a750898dce3eec1769088a2e305fca09516f8faa455a892d12522ad445e26f91172069459e16d829ea27f0b7415e512f89ae2ff276dcedb2029359e0bf845a9a8314f47c34d379a6e359c0838d408447089c1118d909cf339e48a051238cfe16b2890c2df107d447eac19584a22f3ec429e92569eab18447aa4f0f85d2204277ac5fd1e1d0bb60618ef482cf059c1765109815e55e287cc67524c543b616c924ca0cf1794a874fab82de3eaa7f1c52b20cd0f8621083e0885f0f3c2174f2387ea3c8a792c5271e493bde37f8ef69f5f106c7d7455d8dde3f8a23dc69308f510362ae840ca18b162ca8a41fb8b1e07ea0d3c1a729c1430634994dca17b0424a66509f8d1e445a668c05d19a141d6237950a825705c40954e5d8dfa3972328c66d0ca12e1621b8b84a0e70b5c962427f8dea09fa835c66d24e5419e36190bca0a717f49bc504ba6924efa81dc5ff23b9409e2ff922a85ff0bfc9b650258a5243127f3c6ef26a93f3e2aa92ae9f9b098497a456d8a4a4a0a217c42f0ad93ed637e8f089f5b410425485cd27f53ea616b9492865b01041a7840707250bb611582ec864f0c9c1964f6982163da27d1c3b92af93e6607780ed235d3e1e37d92a09ec308ec0ee4e9da4421a821a9c4e306a63a7213cc78304f1246637989189ebb1a0ca5a41d983b241eca134f5b8dfa092c4854ead8bae17fc7f346878a5e478a11ec6872462448c8a8823d1d593d5e3b782169e9b0b6437e95109e87472c95e8e7a8367074c0d94f2589da127a491c6ff0a560b6449183a49cc714ac7314f1b88da427c27f80e327313c3e28e903a9e1719a49024ef78a56551a77ac43301f938de33585d90afa17f471b919c9dd31bec95d45c98cea172276dcef928a13b6637d852925453b5e26992009da715342a58e5b0dc23ffc0ca83389d6f4b847ad4eb38a824a6a754c38f072a01047154ea1a1f60d7c93a8821295e207a741c6930995153e2a783ed2afe028a73ac66b0cda2f5a721c5851e7e0bd271dd34f0c7538d6296849c83ef01840fb456d8ada3a0a713c0452a91386e2b78e1b0ae5388e26580cf27ed384e8a98a269c0707fc0d94cc98a5615e2663c41f2431002e14f82a10476002a15ccd910572365a48cc9190dcd0d4e2378785093a01141c9802306a60d3426284cb02f204148d190f2998b19a477a4cc385ee246498b4cc18eb607aa222cf990bee0b6c2224cbf8aa211dc8104cbb805e0da4a768070903719bc40d86bd0ffe1df465d4cbd8bfe06fc3fd877519771f7c2cf4cb98af618fc86085f69967077c3308fd4995b42a480a4cab9cb61bf407d43179e8a17ea11fc23f0dc232ac0bd8cad062e0b640a98cb30cea32de06880f0996b0d9c61f4cb3995644dc18b4cb18dfe395218bc23f02f61b846558cad062e04948df843f05ae054c165812100ce1bec7ed86cb02c61954a0c85fb24a2512c1f84caf82ae060a656c14f29ea44fa655c5250a5646fa654c10d1ec931a6331826304c24d7a61fc25327f1302ea4583971ffd27162eb867b1d412466379833d067641a437248f9953e2a5c450c367153120ce37f90f8905f1614416d4710b55136e30891cc884f109c1ce84838906136a405c2dd05d22e323f8c42d07e11f06086917d1d663d9201ec14f007a0532021c0431ded167640a86450b391ed62f28bf28ecf18443b1c68f27611d5e30085fd14911cee2a18d3a8e1700941008239234911360de844d04e11c161f58f9e8dbb0b2c28446778072015a314d3870b3d18763fd877521da167a30cc1bd04a63a822f5c6fb1bf5172637d88f88b8752047f4458d8cde38322afcac313c6472c562453b97825174266911e89f718547c344bd871245c2225c6451c0511160f882ba83eb07d42228ed483eb111433c86430c7e310c0fa8c49159217940de826b0ef21ffc2d0859f089617f437d8be5253e302a226d0b30b41112e1b2844d089511ee2c683ad0b9d07d633c867b189a) (ReplayFast.packedGroup 6 0x19549e68309291e1574a5f80a305963962512ce7500ee2f3c9e595528dbf135c7568519153607d40729261037e28922a0c52b0dde150436f8fcf20013ab626b8077246e2a8433d8ead13b93f165f88fc5133648dc54f4fc58a3223645f044798b2211e27e1c36713292f1e28c851d178d3c9e129933f14511c1630883eb0e0a450c0d8865b046e157274bc5ff2ac1395e30886ef0f261b8c32e865b0d22144482494be93e31a448dd830f20012366852854108ee1a3c39d9000858f3d54163450f8c221504828850f0f26197434894bf2092538a45bc2d90a4a2412320d0850c824bc2446c3df1f89189e2a890948b2f3bd48ff42ff89ae189a163c2c705fe2f342cb8b4917ae23749da8bd915322364511459785fe0b1c73a89f1116e3a5c5ef8519111a165c513488d80ee22344ee93b50bfe395c5504e978d0a2e245148a9f23ca2d4616d855c916f01dc45b8b4f169627fc9da85190bfe2d4472bc81519af1ff48e549f189ce14c422e8685291e429c13f94e91ff20c342ae48d9a272205e85991ca85ff0b1c66b82ff1cae2f5217fccd7058e0bfc40b909f0dde238c605845f049618ea40bc4d10a52429caa142ff858e335c72b8bdf058e335c73a8f2705fe2fc45158aa30b2f06fc2ff851911b10bfe236807705fe3a5c2ff89dd09b627c440b859722793eee9da8be89d2f146472b8077102a208c87a8a9d24d62fa4a8e8b009caf429c75942ff8dde14c416c86cb0ca638244728611297e157437185f505fe0c0421b80a31d2e395a793cb4f16a627fc2ff951f14e93ace37782d90a621b2c329845d291e064c8eb854d1cb632ac37091ac99af335c5a48bd717b6288c54c88dd04a606fc4e291f099af3b545ef8eb31daa01dc28c8f27266a335c5f385ff25413c9e79385191f7617fc51589dd246e250a7ddc51900ee3eec55192a114553eee28c941315393c9e5c48a29153e1d9c781c2db23c917562c585d49dab184476a4ef38a663fd2759cb4f16962d4c28c89ff0bfe3acca358ef29d672d3c16389ff0bfe2d2c28c845d0a523acc779cfed14e93ace2688fba979b0b64298890491b301dc855438b846e06c41c594f0858f555c163438d9f3e445ca5f42c79cea0e345e28bc7168e0b1c30b868d0b162f0426685d4858f01dc5e78bcb08da2f341638afd11b21bbc633c6112252319c31942c78cf615f412c82c689fb162c5e09517099a13f41f847c5a122427c605824b225113f601292c0871b0e343088ed517bd0e3638385fd0a360e3473a80770f8a2f6c35e878f1d662f6487b8bc11d3e517429983df05b607c427e864f05753ace03b8ef28f8b1c1c1b386110bfa146c3778e7500ee18cc2208e5107be1f12728c6110dde18cc89490912b6e17d47c7865b0ab91c1e308870698cf1a4488688f19f1e1b8a383ced517cd0e365a78b5316920d9c2fe8b4b169218441c690128c4f3bd4919438d9daa51aa1c5c65d28b2141c31342c78e0e207c93a40778d621acc7598f2717ca04943588f271d66319c3598be511e201dc87f85210b0a11c41c6851507de099c7e186b10d663c9c5f28eb311e2319c03b90ff0a4211c428a83ef0b0a0e340ff8f0320e501de2c283eb0bf607fc03b92c507163e8203bc3eb0b0a17ec0ff8fd500ee3944163838b06ee54f287fcf270d621acc5f285251e4e1ac43598be508ee1ac47938eb30d662f9409286b11e4e319c2c286b317ca3fcc28a4c678d623c9c3598be511e23acc633847121fe39441ba838903c543fe3588f271d661acc5f281250d623c9c3598be518ce1484238851525d213443588f2718ce2fcc35c86b7145a2a947f684e317f13c0e8d8817b0a4211c428a8675229a07f416485f321e20c62633cf270d621acc5f284770d623c9c3598be518ce0fac7bf8eb29ca33f54093902107d6148c7dc8e5108be41ac27d81fd0bf101de7ea812920420fac16583170bf23e3422f80771e05319e1c78f270d622f745f98bd106ce319c75993ed17d90e361c690ff0945512e7548e50a86710fc79e542d85ae449a7aac6ef1ea94f2e5ed93cb17e1509e96294d5004d143e28f85410cc2196c28785ed20a13fde16b8ff683c70e4c7ea812903c5504e7f68a26a6933d143334f279e4e4d2475950518a824142793c6b30c22237c7938eb2a22f1644a6d429983e20a62759c6b514ea1ad47598b4ca11348dc4be4eb38d6a3acc5a986b31696147cab286f10d7225f491b911716913ace35986b51696147cab28541116e1a1475984e721114cee16b89fea50b4cec0a944fd8d6613f271ac3751c69492e37d9284a133426492553f98dfa18ea9dfc5fd26d94ec637e8f969d971bfc16c8ecaa16f039485b53998a3e1fa27f2c5211fc9456616b9158a72b0b6ca5e538788360e727e3c2dd1f8e37b29bcc1b51fd14db635994a6a6cb17f42be94b09e37146478d535f8df6118431c51d98a4e47629aad1430cc24082483c527120d4d3e0ff82d2a68b01149b24cc385aa0bdc9918cc2a687522c48c533da67a31742f38bf4a67b17842ed8bf0a65317d42fd823920ed41ae227845f2ae920de835826d0c92193c41b51fd8d7647f26f5c5db1bd54c5e3198635250e024c05084691e1116262c481a10b553c9e34783090dde1d8c31986350dc60c2c7934c0b9816522c3b14ca592063292904c06724114c1635f86c50add))) (q (q (ReplayFast.packedGroup 6 0x3e1c319846708aa028c08187130a75370634a8330998f135c269895a996b1174605cf871c76116a5f6c6c10c692d2628e923696672ccc2f18b4897a325f42f18982971b41d426f839322b92e1e29984bf203d29d653a85e314fd2d5662a85e317d924d623889348a83270c5328b6e88a311442a080a2968f039434f9261217220842cd864f22d92c167f8912a96031ad49644aed9dc23fbc7824a25860e456249ac6751d6d248e3588ea285f70bec05148f9820e4c62446d2e520691b7e07a8beb0dbe0b1c1fec2af07f91b7e07a8beb01ea2a8c1638bf917162d4c582825917e20ba4446899f0dbe4292446c0f5058e2fe45f88b0516a60ba41898a25111a0ab4475c4df1b85223607a8bdb15460b1c5fc8b8b16a60c4c582825905d22fc447488eb111a14745e7845d055a370451586df1d3237a49c4877702aa090c663488d954601dc9a8899e907b137c8ae47138a7a4a5222dc6fb08ba14a42bc43fd85b214ac0c98ecb074a24a40bd817323ae3b64a7a803d200503d622d90bb01ea0ff4389883d28d62f9c8339334907b03d41fe87132166302c5a74713858e2fcc91a8aa5037a44f21fecb0101eb116c16c852b2052116c8508713107a248c0c9852b0dfa03d42688ef70af215142a484671956396c7c6863481eb42141748259032619a449a901526e2423c2998821104610ac0b291d71db21e2422083fd132e2f1454c80f50bfa52dc9b687ec87fb405441087d50f8619f41fe8a65254a250a1fec8f9152e464c2fe851d153622341fe4adf8d2614ea491cb4f13fe17949818a74907b19f41638b5517e62f740c9852b0dfa179441e84d10af211745528bd1037a17f465a483d8bca2a940de90a88e270b1c5838b0320022b7a22dc2c70d56248c5768b471dd61c4c5c3883d09a214bc3c280e313322a74843810b08b520f612c8df31db620f48468821020e1dd4ab1471392463bac12c82c70d562bb45a3852f0cfa1bec5c6846f206a137c8ae8a8701c61c4c70d4b8d8df609642978b8d09a211bc81a915d01c6386c2998e6121b639e4085895a971b1bec49a8edb0a662e32775c2c70d56248c5768b47169a2cdc297867d0df63bac268846f206a457453a80e31c360944389c26d0a661c4c3b94eeb8df614bc41f853324a62e360bf8ffa968f0b1c5c68bed16aa40d455280e31dd52bb64918aed168e4224859cbe720ce2a72844cb47058e0c4c355892315da19f4842908917062a1c5328988a11309648448a99132e288c0df92a5214b3b440858776907b09646f989351bee3b6c8468821105610ac3c4879f2a0e18c4782821b1079422629582ad193a1fa484484d109ae4ff48b8895b0eea4a42844c2591be624d46fb8edb211a2084215815b0f121f5431891e3019a455c3f650858cfa2f5c54f8a6513352d1e16386ab12462bb45a48b4d166e29d45a386bb21112d1e5a384d712f92d1e33e807724a620fc978817f0a66147476c8b4695db0b1c5aa8bdd0cfa2a944d08a6589ae42da491c2c716022c1c56f89230a5e2bb437d8a6508de40d426f80e3093a386c2998e78924719e44918a64a0a314cc76c492395fe248c85b896c907b02b441e504983524fea07dc6ff032603ea800d06714c9248e57f84d712d9202e0c990a312463bda312c6230c4a028a355c6ab15da1aac4058b369f97188c88984351f951aae90e82dd288a2c1a163c6ab058e1bbc9c7438b8dde18441c5855c9cdb092c7364ff583763b7a750c6ef17b319d4a594a258bfe28aa4cac57d0cf619a475048558bbe2fba383c6110c651aae5ec86ab058e1c1c5f58a270a2e1aec33a8a9d1fea44ea355cbd920022654163852f0d562f9c237904910aa2892355d25900ee1aac35e87f70efa20846f98a2b25222a8a355c0770d562fc24cac99520032f9c2ff8a26932b0b1c297925900ee40042688be70f0a11bc07186bd0fee1df4410904924ea2654ab1504980ee28ac9c68aa2a0030b1c8008be6a0270b5c36550018a5e19d403b846f144e4e3455191f31feb24ac34786ef0c221d9c36591290dc63e3c80e438b87160e327f6c0e1097a009a375c68d0c421baa7e7c1b903762a7a195c6f306561b9a7e2c21b1b213eee850948a9e434a140a84e9996a61b7c40e4e5986be22ca6f5c35f22c5302e56f89ff254a29d236fc6df15452f6686382c695433b7c55046df837e28aa2a6c173264d1046379854d0dbe52147ff42c7858e237420846df84961bcc36f48dd85ee3c8446e8bc984961ba246ec2f71e421bcc87686e9a13e302a36fce5b1ffe1ba22a0c1950af1104620884d122b61b7c5eb8bdb1532547c36f8bd70bfe288a208c6df17aa104433893ed058d104673a86df17ae2f6c1638bc910421504208807726d252aa2a0c2c70dbe2f5c5ed8bc91046237473a8e5911ba2f1474b936d0a822f4a5e4cdf321ea2bfc9f38bd891c706ec8e5824510061d846f546dfaaae1b7c5f58be7058e1044471936917924ea42fe926f144a2652208c68f0612427c37782d7221614c432c8655249e4f34051845f00f23a64208834f072a1574a5f82cb26893ab63008a28944b01dc94c8fba932b2c049f38be88dbf1b7c16386850dde151c273926d04fd1b7e1638fc50a560b5c8618e590a824f8c36f899f132a49c44ce46df978e3f1436f8aa317c603942368a249cb30b5c2f586590ca6) (ReplayFast.packedGroup 6 0x3eae2928ff697e7030c7d54587858e2fca1bbc58706ed183602f860c838f11cc0e3459d8cd61672844c4192ae1421e011911a86a71a241a946198bca18623f6c1610fd939764898e5c8a9f11dc2a741d9845e0762225c6b70895036e0ad80da8a73056c29c4187802e061a842c41b29c906160ad8184a0d71ad485550698bfe4e4a6e4d323265d2f1e1b2836313452f168258bc71b922f12828c4d309b226da80fd3c71629400e275915c9da73b4c9a9934a95772abc28e8aba91870494461500182463ec2087c77d260d03ce079810e9ff7273c4bb82e3131d3fc61c085ae8db705cc36d4b358242009a093c127166a144c3328b64966b049c28a4af7966a2bda7f7d2c717fe146c6104d0b9a162c5a1cbcb610a3a2d62185c30b072d1046370841092eb25d426b8b148a83118437d85411c76241a53aca7518193f6e61a84d7139d3f2e61c84d713a53ee690989c29f3314bc34983ab09c211bc71193bc9e332adc28e8aaa9e1b306428e8c349dd72c3428e8b148a8706342a1441f8162107a30dc61b22893b6e38989629da71a4c86b4c0186c2300275bd31505e93aa6237938c9cc34dbc18d4e31855e137c4054e158cf21b4a246c48d0c812c263b9877f1c99191e589851b16111236323848c9be74ed417a4dd78df63c626e9c67d04a2039426b90b89b9f42c4469810724a5372628d8bd29b83136426989b29a17146458e4cb18eea4c1a24bc6730b4e125a607ca3d0a32291a30fc52f2aa101061838040861b0c3430f93ae97a314ac6584b8f981e147461545438a8615d21d4cb8f0c02284a1c2d07d07510dce1b990090b510106685804117a248844958c690d2e19cc2c28fa10cce0e14a468f0d2a2610e42fb4d0b9fd2010224bc4970ccd32d63318cb4999319dca3d85ae86ef0ddc2d44cb5a6ea16aa656c69905e9319e11794f6889f117c22780a297a31a6417a8040970f4054415879f10421e2416f8cad288e3c12582d0690add26a6071811e90ab14744d4445582fe4142183c6ef1256319a08fcb0522b10106020871f10aa118408f852b08aa062c0c8830727d911569ef871e88a7147c3654307925613ecab9423f860e08e6348855c823f08e4020811f0c06215411f85d10e3e0cbe23094a0847f1c7c23086fb0cf217942ef8bb916ee0b7c9e9937102fe1344664423980821c7c9258854823f010438f811f05e20b5493f8feb0dfa24ac197823908a608fc5c344538dfa10cc317846524120cfa197c6fd0c66010438f811f05e249fc7f5892b08a611940fe811d241232aa11fc041023e0bc47f5907d04be49fc0b88e30823f0cbc42a80410e3e1184495811f23ae0b640c9852b047e1fa47c680b704650cbe42a80410e3e1184495811f08aa42547698411065e3d8a22ac6030e3e118437e85d123ae398c29984548ba317942e848558082179442a4b878c762d263098e5a968f396c87644cf88de133a53ac51d185117462ef8c5e823f1bf431986fd008224ac38f8453023e174242ac5df18a1047e38f846508a6116404e811f10aa198432a8a74823f062416c8525023e00f403e94f4966711dcabf4a758cb6164483b83f10bf121562fa85f707e20094100443d8bbe10f238fc5e50bd221520d8c1b10bf101060208695066249fc08e871e8f6b1bf40b1471f8dfa24ac7e5860f0ba3396c31a43318d2a517470283308b9f1a5429d45c588de17122e5c30f061a119a2e2c4e10941150637d91d8893f0dc457c447baa12009a233c45308ca028a22ac4d1232110be1818305014508ce35f863a808301040e9c60f075615020afc52f0cc23e6424f408b88aa028a020c1d308de19d423386950082180c30b87b5232214cc0af85cb099e0a54045415f83a6010430184670c2e1ed434c82b326e20b6c23786951256430414e829b02be470425a852f1c2901064958dd303a611ec119869912560acc2e781d50b8a4acc7888295075e01042568cb4808311bca6c852f201603bc8ef84a3268a01040a9842f2412030431b45c58d320acc0e9847b0466119c34a85c50a6632d441f84b122cd17160e9847b0466173c23786750d2a17442a086750b8a287a2e8c5cd0989173e34a85d11be60a840808dc0846741d426f915d24860e4a0e9c2330a66119c0e986030c2e46443da45418b16468214fc6610972173a0e9cb8703a6075423d82330a66398423391790d2a1a6449584f305662d246eb93b50f6a19e441f912105b60b9c172871f053e097c5998a7517a22d1c2a0471f9256040408184bf004e3724214804d07e614c403d906b1a16373c02e80ab077a1c7a5c3c23308ce1a5449591450ba22e1c6e9d3b50f6b17a43da42338c1e08ca5aac51916cd08ce730869909e643dc730846722f21a641598b4916aa40546e9882b0f3e08cc74cc45f00b139e622e8ea91f71398630792431691386e33085c5099d37ce34a91450ba212d41504b498bca17a44cd8bcb17ae2d2454f4cb588f611bc49582b3196a37cc74183af0b8a3854360852d0a424ed491d86329c2b19d4a848af89be7074c23d846f1256040414b80271d3e542436085211c2a18ca65ad1450ba246da233c46719693706237892b27f646bca8486c10a5a4c5a65ac5e90bca2f9a233c60f08cd1c4e37d892b1969119e37d892b1b82075423385491fb618ca233cdc103aa1bec26886951256)) (q (ReplayFast.packedGroup 6 0xf2634d843d156627ac7f488a10f72064c4b583c9120e2a921e4c36309b20f2422084df1cc51ee6020880b0f7254cc51c47b99f7e202c9ce80412a66010452283670b4a20043ed87b909ae254a405c041157e27ac5598367219a20043ed87b909ae25aa3dcc51d06ce50a42cb469ba176228421e80410f724c0caa2869b1fd217f4619923712891ee65a487b900823bb44108f190d624b223dccb4900821bfc77688210ff617fc0dd87b923961ac4964880b15752d26020867913be27842cb84d7127922867f48b4918aa3fa421e8b491832228456b8041186a147461a89cf1fb642725a4c43d1fd22d2485d80411dda20843ba8fe91ee23c2c7f79023072e5104556851d15713dc635d8c330c022ab491b89a6969342ec5a4433386664aca5a4c9e700823bb441087d516924a145274b49946a28fc28e8a2906c2134c7b8894c887b10f4494c58b20911fb621587ec821f043c40148a18dfe2f62405c4612af51ee63fd8cbd0b4a202c3dc8aa690174f24450469baa3e3c2c4f0851d13bd10f685d843c8c8b45d41ce461d93f2422c504443d9fd2202c30e85d1087a405441087750bca177c52b8ad3260e2cb230ec80b265a3fa432291d120ca4b9465285a5122e2b3462c8eed10424c0c30e8489148119167f4880b0d3224a49789301265a1a6c41087fb169247cc35986450abe3cd462453018dfa220c1578ca2a5e33fa44058b4912523c2a78dd3c310692d2653a95451e3127ce7b08d7892534cb434d88210eea3fa440586bb186624a48b39237159524a62ff89f30bfa42ac4ef480ba65a3fa434c8929055e064c29583a510161c7c5a4846102f6485a405c3a51d960b6c40584d10a56064c16c8fe90d362084aad8c390a6611848eb4c398fce1f543fd915f18723c6c2af8c4925d332f452649298d3224a2599c06700d6144a494c2af074a3b2c599900712512d2623086ff125618ec5a4924aa50b11849425167ab1a459cac352e5964a1a74410877515964c1c52751d18d3a208465291c10eea2c949478aca91070b64893486b88c2147c8e848679106219c16f886aa12f425c2388af8a58f0b5c984400b8202002a926c5850bf64934a60423b8cc208ec8ca509d81ca4272130c575094e15e20d9c26103654b1625d9526a5870b64a05492f8cd224ba48cc673292d0bf617e8691123147de292945a96bb07fc9ad497f96ba03944bf509da13a47dc34d52c18c225302749d3071d264812959c6ff235a15e495d8195832a13ea950c2db1ef1489e3499226a52b06e47de528589ca398a828d05117ba135c4d044538dfe114a938c4d323253d7e7af873c93e717f42ff89f29f3f183c9254c3998723e7c61a526d8c1e162c36187dd2ad24a1cabd4f9fa39629123b2c5910c221d947cf526b87ce028a816c211276e4cda375d52329e21baa01fc03f2059499626b8980a4c306ec8ae51ff87d6148c7ea85130cc21b648a150c586ce4d926dec58903b5363e6d78d8f03c23e946de4f13a3fe4312209c0790825300e60193ca98c319ac7894b7f96fe3182927c6b30d6a2cf28efce5123b2477c32d94bea4770e0c7f252358bee17e42c883f0a467261c16e897aa01b15ec80651b789f617da7dfd589236d1c2e7a2870b004d1d9637794db07e21d9404f8fbea43b18fc8ae52138afa16f28ffce052a4547c689f91bb1bd9477e3778611225218cca4980250fe10e2e37786110d1e3d541c551d98dde18441c5c38b0dc5472628e8b5e8fdb03343f651c18bfa17fc519454f8a620faca2b854ea37707c40888cb2a36f30643008a5aa35f1ac43598c4ea3431d5c603516d8bfa17fc50851198a663f0e30193549c2f410470b85f49d2f410488c8c01804a45b24cbc9971f86266a2eecc031d2e17746004b39a9261f72570cae105d20b8c59c4ae195c20b7c5775179824a149423e83ef0a2936a62db85b51b5145c62c8870b8e16446a8b6c59122b509e634086d304f22112756cbe72a72314a74bc5dd0bc630c2619d16d0bfa17fc5174c179d2e3ab45e54c039806305c619516d947e18045ff4c1786c20d9460b4c0386c60d9460151678bfe562a8aec66b24c944661d89119208202840d8515ba86e17d28a2c6b30d6a2daa89dd53725c1446e1f485fa9393135c4e44b7b8d6a2dea83dd32d0d3d0f861fc83e081d70324075918297db162c87c43438a5e14c41c742ed8dfa2fb41a182ed06754126307904928b93aae755907b0675445e29684129b9b445c2db85b91b99445e6cd85b51b4d44362fb85f900d63d121cac04507293ac60538eb09d9b028476650ffa8aa0a824f8c75b03dd151e2a389f0a1eb14948a44805900a1a72876c95d0a362582605c4570df6302a7fccff90079413e82791af15f1435e1638aa4931b263426b8b9c96171ad440a46479616191a861c6fb0ae5167634e882110461fec2ce50c18c96124a243c487185142e66148519187923d684b88f4a16f147451950b385ae405a855c1bd251d42a602c910121de4e12852c4e51ba91d8e8e493010c7108ee07780ed201107760ee930104761d8a84ac1bd0376276a246c6010a3a0d842465085815e23e22a1c51f0a85386e32d8e1a853f1a4c14f40f58d3203d238fc71f2679417e055905e816302c4961444b8c7a112a29cc41d0a71061e0d081869fef02bc8424185815e0612731c6ff1cc5) (ReplayFast.packedGroup 6 0x10dc03595a681ff037437d86330bda1d9c21c85a9221e03fc2c78ff281ff01ac2a0955f05e903767d080dd07aa0f2c216910f196e03fc94e44659c8e18d207fc0dd08ca16147d08fe9085a443c65b806b0cba03fc0d18d3b236d03fe1e5865d07aa10b4887806b29a6488c28886c12ad2119c07f84c681bb3e8421686730b0a3fa4887955908e232dc8d880dd0ece1a2417a4cb993aa0ba44c340dd8cce38cc06e94d2996f1d9c65b82c305e932de65b8fe90b0a01ac23281ad236d32de2168fa10aa6443a5e3c153196e053a3dcd095152206e450c45d5947e06e455c459d8b3a1ee48f9453b8a76162c97589288a7724a434a8bc1178e17541f7853a8bab2f1c34a858b2a6e2f0429786750d3211bc7e68667198e098c07795090946534c1e486950cea183ca2e8e050baa53c425a93f0978f162ca9b8bc107d211bc33a900b198d24be020843c91e31ac44974765a3822f1a100c2010eca14c40d181c505ea3adc7d491288403080436186c10eca3adc0e242018eca068c100816311e23e840e248f19c960e3ca698e5105e91d9633886f5038a080488581631f4215562e18ea48403068c1008e472acd0c2e30886ef212239448948707018a10b41858555297e196c478855c8aab3c742aa85251cad0c2e7288707085a44a406286110fe248d4012822d1e3a0c2c100469b85e652ea2b1c64d0eca32e2093c2d70a4a0fac34d91e7024e195c330856319854a1633692b09f3b06fc7ce528183263b626fdc6731bf549c633791648e771cec461526b87561a4c71152698a7a147c957502d848a40b2932d10507e13e6e0498f9a894337c425041698d861b0406f815102d2539a83fd07f04e14986a988950a1071b04841523b80820c5211dc381047616a290fd07d28aa0b32005c6971e22002c013521d97b614745e7521584c6487a1bec37d07023c62908cf7f241d125e7888496a28716148a151ff8d621acc624438583420e128efc5a90b56011c97051d189f618ca507c6b10d6a283a8ccc1bd037627728cac1bd0376278a8bac1bb037a24f28b7c52f01de4d148ca438381de0e0c8ca50e38a32312a1bfc37f00f6438a88dc0ef24750eb62c583ad07d20dd41ae4aa786ca2a9a862c66b0a3a4312873d00b26b542de348855d0b961c1a852ce1d28460e2407784a4a14717fc0df915c9c5316447145093a16e28f22a5d1b709f6152a045c0c501154206076920e9fdb4ccc5ce46258c4a17da187c691061a1574383830f089d3a66377861121021574371817b089d27ee28e8b9c93df27bc22c8e9893df179484989ef2ab6375a4f7c2f721263b544fd90a70df614c47cf90a309a2239c95d869d02fe0644410882b09f61e7c31c8241064a3fb44f789daa147424c17b869905564292849c595038a1a6417b82ab194a35fa7ddc2d725e629cc7bfc37507d20b82766c5930bed1c1e37787069c5714c403d92109bf3029c3a74cc39c5617d42fd8079182928e61f5944a93930fa401346eb8c421bac25685d48823272416b869b0cc210424e4c53105ae2724940869a939304948ff433ba56e2ada195c525280e28e218dc9c9185d0bde2f2831a81fb0b6429886f3242a3a8417b8cc3065606240c78df905b2382407e833a9bf314c416c86f31c124854766934285ef428416c86f3067a382417b431b85b2424c9d8831a87fb14c480843019be24d2217bc2f706020ff403c8ecd1f750ff629882d907fa466261cc6fd1c1120068d285f70de307fc013469b87d63dfa2a5c5f503fa49aa208c53107d6450c8f38125024e50ca1fed4f501a250648718df88637424c2ca831b038a14c416c901107fa329464643fd8d320aba18dd0a30326424c29882d90b2a117422d8ed909a20ff4350831b10410ff6378854b0822200218dc19308b6134437f8e091db2117429882d90d321b2c8b5865907fa2d9429990a303260b6434c82af0d360e949e2824b05b60c6ca8b8c38a13b49945af4a7394e641ca849c59520c94226a998a02a0cb07141e44ecd9ffe49a268bc5ff24c103f676680fd21ce17da679ccf30b76345a6eccdd90b7636aa831c66b0bfe06fc6fe50498482375a736d1f122861e3c3018e6ca01b491488c91ea93df22844f74fed8ff632f48e58a9294e707fc6e449fb8cf219f44fd8a729fb70b1c7b8c611290d0cce22e833308b527eea9989fa9c8b184472286e89e6f450c8108603283906561b29270831b06340ca4ecb8dde4202605c265181539b6423924496f71ac45bd4e59a2de4392701c83d201a43ca249c3670925331e2c58af88ecb07c4a0d463d8eca52fa2cec6690b3a18fc31e9092981b02b447c4bc7981a18045274997998e4ffa2a1c9a713660d844cd4453978e265a18dc6ff0a3e114ca3e85430aea196418d853f20c51bc637894a29817164c701486ba14e302a2c7c6fb10d506ce2c781b28a871bfc2a14e458dfa39b271ac591223538762398e3498cf14649e04b49838e3fb227ec60f09f91c263358708966702bc70e4abb8692422251ccb33284d1f1663382a487931f141e442498de6394489486110492092c3198ec306021b943c9865f0ca63cdc2aa8e4523bd22860de8fbc901719d499048019cb646b23dcc4d11cb11a6e07d8ecb05e20aba225c51d0bfa4b421e4cfe911421a6c1e48fbf2a3d0f2634d83c915a110f6225921d1989))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ad212bce4328c101f603e8c56824f198c3b382c9297d01f656c852b06822df416b807d177e24dc09382db07ce312c2148c6305c62cc412f82cd04ae146c28c8c1b186e07fc26f90a484af1bec2148c63024e0f9c62586b30cde14ac20b86bd0efa095c327846d04da463c61b42578d6601f45df866f10621f941a08b7d05ae0b6c1718b3104be0b3c08882cd05ce0b9427f85010a6a095c8a48c5c84af19bc03e8bbf0d7a1df43b881f112660b0452e93ef20c640ec1358271048e00ac326825504ae3afc1a48c60882f049c1f38c4b0d6614ac1a08b7d05ae1b2c3398c5d0bfa105c60d4429a17e049a1f3c2db06822df403e8bbf297a45643328b3127c20b8c63141278852312c1f3852b06822df416b807d177e405c0938a5d24ae31740df84510d62143c63144518cde3b7435e817f0efa476c895442987ce01f45df866f0d6610a460d845118ba17f476e86bd102a05fc3be87fd27de09ac32685a3236a0d8c4838bf488a314ac1a090b316f910a61f384178cde14ac1a08b7d05ae1bec8a4910b1f2e297462e8c370bfe4fbca96916487cf0d045be82d70df60f9c625851b0a32306c7cb8c3687cf049c1f38c1a824f0d040938b7c87cf0d045be851b200e312a1a0c20b18c61bbc56c834118ba4fbc77087790ede1ffc52e85ff056a01f45df906903e21844a5f857b0cb6167c2ae86e3060e05ec82c9128868329741058c6315b2094c03e8bbf261e1dcc30892c11d9e07c47bc8ded05b64ebc598420b95b201f45df82df041609041a08ee11cee207472f811118ae0f9c6eb8c1a8683082c12086cd18ae4fbc62e8f1505e9082e03e8bbf05be0c843cf866f00fa2efc16f86b506422bb43cd87750f123b9c7bc94b701c604441a086bd041629721a0c1f1036a0d049f78c5d070e32cc8718c368683306c62b851d06810f9e56c866f082e4db41f34417840e29721f8c66d106d0f9e7d88c4a872b14bc11d8eb682a709bc93e877b0b4605363ed90c080fb2b6462b852b0dfe0b6452e8937072a4b0c62e807d0ef21dbc0a994311c1201b403c903b029a07c42a691b680fb4b0c62e807d25222cc21caca5d00fa2cc41ca8c5d25aa306c52e860107ce30dc28e866f07e22c2c5be43f198ae297460d86010cde401c9b68c4a87cf315c03e8e30872b4b0c62b40f38cde205203ecad90dfa315c1ca801f16fa3b9c3bd874100fa312c0c9852b072a274434b853d24d2134427280f321d101f62958395003e2df477387730fca42ec61b89d1126e1464892846d09a2135477b854917ea14cc2a2845109fe0be4088807c872b54a485d8c36868340d461b41538dfe064c81282d90dfe37ec62e93ef01c6054c8b88f97186e14ac3658bf5072a0d940e28c8e82a72b6416c86ff1bf631749f78f97186e007c0938b3118960944236851904de1dec3ed848f283e13441b28e6308ae2fd20a6cad901f609040c986ff0a560b640a9806d14ba3e5c6fd8c3718ba17fc9f782170eda397ca94827080fb2b6407d81930a560b640a680e3029e02dc036803d04821bfc52e807d037237ec1388c5d0ef217fc7ab433f8d624b7a178d03520ea4202177c0e523fa40fa175c50b29b5089e01580cb00be0134214821f1e5e1c847608717022e01c427a83f307e10386330866301c1059e115842b05de1b3ca32401f9fd6059c2f98975038a136c37e81fd03e2097c00f927f05e24344811811d17b2089c93c843707ce10b412083c923ae46bc0d58acf14a6418c62942279956063e0c780a282cf1bf412f801f24fe0bc408e81670c262d1c27d416785aa3fac0ff825f1782487c17886fd17b249fc8118975038a136c0f890d1056a0c7413985f50caa196c70486cb28120a941e4813d02723974099891924ae105c19f81671aea36346c28ce91ac6012c113806317ed059e1208417235e301492c831d1986059c6b68ce31aba36040258229014e14146c1815b20e21c546fe8f4e82cf0c74115834105d6059c0ac8d610a0b141496943418456105c3c8879506821c5c3cb860b0c121b3c2dd8d6f19be35cc6ad917b0a0a0fdc6b845bb8456105c02585bb0b6e36240318ce71ac212fc6af4ce782b21c9c0538ce6998734b46978d2700123494115806300962fde0ac80a71f9125d64178fea92332464a7d81bd13d12466a7d8a588f8b0b6433986f31c0d1b260bd90568d1310ac10f815b048e3af22a9c1f11bfd150612281b925990e163ba87d507090f2e1748f5c870b09b432792be870320bca60431b80824c0a156d0431bf9093641e905081bb1a7477680dc81ff2fe45c582df16a5037633d8bf6814301ac06e835b01fe0fc40508095013e10e48e886370dfa093207fc0dd079618dc2f685ab0c1e0e1406e83cb0c761b0437a8f630c6e17b42d480ff07023ada07fc68906b603741e586370be23d8c2f685ab0b52011c6e4863b0dea4fe407f876707220ab418d83d91baa36840f28db88637154c18d85411b6e37146cb468980d603741e586370bda16ac2d4804706b62462286d449150d0f2e33983cb0dfa220a1e5c3cb0a1a03fc3b391a700d634eca3f858521b2569a316ca0d0c022d6a1eac65b0cc61f14a2143cb8b0a16ac1ea86c30d920f2c802455392ea2ca22a0c2e9213a2dca18dc31b18b50f561ea862d21e90f561ad85851f4217dc02393251c8d0f2e06e8f090aa6) (ReplayFast.packedGroup 6 0xb9c22140738176359405e8d93016633b402e80bf1b3e034c6cd841b009a002c052809500760f6403983f307ee36741a794f305d60e4427a8d4d0936055469894c7044e3b046d38f2f0be23f12039c0bd1b2602cc67680bf1b3e034c6cd841b060e02940948d6b1dfa01ca094c00b060e0254048808f192a0f6401d84af0962129ca1d835105423a1c33385a7058e3e0c1c98e270a5a137c5a493970ab604a436f42e585ca1c62173c7cb05cb1ec47d741658f5a3eba069c4ad0017368c0058d9b016633b41a0805d009a02fc6cf83071666034c05f8d9f083a0c1c05e8d93043636440b287cb0f620b92069cda701a6364c0608d65009a0c1c05f8d9f05ce20d43e587c706fe1fac303853886ff0c1c3d883a285cf359402e80bf1b3e0c1c59940d380ba013405f8d9f060e087c59983408017368c00580d31b3a02f46c9821f04360b9c6d340d3817e367c20e837f0f921c5c06981df817a364a069c0bf1b3e325410f821b1b4e36440598ced07ee01cc6b581a31eee366402380bb01a6077c6b240d3812a023c1a683cd004e0ec471f85c101a50dfe18380bf1b3e029422183f719da02dcacf8d928017002c19dc0b319d9059618380bf1b3e0294224400b817e367c6d1841d060e029402e800b1a7e01240b2833a8017002c1a0c0bb1ac9002e6d1815b00ba02fc6cf841d060e0294005833b8f7602343e384f508860fcc1fb8340801705fc18380bf011e325405e833b07a60f340278da10ae221440868d7927720e9c26184bb1a6238cc0058ef08677238425a8570860f02fc6cf83071b420f1c6d24307876602fc6cf8095011e32541838da50786366405e80b3017600ec1a684ad1b2633b46b283b1096a12a46d1815b1a7e01241bf821d043e086c6cb8da71b2217042e382c915f20cea1bfc0bf1b3e107402e80a5088e02341f983f709ea0d062668d9c867708746cb86211d5d0c1e05f8d9f1b360ef46d242e78be23642172d4c90be23672110c2cb1b21077e8bd8d30835731e4365412388ae048c65f81de8247048c21483e71fda06ac22882dd23ca0cea0d5c2d703be145c091827308ae08840d589ef262a42e2110c6710dda442a0efc457024609cc28b81df05ae104411090b913de40cc0d5422188ae077c16b820ba6ae390a0efc4570246088417283eb03be082c9a08c5483bf077c172c221024610a41f38fed256a114485c82dd0d02091414cd50305324c42110c429024609cc1f3859505ce3fb495a84510d0209641109507227e01840f98e7f06760b940df824727163b449c4842b09ee0124046422188523fb409183e70f121e6c11042e78246115c21483e707d62f040ef820b176e31648f88cd70f15082e1f582e90682180c9aa85f90a6607c44088f012a0d077e091845708520f9c59f8b75044244b480641238246115c80f84110e0a048c22b83e7203e10445728b2b03be0b7c8f28a6a83bf048c2148af282470c1c28b82e72662082c345845726c619c420883eb024615342c985ef1671048e09183eb03be0c5c330837f05864082105c4570822121c0208c5b16e6390c62985db0662082a243c4571c86153c22b8411090e115c1f38411085215245b98bb5091e2b3c0df881d237639da2a4c45707ce10447769533103e29f42a48df505be450488c8e14890f10a41f38bb116de314c565923d090e2e1a2a7c3e718b63154a998ad0891f10a45b982df17690b9e18392b5091e0b9a282d2bd23950b9e18392b50a0a06ac2148fed07ce0b9c19d448f88523fb422b848f07cd14162148fed08ae0f9c02081ab091f19c437a910b067650e42284307860e123caab81ab0a0a115a247c457091e141419d454988522a3a247c45708520f9c0dc82e71fda104459f8ee10efa20ac4c686a085cf06e412282e70d3a190c98787790ebe07ba173c1b905ce20aa22bc3e708ae1f4c78c81b90a9e3bac020854888af0f9c22b81b91e31115e78c83e70852123c1228c050d76153c775868b0af6115c57691e516a2304a2bdc2d704be04948ac82d305b607c4816454f87ce10a42478245180a1aec983920d1bd21de422b82db0ede0b5c09293ad05a11526214848f180a0f9c34c95330a9229d4410882b1fd21dd43cf81b504e23b84071811f08ad10a6214857b07ce145ca2d8a7505ee0104a998f18885310a428b854e8b3f145ca2d457b8a2e10a416c89050fa6153e37e8e0b28e630e437e83eb2ad2505c227854e8a8b0104a994429980a10a40e287c50a8a390c6024545979a3012214cc0508522f340d544298a8a3fa485c43e78852294c1f3851713ca5514a2d8a4e8a9b11dc994442987ce1be433882d90851152660287d30d3a3bb4350867b18262e3c26891bd1361151635d85448577090477282ba8a8b547c19d45358eea06f413843e787ce303c849850588221c121f3c3e714a6303c8498411140e285c52a82df0a0a14cc29a89f71f8648ea29ad0210cc239b2282c3e714a619e460790930822281c50b82df1cfa210c3c484ff23e227da27fc04122bd048e091847f1fa9123e4fd8b9288af47245ab43e78ce21bd41f3842888a32d545af4429a24e303a1f3c429149e0f9c4f286bb24a249b45284429a126526c607441784821f721f3c2d7140d0d0634082e90da6210c3c4950723762062173c2450ec207ba172cc0f21723fb419d901f259e)) (q (ReplayFast.packedGroup 6 0xfcc02a8d4d019600b47b287330f560dbc2ca81c5014a00ec6768075080e366469880551a9a032c1f984051b3e00b46d08f6500660f0424487330f560dbc6b5859b1b4901d601d8073a89e33b202ac0551b3e368401d8ced00e6368c21b850b222236640528d31091200cc03a8d3f025e42146b2407580e6368c285843700d6000406b812b1f4e097c21782a280e701546cf803b19da3684016812f1aca056c05781830eaa1f440398d99046a20d2039c0af005a056c0c187550fa20f0441a4055807633b4202944e807736840528d31000201b4015803b1aca029c039800f1b4601546a6850b02ea383c7618d99091201d447c8d3e80eb142c0ef812b05ae07f42bb838d234d015601d8d6500e6368c0078da1025205e402a872f02d501563a88154807700ec007800387a2000a01dcd9b00ea36840528d31005a000402a803b1b3222ccab740759b3636840528d31005a0ecc00781651b32369424480751a7e02246d194cb0f5e1ecc39687e122ee13746a6804128f102265f986af116626d402082f71f4226ca03acd9b068e02946988489009a00ac02e802d0002032403a8da302de02ac88e83a1011237348c180eb1ede305439b873f04aa36443d287e303360db44e284dc815712242414075a17a38f4a654073814a34c40158da1005a000464a80a702b61d3c007818307e605943a88d990f62532c6cd83d1086a13342348fe3273100de1728f76801f367c05580a51a6200ac01680371b4201cc6cc83c109123ddc03a8719001e0512038c0012b3100de6cf80a51a6200ac0388d9b006e3dd46cc4037883600da038c0ab014a34c4015802d07a612b425a8da31a7e042406487370e2e1cb47bb807101d236641f9848100763db201bc3fb076a00da084c0a51a6200b425a8108846b0ecc000955c83bf564409541859a7e055e0ab80a51a62029c0168efe82d7029469880cb005a36847b281651b3105560008ec3085a029469887451e5605546c98f1d04620ae20aac155005a47720b2c34f00760f5c8bf4129814a34fc69880cb005a38446cc8f651ee61caa086d4cb26ce3d92084d4cd1a7d04161e9805881f3055c65780d30e99036e7088d9881b3057411a40d38f5a1cd41ce800f01f102960008ec4805f094458490b0805b00bc6cf8fc1005e367c0168d65014a15946d18da11c22366400183d11b4a366ca6587af0f4a3ae47968d31077e35aa052c02d1aca029475c8d30814b36840178d9f1c2236640168d650002038c0848d3f02d653ac6d888b301a61b0429880a51b3a01ac2168e5b05d902966d080a519da0fe48978e211821034e0178d9f1c22038c0168d651b42042469f88b3000205ac6d894eb1b320294676931f02a2035ca3c82fd23a63a3479089b109ea11dc1d983d121be366c8d383e11b3902960178d9f005a359409f8d31289e0fcc03d8405081636746cc83492202014c1d983d11b42366c21094c522661e8a017c747005d01ce00081d0805f000401781d11b3100de0558efd00e100be000802f07660162017cced014a00e401b8d6b1a6236942cd800307f600bc03980d31b361e9c1e9836f09123682069c7191eed01ce1fd802f068e0dac0b287a2805b00040168d3f020e01ca052c00100a101d61fd8cba805b369403a802d1f82367a03ac0011b420434039cec51a6100b625a8f750962366c6cc8da30772416c7d7400b8e8e33b2001c05900030cec0058da30176359405f8d9f083a0c1c052805d0006110c3e487c70f9a1c5c3a9818500e2000401680db1ad63ce46c9824300e9000e05f8d9f07f6366400180bf1b3e02541f983f7221e3672001c4f5068202cc67680bf1b3e002c6d1841d00060c1c052809102b603646cb80d31a7e04146cc85370fde1fd439c8755230a060c698810b00e63682082c3fb1dfa3dda06cc00b1b4602fc6cf80d9030a0c7c0ef40d98016368c05f8d9f060e3c6a069c0d905260412039c3d921dd002e09480731b32029405980bb01a633b46b28d9b097e34fc005871b0ea632ba094c0bb1aca034c6cd84ad097e36840858d3e81a701cc6cc80b3025233b2039c0bf1b3e01cc20d8d9b097e034c14d8d97069a000c183808f017a02ec01d83cd0672099ca298e9f0d55034e05f8d9f00e6106c6cd84ad05cd01ce069807309a20b9e001865f0cca0c1c05f8d9f011e02f401d8d9305ce132c1a683cd04ce3c44a298eaf0b621b34370841f1b4d0b9e001865f0cca0a4c06c84bf27ed01ce1a08d9702fe02f401d833900e6034e7ba8da080e702f46c9831f043a05640598ced00ba000c18380bf1b3e02440478073021a042c6988d3f097e3ad46cd8f11009a0d14322407380ba213c758400b817e3ddc6cf4003816633b405f8d9f01a636641fd80031b3601cc6d080bb1aca002c18380a51eee1c6c38e87530fa2110c044917d0216089e25f8d3e81a7000c6cd80bd001602fc64a834d079a514c25c85c70c6d000e0598ced017635940398da1001602fc6cf808f192a034c6cc803b00060fcc1fb8d9d069e141ca7982eb09ea35340aa8227022e031c0669349098234fa113c74b0fa24422001c0bf1b3e106c05d8d6500e636841838ff70f961f243d88717000602cc67680a500e1034e05d8d65016633b405f8d9f07f60e6c7fb407381a6366c0598ced00e63664094c0bf1b3e106c1fd8307014a) (ReplayFast.packedGroup 6 0x1dd41474039848a00b4616866900622c5447f8123067e30bc55b8e93276a30aa016c03f005a09140188b15063a24a46de95570b0a519c6ca8c2f21b23aec17183191b5500b60188039005a2f5449485e1185500e601d8031162a048c01c403f985217fc335803b02461af40dd8031162a1df49478ab680771bd433886b3285a307a01ccab7006719bc13a4031806600c42ff802d18522f541c085e10c1e30aa018c03116be08fc61786b1156e06e4337824504be048c96e8dfd05b607c48e24033806600c45af823f185e1ac455b81b90cde091409180390fee27c201cc6f50bfe1804614930b17f900ce0188b5f047e30bc01985ff185218045fe85851e7e1b3417a4033985a01040188b5f02463c2c11f8c2e806300c41228ab703722bb4aab8c2e806330b455b8041056a0cc4615867b0d3a20843ba9440805b17fc3008c2924422ff2007c91710061df413586491035002e4a681b912c900168548bc71d92013c90440039fd23df401c80031eb60142001cfd7007240242d483d706e6068c0128f3f000619cc7ac80bd12163d8c00294972499001637781a3034a0014a018e48800b0c4c050831680073f5c01c8f7d20120dcc0d185f68003001403880011b42000c6cf800b1b3a02946988d9900660d241e083f509120da43d187a11e45000600280010209000e0018005800a35940058d9d014a34c40168d9b084200c40078e111b323f046d088b3091244743d78da50d5a1cb44da8f650082031c0a5400f800a35940078f3119d900c601d800b1b3a366c1a5842100621ef439b4031801636746cd8d3f007600fca6483b3069610840528d3101920134031802d00023d44a9f8d4d1b2e3ccc6b5803107c61efc38181990336411c6c8403f801636741a5842122d100ee69f800b1b3a366c01d8d9f007e36641fc8ced014a34c4064800b1b3a10840028d65005a00d409780531a9a36840ae83b71eca034c395403f8076367c1f980051aca000471283d7098e1594a17403b87e6002c6ce800107ee0fd467690791b310016002803b001e01d2002c0050076367c057800b1b3a108c0528d31076600fc6cd80491b3200cc1a483f508861f2c1e987a729863682024c03f079a366a01fc3b3007600146cf815b00163674016834b270e1ecc3a9917c807700fc1ed803f1c223664002800b1b3a0294698804919da0fe48bd87190e2e1ce401d81091b3501268d9803e807700ec0058d9d000a108c0ad8063009a0224390403f9c2236640528d311b42122402488b3007e0014299817f17aa14ac8614049801636747088d99000a02946988489069200b41d983d1084e366a01dc0491a7e0014299800b014a34c402a80cb1a9a05c401d9435025501560248d3f00aa364c0398d91044a18bc6d34073809234fc02a8d93043238446cc8005001636740528d31005a01a43178da70456365c0bb8f291b3604346d091b319da0fe46d2917b1fa23e8a02ac001043a086c10f8d971b22369c0348f48809338446cc800502ae33b488080a51a6203240058d9d084600b41d983d100aa366a01dc0670002086405184331b4e08ac11282211b2d00166d1803b0016367400284211b3610646cf83d11c22366425f80a51a623684244800b1b3a00b469f80c9220201cc676403f878a3692002c005007e003c0558cec807f036c01d8da1000a368c1db8d9b015633b425f8184800b00146d380a91b2e00ec6d08da3001636740528d310002029c02480b1044630540d681751ad63534065803f1c2236946cc859b069232a41b687ab0e6500fe0528d311b4600146d380010152365c05380490162088c60a81751a9a032c0bc8d3f02b200ec6d0802d1b3e003c3e08ced01f2366401f8d9a8093368c0268d9b0092089a053c0af015a029a058c0051b4e02a46cb81590016367403187bb0e9a00b40c0917d014f364c3178d9e800b00146cc80a719da384400740a7800a36640548d97045600fc6cd804d014e12dc6cf40a782b2002c6ce8063005a3d9a01fc3cd2201001601d8da1001636740528d31005a0d7c244803f000a01346cd807319da02ac05383f51b3e22cc1e888da814f002c6ce8349014a34c4019802d06d21ea439880e880e70fe47bd403f8016367403180a91b2e056411580a51a6200fc0558ced014e0fe4aa08720807f00ec6d080a91b2e0294698848906be368c03980af014e02b46cf8ced1b26369401f87a30f5a3e8c6cd83d11c3e10346b585af094a55b201fc00b1b3a0d240528d31091200cc1b683690b360fcc01f8d6a80e7002c6ce806302b208ac1a480a51a62122401987230f4e0da41f983f900e502a60528d310076368406b8d990912368c0058d9d005a00040588da701523e34676806707f23dec0658d4c8163368c0bd8001016210c482b800b0c0617e206bce11016300ec6d08d9f0002368c0078ced00ca3e346d380ab015e02c46cd800b1b3a0d2c6d2904d0f621f2c88440b1800201947c68da702f6002c6ce843b014608641188d9301621f3c55d87f31b3218241a683cd1f0902ae1d99100807700ec6d184ad1b363dd46cc83b91b4900ee01d8da28113029c03ad10119d900ee2568d9b001636740528d310962532469f8e3d2309002e005803b1f82003a02ad1810e7e1edc7c4403b814a34c46d0803b19da01d42038d99091200cc2028d9f0782))) (q (q (ReplayFast.packedGroup 6 0x4a453e807316e24dac058412980e604a49b58b7282530104094812314fa01cc45f8a072a662dbc0978f0b216e2dd2094ca7d00e605145b9814b02aa2dbc0948041117e49d47768b71276a2dd20aac073028a2dcc0208a7d27ea3fc45b881b50cf641fa0a5c073117e052c11d8b6e829701cc0a28b7314fa5514039814516e6010407184e100e60d543fc8b5716ce17f4359859c828b1a2c277412f80e618049108b5680e7332403941298a6a2082039cb4d16de29f40398b730bc654cc503407382522dbc8688072825329f45b78b4d0252179c0de812f0eb607ac0e692d6825f2dbc53e8981037a04a43ba914b04d603941278bed006104a65a68b6f14fa2cfc5b885d9140e047e0de8245197a27c2084c3630bfa179c0de9161215502c65b985df15ca4a54503407395ca24a40398b7081131dd4855407394fa281c40b90aa808b011403983a505b2555419e86f3011205e4857408982be14bc33a855b0d0e11bc9de926b2236127a039c045074a062474f852f0cea156c79d868708de4ef4935911b02be127a022c52f00e6064c0c48e9f0ab63cec0224073aaaa011629786750d0e11bc9de872524d6011407681032346413a038ccf31a3d015615990fe80a725444f480e514850146028805500a6092402840538616014608f80530112257c084895b0162258c1b2805112d201c42738d4112c2464c3ec87ff219a24f2029c11f12d62574094812f00e6014c4b3412f8dea3fa47d0880f0aa904a6084812e823f047c4ae81090251047e08f8962825f25a417a805112c9047e29686751096031c22e896500a225a427694e91e9605fc4b3811f0fd104a61f98963018e1bec293896500a20d4c4b440b189a202c46f08968823f0ccc4ac8f43127904269b5896901630144044c965018e258a039c96500a225a47a584e712c5014e4b2805112d24dac4ad895f0a3a4a0a028c69900a625ac084869900a625ac49e85ff0b2a01540288073001610f2039d0ed0a1e258a029c96900a6256417b80411dda20843fd893d00e6472c4b34073927a165417b80411dda208400f89571602162c34a807312ba43b428e895f126a0f22039c0730cea2f444b1407392be048c28c86ff01122582029c969063a014c028c5d700a2259a029c93d12d219e418e85ff0d623314058896700a6257428e807280a724f44b48679063a02c44b3858b1dda207c6fa88210f1217fc3588cc513de014c301811f0bee48c44ab81f112c2450427b9030816325a433c893d0bfe25643588cc525fa0d7c094895d13de014c08f89570162258a094c96907e614749d590ed12c6257c8e7895a823f180c0208eed10561e7c41086b1109624f4964811f12ba469402789610a32257c1788962823f24f4964825f10960fcc28e90ed12be0b5c0929179023e11c48b782d3021f03b4378410d803e0bda084c4db05ed04160de905281f326fc61284d517c503aea3785aa81d3097ca4a40dba50e18ca06bc67f2621031e06385851e7e3b548a982f481a7180440a40c78ce64fb406340c9a8fe49e2063d1531daa0bd42c28fe91e2a16a42c78e47249902c606386cd0d32390c05840c7818e1bec16f8699056a18d4925824106421e7441190151dda010436f84d90bc62592063c6fb05be19e434c82b50c06183c478937124760c549e9851709a205fc2b988e70a661b7c90d919a81631bec16f831d0cf21b3415a8fe9015e180c478937124764c449e9851709a20c4c120817f1e8215cc65b9044815f1194a6040aba53e296c0dc8ad681532464646400ba2ea002a053ce1d08f5029615780748113382c79b40738a76257a038c5e712b613c4389405580aa01c4039896880e301c4377863b1c9e117c42586e9055101d60e7800080e30154039807112d101ce4f789650c22450c3838e511c1e3e82038d3a110962f2202ac84b061d014e4b4805312b2015417b859f12c9015602091470a664a044b1405392d201544aa80530df6258a02ac2e31bee0c542688eda80a700e491d895705b6014c8ac896080a714640b1895e80a3517402881a300a64dcc8704053838a014634c82b322a225942f291751afd013e8078410809351fc75d8f1c807f48dc4cd403b8cf620142de403985be48ea018ca3d005a2e740918039185217fc0dd8031185a24bc17b4031956e00e461485ff006230bc358802d173a048c8688033162900e655b803926d600fc0168b9d00722f542f0803b185500fe01c802d173a00ec0168b9d0072434458a93070ef21d7c0dc946703d500ee86886731e96160c8a8823d0d52287a01cc031185e00b45ce8c2d0072010477688210eea2adca20801f16bd00e643d8c2d162a30ac01d9204806300b45ce88dd09b618445af8b1504b200c42c28ab728821dcc7678444806300b45ce84db162a23fc9da8c2b156e043c96c402d809200c458a802d16be0b7409186b5007e30a4335803925b9012601c8031162a00b45af82dd0d6a048c616866925b900fe122955700622c540168b5f05ba30bc3408298807300b40188b150bfe18046148bfd007e30b47f486f52aae3e848228c2f08061a0431d8241007100fe2ff8c29005a00c458a867d048a00e658a8b5f05ba540c19081f10f324b04a608df5185e180c8c5402d80622c540168c2d0cfa00e42ff860118522ff42c28f3f17aa17a434e803b9042) (ReplayFast.packedGroup 6 0xb84519430785ee0c1a093c9ef05c228cc52891c121f60d7c1b3812685fb40e42d042e185c20bf44f7431784ce0b4a170c31905c20c5c184853b18b10c66956831705c20c242ca8ab325fa0d8c1af868721ad0c5e2f29303008d0c3e0fe844e85c3048c2ff82e10bca10f2170c1bf008d098e29882e1082a01ec1314309808e0c242a282f686130bf4183c9ef06150bf62a28046831b428437e8ecb0c72063484183390aea3abc7c642fb8cea13cc4d88ca085f30be417d419d833a011a179c34d25cd098e03589c8820317dc8e685fa80ab040413180210d2e01549bf42ef85de3e8484f8f55221e40aa178d4d128e90bbe7be830e803724ac27989b100350bb635e8e730efa094c13881b914190bae2be85db1a2d0b9e0b78e2c85cb25dc4e7894d0d6200ca15cc2f3059d0a8e61f827485371d1c75c8bc6853313541774293837a06e451a428580a206f44d341f99dce42c44f641538a3a06f42fe836702a5072e83686e6833b3b9c039411588de388a066c36505dd01a635e8c610efa1f7a033c0e507e1019632490c480573b84039401d824238d48858f451b921b6c2fb401b9baa019c0348d591b6a00ac6a2828d051236bc6ed819d003607e469e401b9baa00ac6a28285051a006c00e8d8f20ba14bc23790f3093a169c7e9402b80d236d40338d591baa09cc42080cd0e6e1d0c0158d3d00ca0a1c7ca8dda80cb00744098d8e805709cc0338d5910821cf40e587370e2e03340358de500ca34740348db51baa00ac82f81151bce50ac1438daf0e02440c1a583490b62377c70c8ddc82531bf4094428f8afa428a13ac07322a609564c38051044e260c12a85d70bc626140e980b084ab54cc49f423d8c8608ee020869c844f031c03941818afa42ac0de85db216905de2829336829b06f4138844d029a1dea058c0b1044e00fa058c181128617fc058898900a219ac03b90d112da4a443be81770d7908ae16c90328303250c0288595058e26844cf85e5260502c68ba822b133e0c742ca82c7134201dc0288943016217fc4ce81810bb625f440d82358a2e4a9a115c5e50b2a0b1c4d080512606250a113c0c71331088e37b86a684430b7c2b185a2843b134c74e4145846e051210dd0911c8908662ff8f9c840311bc1d641eb8b1638a20efc52f2149070e28e84928053188c01441a591ea048a0d1c06916b90686269848c83370ecc2ee41878cea425a0c2c2df0ac5060e767812e8303250ca1c898882f34de4770403f945200fc5c48a9f02f2434458193070302061473a80771cbe20540bc803f17122f3460b41798302061473a858700ee2fc433c81870efa20ac776869f09a23ab43898c170d7900fe0c28bd702f22d3c2c381831606097c0cd804f007e2f840d08bf103320b5c63341a182f22d3c96d819b8302061473a8077182e205472f81879336061c54f419980823bb20c3ca29030a2f5c07281b904e100fe2998181030a2f5c5f38f8709ce2a7c01f8bf0830706040bc8b4f11ca2f9c0c385330332305c0c18ed90caa062c0c8854a830306145eb8179169e147428c8181179506662c382e31452061473a807725b9061e2c39359145106160bc8b4f0cea060e9f68be68303013c5f04179953e06040c18b0302f243445c4417982f2161a0c1c1830ee63b840dc8a28830709cc3bf858716060f2c4948bee8303161c5f882b50dbe0104a088fcf145105e616f8f2682ef1bf428b86711ca905c61288fe103c23932057c0af1fd105ae5938c5905c62eca0aad40d165105162ae8e911d31049e3438030808f011c0aa81271539011e0a28047159e1bd49c78122828b05145668155153a2b2c2ec857d13ca17fc0238acf2aae2b443588ca522b90556023936b159d05160238acf028a02c6307858b0dea55ec0588634828b011c5678145054e24a20a2c04721a62b3a093c3b31991011e09389e5008e17fc0a58aca808f011c5668155028a048c093889d02cb3fa411d8201258105160a28127029720bc9604145808e2b3456585d7194a10f2093c699024e1bf40a28129159505160238144824f279434c814b15a2011c566889d024e0104785812302ba05560aa8aca82bb08ec17a4127951e1a64093814b8bfe18040ae8aca824f2b4453582e30d621a64566867b1132226c093815f1596175c93a915f104220ac29987890f3e052c94c415f8c3e0bd20a5c52f14d63b7c4f78fc715824754039412785c61ac433481230062057c7ee40478cd2279444c889b008e2b2c2ff814b14d60bdc33e8a8f024e2b4435882e30a76048c01891f502bf1b5419f8ea31dba135c3444127808e2b2c0a5869305ee27bc78990f70612049c82584fc8297011c56589e5194a052c2ff951d1d3e2a3c16d91ab2059052e0238ca50082279456585ff0d322b4477688210ed651740a581f127222a3a023c89d276a438434c804702bb390c55540478d320bd47f4804713ca18042c28ad106fa070c0d090d5159a177c7854145959a051476f85951949055e0918f0a82ab329476f414b959e0104a8e8ad115960514785853b024505162ff89e4825f4b040f892a10ecd04a63398585105a220c12b40b1a1b24a1a039c073016204bc5b9814516de04a49fa8030825302c40978b73028a2dbc870858300e648e409484811da6061c86a414582522b9453e85e5114104be9b580728163)) (q (ReplayFast.packedGroup 6 0x48140e982c0809300d4410807f00e21e2404186750a4201248a6807880931e243b5805d00c201242ff808583760852041c7890106021405b88bb23c2224a05bc00705ee1e2426d80410dfa1f0c44186570caa022c05b91e111923cdc45c40b7800e229c79b888e8117018c02e85fd08010216003902305ed020e05b807880e320843f38083217601c203cc89f23c22302038c7e70f12017c0318071010a478403c40858fce1e2445d91e100e1020e003810d0dfa017c03189151fb22f64480407f80fe001c34c88dd025101fe03f822681033fa443287e70eea1dac02f806300ba01840da821504d61aec300864f1172140482283eb117901fe06388210f12478402340799fb222f2038c05f00c6224c7ec88948093001c086886523c2218201ac8cf018e23444448035115221a402e806101f500d644488cf018e23440038041006a235c9818868806b222446780c711a2017c030823f116a0874434400780be018c00380350a5601243b487e51d9e01c418c891b118a3f6416b9029121101c6003805f00c200d446c893b0116235402487691d9e40c446282d70d621dbc063804f11f6495c94289090cea4e62024c00710fa00d404588d500ba031c86e892c806b2494003c08b0172001c02d91b8800f001c467892710ea22bc2a08046800f01fc338807904be1a2c02491050106001c2f985f103fe016c013807105ae00d49d187f1010201e416b8007009217cc03f867104be1a2c882808300e207fc02d8027006a4e8c93280df019100d601a807905ae0402024c00700f200d416588cf05ae018c02e80851a26012466e8101826640ca024c06300ba0c7c68280bd0091021603c803505ae021201ac0350e8e183201ac07100f2097c345808305ae19c401a8151029214c488a9264806b01fc338807904be1a2c882800703fe016c01a802680ff01c403c8121242901c603c807105ae1d1c3068139206501c603c800703fe097c345867100b644142f992a2800f01e412f868b01060b5c338807f000e017403082d3258e0b3409582870512040409a812d25fe332c66d8b8519fe3da467e86a522164994266911300e1040603c82d7010604ec75381c50b0a4d5c080413b80f20b5c12f82cd02560a1c16981210d1619c402d8c0b02763d1401391050bf504ee03c82d704be0b34041812b0512499c169868b0ce20174030808519963384a7392ff00ba002403093a319b6499408384392982002a095c25f05ae0b4c02e806119ee04f409a80611a66011c9cb885301c303940184083a73601e6041807910e9020e43488b500be0184041407980f2017c0308e8500e5021609e903281075084444407980f22204464805f00c2508445340818dea18e48b58efa80f348ac199813b01061b8403c8cd126561bb433880070102016c02f80610aa244446a781430bee48d46a385930a621b2c03d84050e16051c6a980e11a421f042588d5480f34cac342867100be017470285f30be239ac0bd94f120ae141c03c8ccf19b212e492091e919a9020e09d86850ce2020c2f8929b1cd61b74a78408382760bc499586ed0d0a1b3433880850106017403081730a1605d4284812b07ba4154932925b1996034429886cb0bda00240988d0319b63d7c8c241738d0a19c402e806124aa4a6c8fd8173062246a467b828121f904ee3768671057204ec199805f00c601846a882370c2206c2199c6850ab90bc63768671027704ec09e86ca85731a14338806300ba018467d860d0572495473585090bde4ca215cc05d00c6018467d860d1ca6008417840b9811602e4295805b026f13c437b88e708c238ec77440b989ce02e4444888b10c20174063889f1e960b042be85d90c5102e627393d905ae0ccc09b80e50572219406380b8826f0b5c02f8061026e21bca1088ba826f3f8c29586f7272e20f40a08147026e15e4707860c866701740308849109a47843c6876f2076031c42b40b980ba0184072902705722302045c0b9011608b62738e7081f740ec96a876c811721f405c92c3125a022c29582d90dfe06ec02f80610d96228c0e28c891fbe31fc16588c48117228c19988c5017203ec120819305b21bfc02d805f00c60174030887d0372083c1ac87690c9e093c3f282cf229e52f408e822d1236022c8758502866747843c58e5f288221f218cd1e111450ae681791e0817302e449289111ce2134427180470062214c0729018817322dc05c4071858201740308071063233ac67785f10b6a33d2038c2c1057201740308d010be201c218cc05d0b6e16e468c85f119f10ae6031805d1a2a33c205cc319016f049429282d900b6017c031805d00c21bf48a6856d0cb232046418c6b086e0ae42f880b7017246b218cd1f7125a228c02e8061118a47843c6876f207621f2183c4e31ce108760df8fde82d70c642fe82e102d6049c513836321f605c629d8a5082d727bc1708a3313de00c409393a902460b842fe8a270bc608720abd51f008d049e1838319024e055c0e9816a82af17f4170926f06ce29142eb815682d7049c1998319060e316409185fd05ee2c9c0b580470d6219a42c686bd0e2205c2093cf99024d0cce18c85fd05ee0b8419986871f320d7c87d8a1a86670c1c17b8bb705ee0ccc33c83190bfa074c5d0857d05ee3cd45454333863217f417b836721f6074c5d9431993de) (ReplayFast.packedGroup 6 0x217c02e805f85ae04948bc858501d620b418b405d92a2273402482550d62014418e885f037e01741358271251e093c071897b024a44aca5e937d1f5602d478f842e80bb013c4d585fd0efa00d44da89c700b719d49f6404980a20b7c01dc253267e254201ac66d1f01008e0dd85ff048a1e7c3b8906f064208448218274802b2d4c8378b8a80135014552400780b6001c0048821002a08ec33d82c1276a008c01d80070012208400a823b0cf60b0432180410d42066403f8fe911fa06d405b8357114d008e01d80070012208401a8015047618fc0cc804100ba008c31489308077001c0048821002a08ec33d82c1033222049f188748047001c0048821002a08ec33d804905810056004882101f500263b580150046002405b80b902023fa2011c015004606d47f4806300be1f9c7ec803b002a1f0c3c480070cd202e4045851d10f201e448a860105ae149409287f718ca461a01dc1b5002a1f0c003866900463fa405c808b0a3a21e449886012079008e0da886f112606fc7f48900801300243ba800710c24a3c135823d10c5005633a80090f12001c00a803b27da008c03c403b801224840038023a4ea14ec1604015800e1a6402d816502bd002600a8009010a19d49f68861000e1a6402d82e100e2227a00ac10d00131e243b5805d00c2478400488652076020403c4009810a1f9c3ba876b00be018c02e80610012005401181b504e209ac071864f1fca00ec05b8215025623ca038c2d7072900ee02f806310da020c4394023802a0024003808510461f9c3ba876b0cd201740308fe90a5e11ac01180df207621b49df887280470b5c02d8fe5024a45e407780ed04ce4d3c0134015801200d400380850cea208c3b5831d0cd2016c02e806106be00547f4852f05ae008c81d886d0bfa49bc9b682c110e6162c092917923da21d49a28267030e2d9446c88c280474fb449040158eea1dac0da81a7251e4bac45580b710c500260428009000e1a6402d82d7072a0712004c085006a19d418e805b0012005c00a838905ae442c0ef826301de01ec2b481688013016c3ba8085025a19d40048025004611cc70e83e90b220dd41ae84b30601002602d8085000e14b43c491e10fce1fec02f806300ba01c4326864f04a200ec0ff8df101a20e1c97a813b06be0dec02081e3021e002413485a119ca333448a85f10596140c674816719c5043e296805b007607fc97a805f00c604e42038d2304d2352a068c05b021e00ee128864d00b604cc0a1813d19a203440138fe9007604ea0a1c05b00be018c0308d510bf603447a2413d80b6101c2d7813b0076497a09dc13d000d04ce128864d0a5a001c02d8387026604ec20392f5007604f64f788b08277018c0308d7704d234d2099c05d00c2338413480088077001c020805b0042302c2c981b3100207341608603007501c60038085103e37d441388090fce1e243ba805b04da038c1c381330cc211d46f8880103fe302c30181cd027601040d982c10cf6484ca5f8070827700d400389ef11624914a5f8930826702143ba8035000e09b4071838700b614b418e8699094604cc0ff80270276101c159805f00c604846ab413b80b61dd4003826d01c6346c096867500be018c02e813b1a12334c2f885f3059634443338d07095e343436792eb13de202c498413b80b607fc0138775006a001c13680e3025a19d418e869902722d2430685f305220ac209cc05b03fe2cd2099c0850a5a1dd401a826d01c6128c02d812d0cea0c7402e8061026633dc66882d702420074539828b269104ce02d805f00c601842038d510bf604847a2412d8cca093c13680e3038e12f413340df80be018c47b80831229021604280de82571aec280410d8f1200d402f8061110e40c489f82bf114e221416d823881bf02e47f481b5021a037c080c1b50ed600d402e8061020104363b5803500ba01844378101848a083a05cc76b006a017405c810121ba21ba080c0b90ed600d402e90dd01bf21b4430806300be1f9c7ec88730f124784027886481731f9c3c4803500be018c030890111ee3f6448a8cbf009e24c481888c0810b20ac3cf87c30ed6001c334806300ba018404280b90a3a037c7f488790c02084c1ff87f7048211043588ecb1261037e031805f0fce3f643c487750ed600d40da80b710e6218494791e104e2218c4d4886481731dac4808fe9036a21bc05bc05d00c255aa042c7c30ed6017403085fd0116021443740838a36140203fc4d1000e48e41cf88ef09a62432038c03500be018c03089312836230402789151fb24bac480404980b64ed201ac071006a0124003805f00c201fc17b810d0332136c041407f8092001c05c80b680e301c401a8007036a01fc17b80df1262086c1e440df80fe001c0248eed1252177c160407f809200d40038199017206f4453951d00fd02e600380490332010403880351262547405c407181be01c40248007240a0b0491c8ade81bf0124003869900b648146f982c081731a7433d82c080ff49d41604071809200d4003805f00c201c40cc80df114e249c06380b9037a3f7c08688c880e300d437e807f00e103ee00380b7a40a24a41604071800e00d417b8071009200fc458867d0bd202da06fc627006902e60038049033200d43138930816f1a740034083914e3f7c464407f8ce6220a038c0070092)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c1e78fac825f2cec5e0860f174a2a2c0918ba320ce2e7c8709151293206d431b8403075241aa06dc0db0c6901660898821008219a43fb8f0b0d660162096cabf0a320162089c12d0226031c11d867b00823bb4099812f18bd04de81a890702821722099c12d0226010435084d11dda3e7c5e08f8b20a219d4237903520ea421c663412f847619ec0208eed267254cc52f412d9daa044e08984db0259044e089812d825a1a6400182f4825b0104776812b98aa0b8452a411380821a84268823b0cf60bbc089803109a60b1c0958c5105c22942095c6171d3e43dc1d593a5053e0a5c741412782c60e2a089c2ef0476044c33d8643008e049c5278c511d3e0b6c99f412785c205c2089c2ef17620c2450b410f93fe0d944ec85952a1a0a6413a410da11229e2046c6bb064a0c8410b81591bf1001e003808c8203001c8834011800e004207dc0070e51037e0038f2e81bb001c39040d1800e1c8a05fc0070e4d02e6003883a816f466402080b72a6602e433a852b0fd214ec05f40b7817201044ee853b016d02e62ca82c7008202e45528a99132e0bfc54b845d01a2396454d83eb009e300451c40d18b2a0b1c552819910421fec0208997153201dc4ee85ff0b4a122c8f940b9808254cc068819901722082068c595058e2f7482880e5245102fe2ca82c701ba20843ba8ee1267502e651180e5229502dea9985ff154102d60ea861a815f0d9c0de85fd02a6193432785a3247e070a052c363154d02562cc8ac4811717fc40d40838d9a01feaab807a80eb39c413f406f89aa4dda02ec4d50199009603d805d00de0b1caab9091188e4ed4012807f010608fc03a4083aaae0cbc0919091276a01f48a28082804b01bc16390911fb61c1c72891291c1e1fc4012801909c23e94250407583ba01d2041c2eb149501be0418fe700de394203ac07d055601d4590408391be46e45f1405d80ba020c3e2824881070b1c03fcf710491017603f808301162a6c163805d1695022e045809515861bbc052409581161bbc04a8b69014b18440574095865e022c04a81b51fd230f204ac08b1dc21dcc767812f187901767f481b500ba3b82045c08b172217f49278b3d119a025405292ef276a331433d8baa811702540458a7b2a662812045c0950d6a022c12980a502d61a4418690910aba18f416d85cb03e20aec76540a5812a1ad404581f50d3a20843ba91951dc10256020832f024d022e55485fd0b2a022c0fa869d198a208455a87fb0a76157a045caa90bfa225c5608cc5276a4862041c0831fb5021651d82e11841020e7b880c717bd01fe1858083058e1bbc34c9225047e07744f782ab00fd020e9a3830a80ff2c7403a8c4480df16147d08f3f221d01660378c4f0d1601645f29297188501ee03d806f959201fc6248699123e031c0ae812300de309a03fca4d05c254cc02c8be50bae3e7c626405980fe016462785e90d4220840418c4925d22b22041c05907660bd202cc0831892021402c92fb184d02260e785e1011206f46604085949a020c6248c4d0bc206ec8e588030ec2471c59181ef048a43445d74083818e310a040c0e5070901fe4e084d900f7313c8a98c4280b32b240de8481123e01ec02c86bb0a2e048c09b89c128024f745f2407b9592313caa2806fa46e270202cd36b17ca0d942f3814d01ca270202bc0570412083464b4057991208146454037806e016405d8d69017a36ec04a80932202343c65180570cee43bc00b80191afe34e41d8806f0e32078439c8001230a075c6a182950976173201bc059017e37448808d0f1b9651ec01b8dc680f331440e78b2480c71a048fc40498bfa41aa01dc9c70076264c02880c7139a012422e806300f2007c13a8ee10ef21ffc3b789510bfe472c03e945d0c1e07c49dd91ac80f3018c01d899310be0124759845d0a52031c4bd82af038a32344198cb9031a0c9c6bd4063818e4982030cee104e9012601d8993018e27344d58049137e147c030807d0bfa1bf402881bd00e2200c3be8ee104aa0b5400f883312f60abc6468eab00e901862fe80c700a23e7c05881bd06c6179c61f8255003e20cc0e282af1919012606389cd135617f401d899300a213d4024801f04ea06f477087790ffe01c42e7807c80933b544ea86b1018e00ec4c986fd00a225ec3408251009201f403084610ec60292030c9ab139a00ec4c980b10e1211b45ec89b4809325ec4d580c7139a01447cf8109016100ee024803b27e626ac4df86b300a219bc030945d1782183c0f884cd12a2180435e877100c641a44e64063a1c2383c7774061807626ac03e806100c501c62ed927680c700ec03180c7138d018e4a880510cde26ac02489bf26da1ff49f986b3139a498471b821924e2267c1af836701c617144da40618c02254201dc0630b0a3cfc17a806104ea00ec028406380c209d4028806313aa00ee308803b05b64ebc9194063800e018413a82df139a01441298049137e21744a892610bfe480c7708e770eee2bb483584f702261dcc0f881f3015a37d4a2e8ebd0dae181403e4061863a0b5c0318061035a49844e392470bd5018e298931504150186a2e807d05ae012403185f7297e01844ea82db05c60b44166897b023a0eea031c65527da271a030c6030c22275433f93112092271a02ec1830ee5012602489d511b2271a024c04904aa) (ReplayFast.packedGroup 6 0x2b0a05dc019187902a60dd9488813f3bb4415879f1e0e4f94a484057a3421d5c2ff8a308097548c3468f8b028a3a7a00dc0ad0c121e5c3f980fb0202012c13b400581ee54ec06580050d7e006c1ed863a8037006c15b8ca7000a015c64d81e71921015e15b801b8d8a1b1c33a829b003619cc338809e803702f405480bb0d8a19cc33880570196006c3a381d10566419420a83db194d006e05e86710035032e9bd80a880af015c26880f5260a046c26886530cae1d6498240578152180c00286bf0a66015c8c880f50aca18ea02bc0a91e5a02ec0b78c150cea032c0678f3100ad033e0a1895309ae2912065c0cb0152033c75c8c76819f02a405d816f087e050c362856101e255d2065c0a91e5a02ec0b78c150a6654ac17380cf01961584078d197032e0f6c7da40cf8c060adc8c840cb800a19d40a182b71936324464c820312a6291407289ea81531b143638675015102f600280bd01960f6c11940cb800a194c33a865718ea03c406784cb07a208ca05ec0cb0ce619c433a80bd08c211740088ca3071e327c307819a81ef001435f8634819719c417d40bd800a08ca02bc00500ae31c4636820318dd02a63a38bc680370104157400581ee03fc32c80a90ca602f414e833502e2040c00286c50caa1afc338867521aa174c1d784b5097e15cc00d8e5a817b05c405480f7000a19543298329017a032c2e94171815203fc07b80050ca6196415083292a4d02a607f81cd01ee090433880a9066a0a340b88c8718fa05d401d8113104e1d7c0f641758d8a1b1c35f81071f4a06aa0b8c0ff01520a3407b83350ce619c4020803b038a24646428c7b020e3e9463940a981fe328c02086730ce2071405440ff9252001207bc0f71d7619c41558673038a32343dc89d702864fa405582e3193903de75d86530cb219c407b8231045e505207bd47f293a569a07ac6730cea01de7dc82e11295001632a9537017a3b1400286bf00ee3f048e84077800a02f403b86530cb219c432b8e2f01ee13146498f8f1cb650541558c74813f24646394005813e027436286c70cea39043a3800481973b1425a8c74816f3efc3fb4077a33e005c720403f85be3b72008c01122a600fa021caed1d0216b201fc03f0266004201fcbe9016e00fc06589dd008601dc17540cb80220064008804300ee00fc2ed828f1c2502de00c8010808702dc16382ef008502de05b8a2d01962a92021c0b7008605c45834043816e1aec0b88011154a060402140b7816e03d44ee40b781ea02dc07f41198d7601c40de8de281ff004400c803f0d7627fc12991991bc601c207ac51700224a9c0658011003200fc07a831d0a1a05da07ac0110dea145c3388e55150d032e0088019007e472c401877d0a2e510405b80cb04562cda065c5db023d02de11a80108087006401f401182e600fc163801100860bdc36f816b01ea195c33a865913de0e3c05b80cb023203fc511411985ee0d9ca9740ff80ee2bfc54c8bd30a364bda065c2d70e7502de17b89ef00ee2bf45108a97178a4bda058c2d7059e0b347dd811d061d010e00881730162010c51340b1807e02dc058404382262084020803f05c232f405b8050802b07340b4401197d614ac00a82d7002240a45ed401197d6031c01f8aa3145606fc2ff801117c601dc28c930d24e100565158b530086005406582ef05e9032e551801117c600fc2ff81bf20d6146428d8bdb17d62f3c33a82d90bd5010e5518b531716032c1638042819700545c58aa316a60bbc021c0ff23c900560b986de80232a8c51584f511da14940b9803f0bfe06fc00a82b5009e0b5c0928175200e45e40b28043002211c48b787b526b500463378077102a1f5c35e877d007e23a45ed8c03071e318493d8d490b0215fc06580e702323b040084175802a013c90e867527da2faa00aca2b02e600fc0df85ff058e2fe45a98ee10eea1e6c835817502463d3400a4175945605cc01f81bf0bfe2d4c8358ee10eea1e6c1638bf9002a1bec29282d91d36064c90e853d1db105ce0a582f482e3052c16340f5807e03d49f6816a82d30b6ca4a4043808607220b3c5311ffe17c4209416584ca4d3a0acc0471ef201ca0a1c68f0c2242440a140fd8296136c34c906521420abc07e402b994a00aa0a9c82d04ad006637a880f058600640a986f502b20ca4864415980322f340ac40eb824649c200cc58502a61bd4aa7868b1cca13a400c949d10b232d40b2814b09c619cc07585a9072212ac1528f91221650f20b2c673051a07642c48e1b23bd054e37a81531049028618980a12089054e37a880f0dea18ec00c81531f42102424c85c30721054e37a863b226a1a8c0b281531f42100ca464153803232d43398fe91f42170c0a98fb682cb44d4154928d02ca44d45e682a882cb052c37a863b018e3e6c73081598142523200cc0191d4e0de41bb942482a73df424b41518c06448a0a1c6ef0c6a1b949d986e2805700ac02341418c0200d209ecda91bb104ee16b8a72825f00c40638b9f14262a2c09c8ba3025e2e848e588030efa51049ed8b3a82732e7c50985ff025e3fd45d0412f825e3e7c5098133174604bc0638b9f1706178c545930327c62e92097c8cb276a232ca2e8bc10b1604cc5d1812f03fe284c1708b9f0ce60d6c07592268267162c5e0945d0c1e19c437a8f4b0b324b5c916957b0352)) (q (ReplayFast.packedGroup 6 0x4faa026ca6d15ce2e1c26c897680974cdc52d4043a2aa094433e827d0f3e494c6fb82e3107e423c9f2842b043e056c056856b01a100be0a18023002237040178ad7004600446e0802f14da008c0088dc1005e050c012881f1bea20843ea804324a647ac0bf8533008e2ae44f381a11db22ab2021c02300223704548802f8286009440f877f10421dd401786790096010c58b8dcf025d012e012882b0f3e207c3bf88210eea25dc7fd898f251e3d1c0f093e48087050c01288210eea2994040924915ce1474685804f161d00be0a18b2f139e374c61a402d800a4042012d0152b01008e002804a801b2cbc0558fbc800f003400c8025000e2ea40038025009a00440118af1001a2a3415480890b322eaa012c025009a0044016800d1ce2138c091802f004600640218c2101ea2b0c1b0825100dd010e026800d1ce2138c01283f300320e3c0088363038a46542f38d86805f00bc0118972805f003400c8025009a00440288109137500b6116800c804b00940168bcd001900b65fd800d0032301c0268aa91ce2134400880cb13490096183800c804700348688007174e0034042800d000e0134008898b151a04bc26a80cb01ed001e003800d017a008c006808300f6001c534802527aa00442f3804514f6278c054875d20dd0096003800d02662b144f18005001a001c37a808300f61ac4175817715820b7c8858a7a8047001c4f1827311c6001c18e800d05520252003c00d005a010c07a80070a5e00b4012800d00461bdc27680ff1119008e05d800c800f00b4021800d000e006407a80231841001e0168043004a001c58d4023801a1bdc2958023005e0092016c02d001a04cc03a800d0dee14ac02b81bf0bfe008c04f807f09e2004402e9383184501fe011802500ae17fc0df852b001a1bdc03a809f0d6219bc03f80b90efa1af4066805d00224f5423093d7115a191c9218b051e2d03368e58c228173003413880e51d1e2c4a04fc00510061df47708271202625fa03ac00d0dee14ac02b81bf0bfe0094276807f00ea021634594fe80eb00342768f4b00ea2c7c32e857d1e4a406c071835f270209c203fc0ff252100b602b8023004a1ac42ff81bf00fe00b400686f502c650e4039407f890203940754057948e454c006402fa492139c07f4023801a01fc4a48023008615044b94023929200bc4d286010d6200340df824515da4b3413a897305ae097c0118803006a01c49e489af137226f41118010805f2524017943904e900be96d800c800f0b8c48780311372492407287730eea00bc6fa879b248a47ac19083230452056c21580ad000d010e0218a4900320032026d36b0019010e002800d003206e412286f5008601ec8ff8aed01e20b5c12f910b00ae4e7c024c1b9048a19bc1568e0c80870034345823f0aba3c0c078400d801a00960a1807a801b0094366800d0086040c58e804916d201348458c44809b0124a2e860f0b16503a024c00500861b3408193ed1879010e0028025001a05ac9f68043140a419c4f14043804a0334006804d008629a454685e5048a06ec024809e80870134006802513de1654066816b00ae1bec33c9533037e4aac2f1804300223e7c5d5404d800a0094066800d02d614ac9f686fb15c62cf453d92a52522134407f400d804a044c415879f103e37d4413880910421e2402082730cf2033404280b9142a21c450292011e0a00e48a0815b043e02b4215804d01ba07dc3a1800d033e045c31840b9804a044c04286cd0206037c05c881f1bea208402086b1019a0b8418d8a7b151a4b24900914108aa2ad2042c0050172009436693ed0246040c042811905c22b0c91b89ba823300149f68a46817302e408c8005004a14bc16b87e905c2291a08cc0b9019a009408c8a1506362a3208cc025017219e408c8a050c32278a08cc0250172044c415879f063641bc53d40b98d9a057c01281130172037e410877514922da4a208ac28173001429786cd05ae55340ae87e91879013616f941b057e193412e825b022e1d2476087f30172037c304804d0b7d03f6776882b0f3e207c6fa88210f124d74734920122823c1401c8161044a02b421581f6819b009407e80cd1c860334a418fe8819b0014012804b85b20ff483240499dda20843c490ad019a541a012cc41149601145b58ac7028a311c0df8025009601246044045800a4fb2012c00500964be401282d70a2e1fa2012cac716d6094c02593d125f2145c0a28c47123a292c0df815300220094275826b0ee61dd46fa877f1d9e1e6c0b88b21023241bc03e8bad0dfe064c77b8e632386011423182f882e31a041748f0f10321b4c3f6827a82a72b1c0a28c47149606fc5b5804b181217f41b185e7187d05160a581038b0a054a07cc0050a6244da025c0050a6244dc5258ac701f22dac0259439175903e600293ed1881012e002807b25da03e403d8ac7004a2dac0a58103188e292c75086bb037e2eb477087790eea1ffc3cd9383009601f207ccac7004a0ecc612803b01f2051452580c7058a311a0a2c1230207001403d8ac70a624bb48c3914516d60b645258253175a040c1778c470bfe433a081cac716d6094c5258b2105ba4cfa080c005221503fe17187730eea37d43cd893923d503ee1b2801081ef00645d440f580322c72078c01916d1033630191be819706f406640bd8032) (ReplayFast.packedGroup 6 0x1e7c06e8077001200e400d93df02fe062c0c883250646090443384fb26bd006e06e801b142100be06e877500ee165434c804302d611847cf852b0df627bc158814306260024996813700721c3c0fc80e300c6207c4158df50f3e02fc6e180cf242e05fc191801b005d033e29984b10ac239f469b8952817f134406790370add018e37d8461017e49d4268885b00c5037603b85951042210c089804302d611847cf852b0df6050c9968137017e13442b792750a663f2c57b8e7c817f044c83d401b8286006a01cc775197a06fc94880410bae3b84574401b801245b403b85950cd2006c021858f000e2db4763401b80ee16540209533141e27f422581390a76265450d4009816219a4004853b00a202fc00d89db151200e454940bf8cd22acc4f58adb007349d497e882301bd006e03b801b0072400c48394df06be05fc299926f21b62a045378041240100e62ca80110086178c26c8363022649bc7008821103e2a043c48df50309006e03b89df14ee2abc16f8176801302c403b8009151229dc55982df003600442f180dc80370b7c23085e501b1002603b8009003604bc76b8367002249bc7cf8a9280371ac403b866900721e6c3ce879f0fee208c01a811314f2006c5334009950a2afc35a83670a3a49bc3208adb03a6002201cc077017e010401c8f0b0a3a278205fc6b10b2a010c7cf80bf14f2298c540851d253102fe78282411e2900e603b804102263c2c410881f0a3a1fec6fa810d11220b7c8a08f050072480406c842b048e090c0ad8461017e00443f9919d0c1102c62fe85ff13be17fc03b89ef0226207c6fa80410a561bec22e89d913b627ac9008ef3228101de02280770d76055a03bc0eb0bfa01140b5811310561e7c020859505c20b5caa680f1000e28cc50b823f025601dc16d830506060c8418a844f255101de16b954d022620843ea825f29760b340588121023a07f40ff80770062113c9b0826281e3011420891c081d701140b581131042010417086691e161fdc3598007144a295206fc35f06c64db400891cf000d0376776882b0f3e4cdc4ef40d99df23c2c8af817f0a2e4f3a050cfe91efa028402fc05f0205018e4738e3b0add006e171867d04b2036406e8783295a09ec41c80df00c620643c382290f1e1e24423879b1d2a3c14215801a81bf19f406e8783295a208c34e8517022203ac003949f01be52b2075c4f701bf079489840dd85c61e2c42280dd057a3a5427b800681b30b8c06c800701be1e2c42282bd09ee3a5206fc0d9000e096433e86b90cd2208c3c1869d295a16cc2db880d09f2018a06cc25905c619f427a80dd10461e0c80a869d295a09ec2db93d300c6042c06c40dd85c6145c3c58845057a541c74a8e15022207c4299860324e503460a180591fde551455a40b98cc202e2066c361002102f662980cd15aa02f40228c52817b2de405e831d16fe479452c40cd814a2eea065c2d9005902f676a8c5281774564003401d91b2001a002c005003902e600283d4815b001444140a9800a4762053c005227502960028bd0813f00142f54095800a1fa2044c00520ed021600294ce810700148c44081800a43c203fc005281101ee002931a80eb001495c406f800a0cda02ec0050d95016e002866680af10bc729404f80861a640b9404d8a46001a021c02502d600442f180230d32010c4f7838f00ae3bb441087d5009a0d9476b819500b6001a026c011004a178c021804f000a1a6400880250bc6015c776881f0efe20843ba804313de0e3c01182b1028601340b582e300ba02946df93ed062501761718679251e42c40e088d30e1a30347fe4057808600944f7838f028605ac00885e3049a1a844108057157e54cc52240578eea3bd458889ad24922aca027c14314ce2c6498189f4809b00940b5804f00ae27bc83a90010099015e0088025004604bc1b284d302d6013c46c80570bc61a644f7838f0b2e2e6c02dc8d90562401c1898ae11b7d015e33c867d15f5013e00880250bc6008c0038043028604bc26981950fb620a4872906115f5010e012816b008603bc07689ef009b001441e8b8d1ed637bc2c893ed22b5010e012903502d500be5778a8925222842012c023004a2ec40118025005e0044863869900b60c4c88f84df0562263c26c8dc2804b00bc01290c7164a19f4011804324ba1a7c41087890eea00bc29780250d1e015c026804f0f0a04547a984bf0f25013e34784b10c224632026c04f0099015e00286ef024d013e848800508de402c347804f101611e49a4859301da4d6c5a48111227e01ca027c00508de402c027868f0a5e198c02b84cf1c2e41048b991170bea17ec9948135027e0b240be816680af0014237900b197e1a3c2ab855900ae442c13386d92349015e00286630a5e4ca482a805722e64c741968e0f0d8605240e58eca80af038c0ce404f800a1a3c2378f8b04022fb413386ea809b0014347846f0a5e1e1480d811503d61324076834d05e654dc3339453014e06bca914043804a431c0174025802201340128ad714b6010c26c89ce808706e489e4025809a0b8c027804704a24974012925322aa423440f882b020e1dfc021404f800a013417180230d3200bc00893ed05620c4c027854100a21364475404f93ce28244a6825109b24c4c8f19120809b2cbc5928005002200bc4fc804d0a4e))) (q (q (ReplayFast.packedGroup 6 0xb5c0fe82d305a2198ca9a40158216043c16b81650122053c01e907304ce009c169801501661b22048c10b012204940b78f3c8123045c08582d701460304061809105ae04e49718f9282734b8c16840a3814610940b694b9000d045e0c4818e821f043c08b81208213042400341258222042c09240cd8a3a049c066849481ef03dc2a14137810206e403d40698cd601a209ac51b0139007635886b3003a008a096c04d02360492008c5e1002104ae2f38010824f135400840078a22001a092c513000d048628a800682370fac003411987da001a08bc3ef000d045629f8006822714f40034111824a001a087c47d000d043623f800682171494003410988ee001a083c6831cdd040e0a18e4281ff1bec77140fd828630d207bc59508a503d607a80090bfe005a07ac1431c86029c300801681e34dac08d40eb814200645ca40e9805e494405340bd808e01cc652906a8013002405e403b801200ea06fc00905d90376004815480a7002402940db801218b203ec00900f90366004891881a7002460140d180124a22067c00924ad03260048aea817f0024a7c40b7801250fa05ac009114902c60048b44815b00245da40a9801228da053c009156102860048b98813b0024608409380122a52042c0091505020e0048a708103002455e407b8012290a03cc00914a501de0048a1c80b700245304059801221fa02ac0091785013e0048c1c809700245c040418012316a01cc009187500be0048b5a80570024506402980122d8a012c009118d008e0048adc802f00244f44015a80e001a006c471000d0026014801502860094004801715ae17440064017805600a400b8025001200bc01c8b7715a6094c174933f00462ee201cc02f005600a400b8009240a422c4108cb114fd00be0148015002e00940048a6d15ce275c59685df282100ae01480150286005c012800914b6187452b40298d32050c094802f002b050c34c80151efa161417a810318d2020200ac02b0a62032c08988210eea050c0048015007200a40274015801200ac29880cb022620ac3cf88270ebe20843ba8041002e1a6453f8a0916824c3c99b824503d2093c00a402b8286005c0048b7b0056044c411866920ca00dc0258a09072e034a025c14302262084015801700122dec832804b0eea00a401c404b801219a478680b68053044c415879f10421dd4020800920de279c43b8028806f30645ac8a35155a50e45ca402b8d3214bc065804100560acc01b402b8d32050c0af8017022620843ba81370055005e0a180170d323df402f40438352076c7b094a8802f005c01286990086012c0e282ab00aa41f46bc40558086012c34c80170556071401280550cca197c0428d7880ab0b5c4f982cc8087010c025c07520c9010e00b91ef05ae01fc01280090d320aac03c8000802f0b5c03f82d704be007c02181ff002e149409294bd05b6012c2998ec90655005e0128017008607f416b954d003e1a6402a805b25d6048c02c907d01d1016e02a804303fe097c053404b822620ac3cf800909fe012a02ac025003e1a6402a80170086164433081fd03fe0b5caa6825f004e0e0c091805b29760166182846700b238ac3b2405b804a010c0ff907d04be007c34c90472929010e089882b0f3e20843f38009003e097c00b82d705a60b340888121024a0b6c003805b0c0617dc2fc910d0cc20f7c1c18fd9147e4cdc0974017995a010c12f801f0d32009416b80170b26487ca4a8077195a010c00f830301b61b0416b90a880ef005c32d8661195a010c12f801f05ae180c03d82db00b5005e16b8cad0086007c34c825f004a01dc00b921f0106180c0b4805a810732b4021825f004a0b5c03b8017243e007c34c85f703fa036c3609495002e411c7644077995a010c12f80770bee07fc053407785ae32b4021801f2a9a097c301805b05b6020c09d405b822620ac3cf80092476012e0258bbc80533b840db80fc804b00a443d800903a60092014c02904be0cc202bd45d0c1e1beca498ee2805301dc2c5887b21f21a5402d80a100de00a42c595370d2a016c049809d03f6075405a862500ae4b12037c5290c1e1bec22e8ee304c201bc73340a1822620843ba80090062011c652827101ca270a03bc58b010243e403b887b0eca034203bc58b01021a5402d887b0b1641945e086fb01925162031d395000d013e52d944115ad00e60048a1928822a42017c5850d32052c0278f3f014100262ca80230011006e05680068013002403b8073001203740318046801300bc00490a708ba151c01c801b0152419c01780b1017e276a054c009005e429c2a3801b007203743ba913913d5006e004802f214e117403b9171008203743fd85ff0152006a05fc041017d006e06e80390d6a002401790a70a8e010465e92c90bfe117403b9171003600443ea85951472001c0968195027202fe16f80d88073002401790a70a8e117403b91710036010406e87fb0b2a00e42ff8cbd150a3c2c05f810d1472146400340bfa14e11748b8804101534bcc7888e028073429c22e9171021e280c29d92f31d2e3c4426f90f328da483a004c01b002200bc02080dd0ff601dc01c8009197a018c0878a01021a467429d8a0a80c71dd489c403991b200e200dc02f00ee006c46c8f7100731a44054401b80361394435401b9f3e14ac01781131056) (ReplayFast.packedGroup 6 0x14527401b80021be400d8017003a01ca013c001004e1be431d402780023f047384017800200640a180250006048c00a82a70026005c4b889b3136e17f43588033128d005e00080190286009400b87790ef61ffc3ed80010006048c00a82a7002639c4268800b22ce0b9405783670909005e0008019028600940018123002a0a9c00986f922ce0b94494801b002e176c4a7930712f100960018123004a00a43bd87db004d00a60008025002a0a9c4b78013260e2512013c00100320a1400189a3134e1de43ff8db3000239c4268800301ee04ac17e402580d60004012801300320a4c73884d10d66009c072909922ad009e00080190006048c0098c33006628ba012c001002a0a9c586402380320002010c0fb0299007e0788000803b00040098e7109a2000c00691250061005e00080131ce213440824015a1960002009c0011ce2139c023400d81c2011a004d36b0001001e08894ba800b362c1374001800600940008123000a002400380210051001e0048027000d00260008046800f000402381430082001400081232416009406f4001814a007c0008007000a050c00b80232416009409186b10fee1e6c8378084800f00040038123004a003483540078002048c0038025000a00a4033803a8003002403d8143001200e404080c7003e000401480b723c9002600f920b004a00240028013014e14a422e80150a3200f40898ed9026204b200ac1430046021400e8015007d004e0a180128013031c00486fb003e001c0a1802500961de43b9877d0eea1ffc6fa8ecf0f36013c02186b1006a0004017845d009a00aa027c0c700121ad401a804f05be5144782817f0482014c0548ed9289a03fa029c1bf0441013e06380090df6050c027805b08ba0132025c04b004e3b9a025c01f018e00240038143004a010c000802b037e012c13588030731012e3b8879f018e1ac400481bf251601a407280e70a3a091404640438002012a00fc093000a02c40978007003e031c37d800900861474050845d00ee06fc77087790ffe0136abd821900f9010e00f814300aa1ac490580250d7a1df40638009000a02c489c8092803f0014058814300aa1ac4049920b004a048c35e877d003e44e4004401fa4160014012814300aa1ac409186bd0efa02c40bc8092800f001c03b8143000e01543588093025e0d7c9058025009a001405894410efa00d435e80a10a32116400f40078286001400380290072020412982df267e01ea003c143000a03441af920b004a010c042802305be005c02680070a3a4b72003c0a7000e040c0044007814e001c22c841500da00140a180170046021416f9337276e437201fc2df007e1b540bf93cf008d013607d81730011010e002835f004a010c7d08009038a03ec1b3804d00760acc0728d2b000e001404a8f9f028e01f41f280e8809b009409180bc808706d42d780d880830014068403d813e048a016c1cf04f100960128601005a050c06780f500b616140028129105a16ac015807728ba53040da815100f9009601680cf0b0a050c02780a901ea001409485ab01b602840da8024805b00b408180090bfe01e2016c041056a050c0168103001217fc03d805b22e239e408d803d024e00ea01ec46d001203ec15a86bb0d6e010c03e857d0cfe00f432840438d26517402b81fb00de0222020c103001217fc002802a807b094c07a402d81f2040c00485ff00ee03d403c814300b6001401584e508b6014c6b340259cee081c5764021826e41aa00fc04d0236103a001d3a70006481c30f93a70007050c06c81c521764e9c00182ab00020c4c0648d7a8007007c00c801f02e6000c00fc52f003e138c745401f803e038c004800101da03bc0109171241e51dc49580591bd602d2010c01f01de03b400080cf004a1a1c1b8835f0042483a012d0ef003d0086004892b004a02fc61f80b4803f007c9cb846f09460d7c9de9035000200242ff804700e606fc61f83310e3d007e9cb903500f1004e011851d01ea004c02280151246180c29580f5003a02540658093082e383200ac0230cfe1a0403e83310105004e00980a50125004e16f8045010900360da8fe901b1001e295810b0d6614bc0a18007006219b428b8531013a0014039800d10623b3c05682df008e05642c6906b040601e2006c60100f1001e2958040800b050c009805f0003023c00480450002003400386b3000a14bc7548046800b00540228009011e00f40234001800a01f402280010246001c359800905d6023a002c0450002005409180070d66023c00485ff03a603ec06c812b1c71000600080450202050c009846f2016007c31580051efe484401090e6803f402c8d290e703463b32006c123026a0694006400180ea007c157801f05ae1ed401681c501b200040e9834301a635f2000c04500860374000408f808a01e2035c10b0195003616b8111001a45bc29782d70222043c0b2925f2699001616b92f31efe4d6c0d1800502c900f62ff80070d6614640df9271004f039401d4015808a00c2003c111000d004e4898012800f050c085800700d6023c04b80990136004c09280a52ae9001e16b810b00ba005401e8165021e001c332810d059e0b4c01382371ff1001e16b810b000e04842b3811b289e053a01ec10b022a042200ac10b028600f400a8119024a048421f9262807b)) (q (ReplayFast.packedGroup 5 0x1400b800f0026006c16f82db000e039400a40078082005c007866f0016253413a824505ae097c0808007059a154c4d34015800a005c007801300360b7c16d8043002a19fc366801d003e1e6c42186d10a66009c138877b0fb6455c05d8a091cf605fc0398ed90096033401b4027800a005c007801300360b7c0dc950d05ae01fc481401f802e1dd43ea827122ae06e405d950c8037005433f80d70da609144218845129a1dd440380e504da09c432681e7245d00160118041001e005c0268013004e00cc01d80e504e21dec3ed8043003a455c085805d003e185400d8fc1000a3d8a00fc01f2039009e00980150d62003c00b8251039e035401682e9004600c4013930705ae1df4023814100a900b600a8251039e035408387810eea4c1c01180308027000c00a8017007e004c12882e30059004e001802f001e004c022802316c101160208100805f000c01f80150cfe003c00b80450b59004e0078017002601240178003004630ca024c003001e011601185d4805f000c01f80150cfe1ac42d68023147e2c5c5b0824505ae097c06b805b0091004e001802317fd003e00180170b2a004c01f802f0cfe005402985db037a16b46198051008a003a02dc51b00c5014e0208003002600fc0178015002e19fc0de85ad0202014600185db007e047c501402f8006005c00985db007e050c08f8a44801f000c091800e8027005c02d814301ca004c4a98041037a176c2ff91cb24a2200c13a877d020209ac03289ac8027010400b805b01ca165401782d70202459c03887fd00a6145c009402f802a19fc00b805b01ca06f413a80510b5a1de4965802e80b7005c00485db0afa03ec22640538d6203ca027c2d7002500860958020802b006402085b10c0618d4027805b20fa005405c85f6809f002402786030b62017c02086350c6603146d686cf00a604f202fc041010e18ca00ac28d0029016e143801480a301840284059aab634a202bc10122c606fc07282a2800b00149494055800a03aa01bc005006d0006099800080a700147c8404f85860002026c0050f71012e94b8000808f4d5c00040438d160002020c6f5000100fe002812e807b00145cb403b800a263a01cc005132100d60028bb88067001457a4031800a2862017c005128100ae0028a1a805300145de4027800a2d02012c00516850076268801b9d12000200cc0050552005200bc00d008d005689a8000802740cc000400da2a60002002c00122a600045e68001000a39c437c8fc10c65001600080150032005c01282d9004e090419a832904963ecc00d84fb0c260474168869b03e2093c0098003006200344818765015e) (q (ReplayFast.packedGroup 3 0x1400b85ff0116003442a4011801e03ec00b812701ca0044085804f0026094c773909b0ef21dec35d87ff0fb6124432581bd0b45004e0028017141604ac8b14011802e039400785190041003e00b80051396039400381c514ae06e412290ef00b1003602080568007000c520400b800630c2003c001000601040028017000e06f4005803f0202009477087790ffe002407d812b219a00aa005c009001a000c003803f01f6048c0008003007e001400b803d0bfa019c01c4007800a000401a40058006003c00b80050032010c0a1802314b6273c07e80290156039412282710ef21d7c62a804b002207ba002c0230032) (ReplayFast.packedGroup 1 0x9004600040038005001a002c00b812b023e000a006c143000a003c07d801113a645d4358812b129e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28991 : (runProg 6 (evenMask 217) (s28991,get4 s28991 0) p28991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h48 h64 h68 h76 h78 h84 h86 h90 h107 h116 h117 h118 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28991 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3782,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1070 u86 86),(R Z5224 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1949,Z5712,Z1949,Z1949⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z308 7),(R Z4251 u86 86),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1368,(R Z5335 u90 90),Z1368,Z1368⟩,⟨Z2136,Z6246,Z2136,Z2136⟩,(R u57 Z3031 57)⟩,⟨⟨(R u107 Z535 107),Z4567,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1589,(R Z5447 u48 48),Z1589,Z1589⟩,⟨Z2320,(R Z6980 u116 116),Z2320,Z2320⟩,Z3319⟩,⟨⟨(R Z779 u14 14),(R (R Z4819 u48 48) u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1752,Z5586,Z1752,Z1752⟩,⟨(R u57 Z2516 57),Z7533,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R Z5247 u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),Z5762,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2862 117)⟩,⟨⟨(R u71 Z332 71),(R Z4295 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,(R Z5358 u90 90),Z1391,Z1391⟩,⟨Z2186,(R Z6554 u28 28),Z2186,Z2186⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z4651 u48 48),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),Z7056,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3384⟩,⟨⟨(R u65 Z840 65),(R Z4848 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u43 43),Z5612,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2584,(R Z7593 u28 28),Z2584,Z2584⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,(R Z5272 u86 86),Z1182,Z1182⟩,⟨Z2030,(R Z5821 u48 48),Z2030,Z2030⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z368 71),Z4399,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1472 u30 30),(R (R Z5390 u48 48) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2234 107),Z6896,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u78 Z690 78),(R (R Z4771 u76 76) u86 86),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1657,Z5515,Z1657,Z1657⟩,⟨Z2430,(R Z7248 u28 28),Z2430,Z2430⟩,Z3437⟩,⟨⟨Z884,(R Z4882 u76 76),Z884,Z884⟩,⟨Z1829,Z5646,Z1829,Z1829⟩,⟨Z2651,(R Z7736 u28 28),Z2651,Z2651⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4191 u86 86) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5312 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2073 120),Z5862,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2961 121)⟩,⟨⟨Z436,(R Z4485 u48 48),Z436,Z436⟩,⟨Z1558,Z5420,Z1558,Z1558⟩,⟨(R u107 Z2270 107),Z6947,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3257⟩,⟨⟨(R u7 Z720 7),(R (R Z4791 u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,Z5545,Z1723,Z1723⟩,⟨Z2487,Z7408,Z2487,Z2487⟩,Z3515⟩,⟨⟨(R u20 Z971 20),(R (R Z5198 u86 86) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1893,Z5681,Z1893,Z1893⟩,⟨(R u20 Z2676 20),(R Z7830 u116 116),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3789,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1082,(R Z5229 u86 86),Z1082,Z1082⟩,⟨Z1961,Z5730,Z1961,Z1961⟩,(R (R Z2848 u53 53) u56 56)⟩,⟨⟨(R u7 Z315 7),(R Z4263 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1373,(R Z5341 u90 90),Z1373,Z1373⟩,⟨Z2151,Z6354,Z2151,Z2151⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z550,Z4583,Z550,Z550⟩,⟨Z1594,Z5454,Z1594,Z1594⟩,⟨Z2334,(R Z6995 u28 28),Z2334,Z2334⟩,Z3326⟩,⟨⟨(R u78 Z787 78),(R Z4826 u76 76),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1756,Z5592,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z7546,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3591⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨(R u7 Z1148 7),(R Z5252 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5768 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u7 Z337 7),Z4319,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5365 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2217 107),Z6884,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R Z3119 u116 116)⟩,⟨⟨Z644,Z4675,Z644,Z644⟩,⟨Z1637,(R Z5492 u48 48),Z1637,Z1637⟩,⟨(R u126 Z2388 126),Z7084,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3390⟩,⟨⟨(R u65 Z849 65),(R Z4854 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z5626,Z1797,Z1797⟩,⟨(R (R Z2607 u116 116) u118 118),Z7598,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3983 u76 76) u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5286 u86 86),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5827,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u1 Z389 1),Z4419,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R Z5396 u90 90),Z1484,Z1484⟩,⟨(R u107 Z2238 107),Z6900,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u78 Z699 78),(R (R Z4776 u76 76) u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u1 Z1666 1),Z5522,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2434 107),Z7312,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3447⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z4888 u48 48) u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1844 u4 4),(R Z5656 u48 48),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2657,(R Z7750 u28 28),Z2657,Z2657⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4203 u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1296,(R Z5319 u90 90),Z1296,Z1296⟩,⟨Z2078,Z6030,Z2078,Z2078⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R Z462 u14 14),Z4505,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1566,Z5426,Z1566,Z1566⟩,⟨(R u107 Z2276 107),Z6958,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z733 71),(R (R Z4797 u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1734,Z5560,Z1734,Z1734⟩,⟨Z2491,(R (R Z7451 u28 28) u116 116),Z2491,Z2491⟩,Z3527⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R Z5206 u86 86) u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u117 Z1903 117),(R Z5688 u48 48),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u20 Z2686 20),(R Z7852 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u30 30),(R Z5236 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1974 u118 118),(R Z5736 u48 48),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u120 (R u117 Z2853 117) 120)⟩,⟨⟨(R u71 Z320 71),(R Z4273 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,(R Z5346 u90 90),Z1377,Z1377⟩,⟨Z2160,Z6386,Z2160,Z2160⟩,(R u121 Z3057 121)⟩,⟨⟨Z599,(R Z4623 u48 48),Z599,Z599⟩,⟨Z1600,Z5463,Z1600,Z1600⟩,⟨(R Z2344 u125 125),(R Z7000 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3339⟩,⟨⟨(R u78 Z799 78),(R Z4833 u76 76),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1760,Z5600,Z1760,Z1760⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7568 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3873,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1163 71),(R Z5260 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2012 71),Z5774,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u120 Z2924 120)⟩,⟨⟨(R u7 Z344 7),Z4347,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5371 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2222 107),Z6888,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u78 Z681 78),Z4691,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1644,Z5501,Z1644,Z1644⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7097 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3417⟩,⟨⟨(R u65 Z856 65),(R (R Z4861 u48 48) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u67 67),(R Z5632 u48 48),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2613,(R Z7630 u116 116),Z2613,Z2613⟩,Z3645⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4021 u48 48) u76 76),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R u57 Z1239 57),(R (R Z5293 u48 48) u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2061,(R Z5838 u48 48),Z2061,Z2061⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z418 65),Z4447,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),(R (R Z5402 u48 48) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2242,Z6920,Z2242,Z2242⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z703 78),(R (R Z4782 u76 76) u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1694 65),Z5527,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2439 107),Z7337,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3471⟩,⟨⟨Z943,(R Z4896 u76 76),Z943,Z943⟩,⟨(R u68 Z1851 68),Z5662,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2661 u116 116),(R (R Z7761 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3696⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4221 u86 86),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5325 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),Z6058,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4512,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1580,Z5435,Z1580,Z1580⟩,⟨Z2285,Z6965,Z2285,Z2285⟩,(R u126 Z3293 126)⟩,⟨⟨(R u71 Z742 71),(R Z4803 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,(R Z5567 u48 48),Z1740,Z1740⟩,⟨Z2502,Z7496,Z2502,Z2502⟩,Z3534⟩,⟨⟨Z1023,(R Z5210 u86 86),Z1023,Z1023⟩,⟨Z1919,Z5696,Z1919,Z1919⟩,(R u117 Z2761 117),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5241 u86 86),Z1129,Z1129⟩,⟨(R u7 Z1981 7),Z5742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2857 120)⟩,⟨⟨(R u71 Z325 71),(R (R Z4285 u48 48) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1385,(R Z5353 u90 90),Z1385,Z1385⟩,⟨Z2173,Z6478,Z2173,Z2173⟩,Z3071⟩,⟨⟨(R Z624 u14 14),Z4632,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1604,Z5472,Z1604,Z1604⟩,⟨(R u62 Z2354 62),Z7021,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3375⟩,⟨⟨Z811,(R (R Z4842 u48 48) u76 76),Z811,Z811⟩,⟨Z1764,Z5606,Z1764,Z1764⟩,⟨Z2573,(R Z7589 u28 28),Z2573,Z2573⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3877,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1171 71),(R Z5267 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),Z5782,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 (R Z2928 u118 118) 120)⟩,⟨⟨(R u71 Z364 71),Z4379,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1461,(R Z5376 u90 90),Z1461,Z1461⟩,⟨(R u107 Z2226 107),Z6892,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u78 Z685 78),Z4707,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1653,Z5510,Z1653,Z1653⟩,⟨(R (R Z2426 u43 43) u48 48),(R (R Z7135 u28 28) u116 116),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3425⟩,⟨⟨(R u20 Z875 20),(R (R Z4876 u48 48) u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1821,Z5638,Z1821,Z1821⟩,⟨Z2623,(R Z7693 u28 28),Z2623,Z2623⟩,Z3658⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4031 u76 76),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5301 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2068 120),(R Z5846 u48 48),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u65 Z427 65),Z4472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5410 u90 90),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2262,Z6931,Z2262,Z2262⟩,Z3245⟩,⟨⟨(R u7 Z713 7),(R (R Z4786 u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5536,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u107 Z2446 107),(R Z7393 u116 116),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3505⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5194 u86 86) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u68 Z1859 68),Z5667,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2669,(R Z7780 u116 116),Z2669,Z2669⟩,Z3712⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4231 u86 86),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1363 u28 28),(R Z5330 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6162 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z515 u43 43),Z4535,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1584,Z5441,Z1584,Z1584⟩,⟨Z2302,Z6975,Z2302,Z2302⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z749 71),(R Z4808 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1746,Z5575,Z1746,Z1746⟩,⟨Z2506,(R Z7512 u28 28),Z2506,Z2506⟩,Z3568⟩,⟨⟨(R Z1049 u53 53),(R Z5216 u86 86),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1931,Z5707,Z1931,Z1931⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3783,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5225 u86 86),Z1077,Z1077⟩,⟨Z1951,Z5715,Z1951,Z1951⟩,Z2825⟩,⟨⟨(R u7 Z309 7),(R Z4252 u86 86),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1369,(R Z5338 u90 90),Z1369,Z1369⟩,⟨Z2140,Z6270,Z2140,Z2140⟩,(R u57 Z3033 57)⟩,⟨⟨(R u107 Z538 107),Z4568,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1590,Z5448,Z1590,Z1590⟩,⟨Z2321,Z6981,Z2321,Z2321⟩,Z3321⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z4820 u76 76),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1753,Z5588,Z1753,Z1753⟩,⟨(R u121 Z2535 121),Z7536,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R Z5248 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5763,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4307 u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1392,(R Z5361 u90 90),Z1392,Z1392⟩,⟨Z2187,(R (R Z6562 u28 28) u116 116),Z2187,Z2187⟩,Z3107⟩,⟨⟨(R u78 Z632 78),(R Z4655 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5487,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),Z7062,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3385⟩,⟨⟨(R u65 Z843 65),(R Z4849 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u43 43),Z5615,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2585,(R Z7594 u28 28),Z2585,Z2585⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3882,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1184,(R Z5275 u86 86),Z1184,Z1184⟩,⟨(R Z2052 u48 48),(R Z5822 u48 48),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z369 71),Z4403,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1476,(R Z5391 u90 90),Z1476,Z1476⟩,⟨(R u107 Z2235 107),Z6897,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z692 78),(R (R Z4772 u76 76) u86 86),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1658,Z5516,Z1658,Z1658⟩,⟨Z2431,(R (R Z7255 u28 28) u116 116),Z2431,Z2431⟩,Z3443⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R Z4883 u48 48) u76 76),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1830,Z5652,Z1830,Z1830⟩,⟨Z2652,(R Z7737 u28 28),Z2652,Z2652⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4195 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5313 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2074,Z5868,Z2074,Z2074⟩,(R u121 Z2962 121)⟩,⟨⟨Z440,(R Z4488 u48 48),Z440,Z440⟩,⟨Z1560,Z5423,Z1560,Z1560⟩,⟨(R u107 Z2271 107),Z6950,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4792 u48 48) u76 76) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z5549,Z1724,Z1724⟩,⟨Z2488,Z7410,Z2488,Z2488⟩,Z3519⟩,⟨⟨(R u20 Z974 20),(R (R Z5200 u86 86) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1894 u53 53),Z5685,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2680,Z7831,Z2680,Z2680⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1083,(R Z5230 u86 86),Z1083,Z1083⟩,⟨Z1963,Z5731,Z1963,Z1963⟩,(R (R Z2849 u53 53) u56 56)⟩,⟨⟨(R u7 Z316 7),(R Z4267 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1374,(R Z5342 u90 90),Z1374,Z1374⟩,⟨Z2154,Z6358,Z2154,Z2154⟩,(R u121 Z3048 121)⟩,⟨⟨Z553,Z4584,Z553,Z553⟩,⟨Z1595,Z5456,Z1595,Z1595⟩,⟨Z2336,(R Z6997 u28 28),Z2336,Z2336⟩,Z3328⟩,⟨⟨(R u78 Z788 78),(R Z4830 u76 76),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1757,Z5596,Z1757,Z1757⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7554,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R Z5256 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5769 u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2912 120)⟩,⟨⟨(R u7 Z338 7),Z4327,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5366 u48 48) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2219 107),Z6885,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3120⟩,⟨⟨Z651,Z4676,Z651,Z651⟩,⟨Z1640,(R Z5493 u48 48),Z1640,Z1640⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7085 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3412⟩,⟨⟨(R u65 Z851 65),(R Z4857 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1799 107),Z5627,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7603 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3988 u76 76) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5290 u86 86),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5830,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u1 Z392 1),Z4432,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,(R (R Z5397 u48 48) u90 90),Z1487,Z1487⟩,⟨(R u107 Z2239 107),Z6905,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4777 u48 48) u76 76) u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u1 Z1672 1),Z5524,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z7314,Z2435,Z2435⟩,Z3449⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z4889 u76 76),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1845,Z5657,Z1845,Z1845⟩,⟨Z2658,(R (R Z7752 u28 28) u116 116),Z2658,Z2658⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4204 u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5320 u48 48) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z464,Z4507,Z464,Z464⟩,⟨Z1574,Z5429,Z1574,Z1574⟩,⟨Z2279,Z6959,Z2279,Z2279⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z736 71),(R (R Z4798 u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1735,Z5564,Z1735,Z1735⟩,⟨Z2497,(R Z7491 u28 28),Z2497,Z2497⟩,Z3528⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R Z5207 u86 86) u90 90),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R u117 Z1905 117),(R Z5691 u48 48),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2687 u56 56),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1100 u30 30),(R Z5237 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1975 u118 118),(R Z5737 u48 48),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u120 (R u117 Z2854 117) 120)⟩,⟨⟨(R u71 Z321 71),(R Z4275 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1379,(R Z5347 u90 90),Z1379,Z1379⟩,⟨Z2161,(R Z6394 u116 116),Z2161,Z2161⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z615,(R Z4624 u48 48),Z615,Z615⟩,⟨Z1601,Z5465,Z1601,Z1601⟩,⟨(R Z2345 u125 125),Z7003,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3341⟩,⟨⟨(R u78 Z800 78),(R Z4836 u76 76),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1761,(R Z5601 u48 48),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7578 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3874,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R (R Z5261 u48 48) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2013 71),Z5777,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4351,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5372 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2223 107),Z6889,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u78 Z682 78),Z4701,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1646,Z5502,Z1646,Z1646⟩,⟨Z2401,(R Z7108 u28 28),Z2401,Z2401⟩,Z3420⟩,⟨⟨Z859,(R Z4862 u76 76),Z859,Z859⟩,⟨Z1818,(R Z5633 u48 48),Z1818,Z1818⟩,⟨Z2617,Z7631,Z2617,Z2617⟩,Z3647⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4023 u48 48) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5296 u48 48) u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u120 Z2062 120),(R Z5841 u48 48),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u65 Z421 65),Z4451,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u125 125),(R Z5403 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2256,(R Z6922 u28 28),Z2256,Z2256⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z704 78),(R (R Z4783 u76 76) u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u65 Z1695 65),Z5530,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u107 Z2440 107),Z7338,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3472⟩,⟨⟨Z958,(R Z4897 u76 76),Z958,Z958⟩,⟨(R u68 Z1853 68),Z5664,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2663 u116 116),(R Z7763 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3707⟩⟩,⟨⟨⟨Z270,(R Z4223 u86 86),Z270,Z270⟩,⟨Z1341,(R Z5326 u90 90),Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z6114,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z493,Z4523,Z493,Z493⟩,⟨Z1581,(R Z5436 u48 48),Z1581,Z1581⟩,⟨(R Z2294 u76 76),(R Z6969 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z745 71),(R Z4805 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z5570 u48 48),Z1741,Z1741⟩,⟨Z2503,Z7498,Z2503,Z2503⟩,Z3563⟩,⟨⟨Z1025,(R Z5211 u86 86),Z1025,Z1025⟩,⟨Z1924,Z5697,Z1924,Z1924⟩,(R u117 Z2764 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1132 7),(R Z5242 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5745,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z326 71),(R (R Z4287 u48 48) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,(R Z5355 u90 90),Z1388,Z1388⟩,⟨Z2177,Z6518,Z2177,Z2177⟩,(R Z3092 u64 64)⟩,⟨⟨Z625,Z4643,Z625,Z625⟩,⟨Z1605,(R Z5481 u48 48),Z1605,Z1605⟩,⟨(R u62 Z2356 62),(R Z7025 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3376⟩,⟨⟨(R u1 Z817 1),(R Z4843 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨Z2576,(R Z7590 u28 28),Z2576,Z2576⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3878,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1172 71),(R Z5269 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),Z5788,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4383,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R Z1469 u30 30),(R Z5377 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2230 107),Z6893,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u78 Z686 78),Z4731,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1654,Z5511,Z1654,Z1654⟩,⟨(R Z2427 u43 43),Z7158,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3427⟩,⟨⟨(R u20 Z877 20),(R Z4877 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1823,Z5641,Z1823,Z1823⟩,⟨Z2632,(R (R Z7695 u28 28) u116 116),Z2632,Z2632⟩,Z3661⟩⟩,⟨⟨⟨Z194,(R Z4032 u76 76),Z194,Z194⟩,⟨(R u57 Z1253 57),(R Z5302 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2069,(R Z5852 u48 48),Z2069,Z2069⟩,(R u121 Z2955 121)⟩,⟨⟨(R u65 Z428 65),Z4473,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5411 u90 90),Z1553,Z1553⟩,⟨(R (R Z2264 u43 43) u48 48),Z6934,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3246⟩,⟨⟨(R u7 Z714 7),(R (R Z4787 u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5540,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,Z7398,Z2451,Z2451⟩,Z3509⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5195 u86 86) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u68 Z1862 68),Z5670,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u20 Z2670 20),(R Z7792 u116 116),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3713⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z4235 u86 86),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1364 u28 28),(R Z5332 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6178,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z518 u43 43),Z4547,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1585,Z5442,Z1585,Z1585⟩,⟨Z2310,Z6976,Z2310,Z2310⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z751 71),(R Z4811 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1749,Z5576,Z1749,Z1749⟩,⟨Z2507,(R Z7522 u28 28),Z2507,Z2507⟩,Z3569⟩,⟨⟨(R u117 Z1062 117),(R Z5221 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1937,Z5709,Z1937,Z1937⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1079,(R Z5227 u86 86),Z1079,Z1079⟩,⟨Z1954,(R Z5725 u48 48),Z1954,Z1954⟩,Z2842⟩,⟨⟨(R u7 Z310 7),(R Z4255 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1370,(R Z5339 u90 90),Z1370,Z1370⟩,⟨Z2145,Z6294,Z2145,Z2145⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4571,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1591,Z5452,Z1591,Z1591⟩,⟨Z2325,Z6986,Z2325,Z2325⟩,Z3322⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4821 u76 76),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1754,Z5590,Z1754,Z1754⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7538,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R Z5250 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5766,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u117 Z2864 117)⟩,⟨⟨Z334,(R Z4308 u90 90),Z334,Z334⟩,⟨Z1393,(R Z5362 u90 90),Z1393,Z1393⟩,⟨Z2188,(R Z6622 u116 116),Z2188,Z2188⟩,Z3116⟩,⟨⟨(R u78 Z635 78),(R Z4667 u48 48),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5488 u48 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7068,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3386⟩,⟨⟨(R u65 Z845 65),(R Z4851 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),Z5616,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2586,(R (R Z7595 u28 28) u116 116),Z2586,Z2586⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1193 20),(R Z5276 u86 86),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2053 u56 56),Z5823,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z370 71),Z4415,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1478,(R Z5392 u90 90),Z1478,Z1478⟩,⟨(R u107 Z2236 107),Z6898,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u78 Z693 78),(R (R Z4773 u76 76) u86 86),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1659,Z5519,Z1659,Z1659⟩,⟨(R u107 Z2432 107),(R Z7288 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3445⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4884 u48 48) u76 76),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z1832,Z5653,Z1832,Z1832⟩,⟨Z2655,(R (R Z7739 u28 28) u116 116),Z2655,Z2655⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4199 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5315 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2075 120),Z5891,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z2963 121)⟩,⟨⟨Z456,Z4492,Z456,Z456⟩,⟨Z1562,(R Z5424 u48 48),Z1562,Z1562⟩,⟨(R u107 Z2273 107),Z6953,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z723 7),(R (R Z4793 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1726,Z5550,Z1726,Z1726⟩,⟨Z2489,(R Z7413 u28 28),Z2489,Z2489⟩,Z3522⟩,⟨⟨(R u20 Z977 20),(R (R (R Z5201 u48 48) u86 86) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z1897 u53 53),Z5686,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u20 Z2681 20),(R Z7838 u116 116),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,(R Z5233 u86 86),Z1088,Z1088⟩,⟨Z1965,(R Z5732 u48 48),Z1965,Z1965⟩,(R Z2850 u56 56)⟩,⟨⟨(R u7 Z317 7),(R Z4268 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1375,(R Z5344 u90 90),Z1375,Z1375⟩,⟨Z2157,(R Z6362 u28 28),Z2157,Z2157⟩,(R u121 Z3055 121)⟩,⟨⟨Z559,Z4587,Z559,Z559⟩,⟨Z1597,(R Z5457 u48 48),Z1597,Z1597⟩,⟨Z2339,(R Z6998 u28 28),Z2339,Z2339⟩,Z3333⟩,⟨⟨Z794,(R (R Z4831 u48 48) u76 76),Z794,Z794⟩,⟨Z1758,Z5597,Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z7556,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z5257 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2007 71),(R Z5772 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 Z2913 120)⟩,⟨⟨(R u7 Z342 7),Z4340,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5367 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2220 107),Z6886,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u78 Z679 78),Z4687,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1641,Z5494,Z1641,Z1641⟩,⟨(R u126 Z2391 126),Z7086,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3413⟩,⟨⟨(R u65 Z853 65),(R Z4858 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1805 107),Z5630,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2611 u118 118),Z7615,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3995 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5291 u86 86),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2057,Z5831,Z2057,Z2057⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z398 1),Z4440,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1495 u125 125),(R (R Z5398 u48 48) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2240 107),Z6918,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3211⟩,⟨⟨(R u78 Z701 78),(R (R Z4778 u76 76) u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u65 Z1689 65),(R Z5525 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2437,(R Z7322 u28 28),Z2437,Z2437⟩,Z3469⟩,⟨⟨Z917,(R Z4892 u76 76),Z917,Z917⟩,⟨(R u68 Z1848 68),Z5658,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,(R Z7753 u28 28),Z2659,Z2659⟩,Z3692⟩⟩,⟨⟨⟨Z247,(R Z4211 u86 86),Z247,Z247⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5321 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u57 Z2089 57),Z6046,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u78 Z473 78),Z4508,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1578,Z5431,Z1578,Z1578⟩,⟨Z2280,(R Z6961 u28 28),Z2280,Z2280⟩,(R u126 Z3291 126)⟩,⟨⟨(R u71 Z739 71),(R Z4801 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1736,Z5565,Z1736,Z1736⟩,⟨Z2498,Z7492,Z2498,Z2498⟩,Z3530⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z5208 u86 86),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨(R u117 Z1911 117),(R Z5692 u48 48),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2757 117),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u30 30),(R Z5239 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1976 u118 118),Z5738,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u120 (R u117 Z2855 117) 120)⟩,⟨⟨(R u71 Z322 71),(R Z4283 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1381,(R Z5350 u90 90),Z1381,Z1381⟩,⟨Z2162,(R Z6410 u28 28),Z2162,Z2162⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z620 u14 14),Z4627,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1602,(R Z5466 u48 48),Z1602,Z1602⟩,⟨(R Z2346 u125 125),Z7016,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3372⟩,⟨⟨Z804,(R Z4838 u76 76),Z804,Z804⟩,⟨Z1762,Z5602,Z1762,Z1762⟩,⟨Z2560,(R Z7586 u116 116),Z2560,Z2560⟩,Z3612⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1167 71),(R Z5262 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),Z5778,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,⟨⟨(R u71 Z362 71),Z4371,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1447,(R Z5374 u90 90),Z1447,Z1447⟩,⟨(R u107 Z2224 107),Z6890,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u78 Z683 78),Z4703,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1649,Z5508,Z1649,Z1649⟩,⟨Z2415,Z7112,Z2415,Z2415⟩,Z3422⟩,⟨⟨Z864,(R Z4866 u76 76),Z864,Z864⟩,⟨Z1819,(R Z5636 u48 48),Z1819,Z1819⟩,⟨Z2619,(R Z7683 u116 116),Z2619,Z2619⟩,Z3649⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4024 u48 48) u76 76),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u57 Z1244 57),(R (R Z5297 u48 48) u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2064 120),(R Z5842 u48 48),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u65 Z422 65),Z4463,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),(R Z5406 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2257,Z6925,Z2257,Z2257⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z707 7),(R (R Z4784 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z5531,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z7339,Z2443,Z2443⟩,Z3475⟩,⟨⟨Z961,(R Z4903 u76 76),Z961,Z961⟩,⟨Z1855,(R Z5665 u48 48),Z1855,Z1855⟩,⟨Z2665,(R (R Z7764 u28 28) u116 116),Z2665,Z2665⟩,Z3708⟩⟩,⟨⟨⟨(R Z271 u14 14),(R (R Z4227 u48 48) u86 86),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1358,(R Z5328 u90 90),Z1358,Z1358⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z496,(R Z4528 u48 48),Z496,Z496⟩,⟨Z1582,Z5437,Z1582,Z1582⟩,⟨Z2295,Z6970,Z2295,Z2295⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z746 71),(R (R Z4806 u48 48) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5571 u48 48),Z1743,Z1743⟩,⟨Z2504,Z7500,Z2504,Z2504⟩,Z3564⟩,⟨⟨Z1044,(R Z5212 u86 86),Z1044,Z1044⟩,⟨Z1925,Z5700,Z1925,Z1925⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1137 7),(R Z5245 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),Z5752,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2859 120)⟩,⟨⟨(R u71 Z330 71),(R (R Z4288 u48 48) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,(R (R Z5356 u48 48) u90 90),Z1389,Z1389⟩,⟨Z2183,(R Z6534 u28 28),Z2183,Z2183⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u78 Z628 78),Z4644,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1606,Z5482,Z1606,Z1606⟩,⟨(R u62 Z2365 62),(R Z7032 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3380⟩,⟨⟨(R u1 Z823 1),(R Z4844 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1787 u43 43),(R Z5610 u48 48),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2581,(R Z7591 u28 28),Z2581,Z2581⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R (R Z5270 u48 48) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5817 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z4391,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R Z1470 u30 30),(R Z5380 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2232 107),Z6894,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u78 Z687 78),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1655,Z5513,Z1655,Z1655⟩,⟨(R u107 Z2428 107),(R Z7168 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3428⟩,⟨⟨(R u20 Z879 20),(R Z4878 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1824,Z5642,Z1824,Z1824⟩,⟨Z2635,(R Z7728 u116 116),Z2635,Z2635⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4041 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5305 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2070 120),Z5855,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u65 Z430 65),Z4476,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,(R Z5417 u90 90),Z1554,Z1554⟩,⟨(R Z2266 u43 43),Z6940,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3254⟩,⟨⟨(R u7 Z716 7),(R (R Z4788 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5543,Z1706,Z1706⟩,⟨Z2482,Z7402,Z2482,Z2482⟩,Z3510⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R Z5196 u86 86) u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1865 u116 116),Z5671,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2674,(R Z7813 u116 116),Z2674,Z2674⟩,Z3715⟩⟩,⟨⟨⟨(R Z296 u86 86),(R Z4247 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1365 u28 28),(R (R Z5333 u48 48) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6226 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z519 u43 43),Z4551,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1586,Z5443,Z1586,Z1586⟩,⟨Z2316,Z6978,Z2316,Z2316⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z754,(R Z4814 u76 76),Z754,Z754⟩,⟨Z1750,Z5579,Z1750,Z1750⟩,⟨(R u57 Z2509 57),(R Z7523 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩,⟨⟨(R u117 Z1064 117),(R Z5222 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1945,(R Z5710 u48 48),Z1945,Z1945⟩,(R u62 Z2789 62),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3787,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1080,(R (R Z5228 u48 48) u86 86),Z1080,Z1080⟩,⟨Z1957,Z5726,Z1957,Z1957⟩,Z2843⟩,⟨⟨(R u7 Z314 7),(R Z4259 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1372,(R Z5340 u90 90),Z1372,Z1372⟩,⟨Z2149,(R Z6342 u116 116),Z2149,Z2149⟩,(R u121 Z3046 121)⟩,⟨⟨Z547,Z4572,Z547,Z547⟩,⟨Z1592,Z5453,Z1592,Z1592⟩,⟨Z2332,(R Z6992 u28 28),Z2332,Z2332⟩,Z3323⟩,⟨⟨(R Z783 u48 48),(R Z4824 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1755,(R Z5591 u48 48),Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z7544 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3589⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3862,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1146 7),(R (R Z5251 u48 48) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5767,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u7 Z336 7),(R Z4311 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1427,(R Z5363 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2216 107),(R Z6694 u116 116),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R Z3118 u116 116)⟩,⟨⟨Z641,(R Z4671 u48 48),Z641,Z641⟩,⟨Z1634,(R Z5489 u48 48),Z1634,Z1634⟩,⟨(R u126 Z2386 126),Z7082,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3388⟩,⟨⟨(R u65 Z847 65),(R Z4853 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 Z1793 107),(R Z5625 u48 48),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2596,(R Z7596 u28 28),Z2596,Z2596⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,(R (R Z5285 u48 48) u86 86),Z1196,Z1196⟩,⟨(R (R Z2054 u48 48) u56 56),Z5826,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u57 Z2943 57)⟩,⟨⟨Z387,Z4416,Z387,Z387⟩,⟨Z1481,(R Z5395 u90 90),Z1481,Z1481⟩,⟨(R u107 Z2237 107),(R Z6899 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u78 Z695 78),(R (R Z4774 u76 76) u86 86),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1663 1),Z5521,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2433 107),Z7295,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3446⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4887 u48 48) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1835,Z5655,Z1835,Z1835⟩,⟨Z2656,(R (R Z7746 u28 28) u116 116),Z2656,Z2656⟩,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4200 u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5317 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2076 120),Z5923,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z460,Z4495,Z460,Z460⟩,⟨Z1563,Z5425,Z1563,Z1563⟩,⟨(R u107 Z2274 107),(R Z6957 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z725 7),(R (R Z4794 u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1729,(R Z5559 u48 48),Z1729,Z1729⟩,⟨Z2490,(R Z7444 u28 28),Z2490,Z2490⟩,Z3524⟩,⟨⟨(R u20 Z983 20),(R (R Z5202 u86 86) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u117 Z1900 117),(R Z5687 u48 48),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u20 Z2682 20),(R Z7844 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1097 u30 30),(R Z5234 u86 86),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1971 u118 118),(R Z5733 u48 48),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u120 (R u117 Z2852 117) 120)⟩,⟨⟨(R u71 Z318 71),(R Z4271 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1376,(R (R Z5345 u48 48) u90 90),Z1376,Z1376⟩,⟨Z2159,Z6370,Z2159,Z2159⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4621 u48 48),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1598,Z5458,Z1598,Z1598⟩,⟨(R Z2342 u125 125),(R (R Z6999 u28 28) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3337⟩,⟨⟨(R u78 Z798 78),(R Z4832 u76 76),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1759,Z5598,Z1759,Z1759⟩,⟨(R u121 Z2548 121),(R Z7562 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R Z5258 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2010 71),(R Z5773 u48 48),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z343 7),(R Z4343 u48 48),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5368 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2221 107),Z6887,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u78 Z680 78),Z4688,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1643,Z5498,Z1643,Z1643⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7089,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3415⟩,⟨⟨(R u65 Z854 65),(R Z4860 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1808 107),Z5631,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7628 u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z3997 u76 76),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1235,(R (R Z5292 u48 48) u86 86),Z1235,Z1235⟩,⟨(R u120 Z2059 120),Z5837,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z415 65),(R Z4443 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u125 125),(R (R Z5401 u48 48) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2241 107),Z6919,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3231⟩,⟨⟨(R u78 Z702 78),(R (R Z4779 u76 76) u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u65 Z1692 65),Z5526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2438 107),Z7335,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3470⟩,⟨⟨(R u20 Z926 20),(R Z4893 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1849,Z5661,Z1849,Z1849⟩,⟨(R Z2660 u116 116),(R Z7759 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3694⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4215 u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1312 u28 28),(R Z5322 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6054,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u78 Z484 78),Z4511,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1579,Z5432,Z1579,Z1579⟩,⟨Z2282,Z6964,Z2282,Z2282⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u71 Z740 71),(R Z4802 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1738,(R Z5566 u48 48),Z1738,Z1738⟩,⟨Z2501,Z7495,Z2501,Z2501⟩,Z3531⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z5209 u86 86),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R u117 Z1914 117),Z5693,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2758 117),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u30 30),(R (R Z5240 u48 48) u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,(R u120 Z2856 120)⟩,⟨⟨(R u71 Z324 71),(R Z4284 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1384,(R Z5352 u90 90),Z1384,Z1384⟩,⟨Z2164,Z6450,Z2164,Z2164⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z621 u14 14),Z4631,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1603,Z5467,Z1603,Z1603⟩,⟨Z2348,(R Z7020 u116 116),Z2348,Z2348⟩,Z3373⟩,⟨⟨(R Z809 u76 76),(R Z4839 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1763,Z5603,Z1763,Z1763⟩,⟨Z2567,(R Z7588 u28 28),Z2567,Z2567⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1169 71),(R Z5266 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),Z5781,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,⟨⟨(R u71 Z363 71),Z4376,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1459,(R (R Z5375 u48 48) u90 90),Z1459,Z1459⟩,⟨(R u107 Z2225 107),(R Z6891 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u78 Z684 78),Z4704,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1652,Z5509,Z1652,Z1652⟩,⟨(R (R Z2423 u43 43) u48 48),(R Z7128 u28 28),(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3424⟩,⟨⟨(R u20 Z866 20),(R Z4867 u76 76),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1820,(R Z5637 u48 48),Z1820,Z1820⟩,⟨Z2620,(R Z7688 u28 28),Z2620,Z2620⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4027 u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u57 Z1245 57),(R Z5298 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2067,(R Z5845 u48 48),Z2067,Z2067⟩,(R u121 Z2952 121)⟩,⟨⟨(R u65 Z424 65),Z4467,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5407 u90 90),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2258,Z6926,Z2258,Z2258⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z710 7),(R (R Z4785 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5535 u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u107 Z2444 107),(R Z7356 u28 28),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3503⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5193 u86 86) u90 90),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u68 Z1857 68),Z5666,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2668,(R Z7765 u28 28),Z2668,Z2668⟩,Z3710⟩⟩,⟨⟨⟨Z286,(R Z4229 u86 86),Z286,Z286⟩,⟨(R Z1362 u28 28),(R Z5329 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6154,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3018⟩,⟨⟨Z514,Z4531,Z514,Z514⟩,⟨Z1583,Z5438,Z1583,Z1583⟩,⟨Z2299,(R Z6972 u28 28),Z2299,Z2299⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z748 71),(R Z4807 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1744,Z5572,Z1744,Z1744⟩,⟨Z2505,Z7506,Z2505,Z2505⟩,Z3566⟩,⟨⟨(R Z1046 u53 53),(R (R Z5215 u48 48) u86 86),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1139 7),(R Z5246 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z5761 u48 48),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2860 120)⟩,⟨⟨(R u71 Z331 71),(R Z4291 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R Z5357 u90 90),Z1390,Z1390⟩,⟨Z2185,(R Z6538 u28 28),Z2185,Z2185⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u78 Z629 78),Z4648,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1614,Z5483,Z1614,Z1614⟩,⟨(R u126 Z2377 126),(R Z7036 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3382⟩,⟨⟨(R u1 Z828 1),(R Z4847 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1788,Z5611,Z1788,Z1788⟩,⟨Z2582,(R Z7592 u28 28),Z2582,Z2582⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1175 71),(R Z5271 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),(R Z5818 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4396 u48 48),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R Z1471 u30 30),(R Z5381 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2233 107),Z6895,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u78 Z689 78),(R (R Z4770 u76 76) u86 86),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1656,(R Z5514 u48 48),Z1656,Z1656⟩,⟨Z2429,(R Z7217 u28 28),Z2429,Z2429⟩,Z3430⟩,⟨⟨Z882,(R Z4881 u76 76),Z882,Z882⟩,⟨Z1826,Z5645,Z1826,Z1826⟩,⟨Z2637,(R Z7733 u28 28),Z2637,Z2637⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4044 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5306 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 Z2072 120),Z5856,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z431 65),Z4484,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1557,Z5419,Z1557,Z1557⟩,⟨(R u107 Z2269 107),Z6946,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3256⟩,⟨⟨(R u7 Z719 7),(R (R Z4789 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5544 u48 48),Z1712,Z1712⟩,⟨Z2485,Z7404,Z2485,Z2485⟩,Z3512⟩,⟨⟨(R Z969 u67 67),(R (R Z5197 u86 86) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1871,(R Z5680 u48 48),Z1871,Z1871⟩,⟨(R u20 Z2675 20),(R Z7828 u116 116),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z4248 u86 86),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1366 u28 28),(R Z5334 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2128 121),Z6238,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u107 Z532 107),(R Z4564 u48 48),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1588,Z5444,Z1588,Z1588⟩,⟨Z2318,Z6979,Z2318,Z2318⟩,(R u126 Z3306 126)⟩,⟨⟨Z758,(R Z4818 u76 76),Z758,Z758⟩,⟨Z1751,Z5580,Z1751,Z1751⟩,⟨(R u57 Z2515 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3572⟩,⟨⟨(R u117 Z1067 117),(R Z5223 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1948,Z5711,Z1948,Z1948⟩,(R u62 Z2790 62),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28991 ok28991)
