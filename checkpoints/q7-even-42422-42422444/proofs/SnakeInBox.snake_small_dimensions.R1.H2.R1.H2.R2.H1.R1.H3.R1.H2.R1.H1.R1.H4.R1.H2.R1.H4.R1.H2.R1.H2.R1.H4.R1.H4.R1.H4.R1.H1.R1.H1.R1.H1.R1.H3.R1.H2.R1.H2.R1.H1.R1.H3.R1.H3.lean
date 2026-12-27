import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s36234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119855827861528) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 1008922871206674456) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 1035930175990972474) (lf 121510062301387) (lf 121510062301387)) (node (lf 110620845065368920025317422) (lf 1103496271471706186) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9739988966106397196292) (lf 9329000500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 112157300195368) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 8855401042256591503444) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 828753600296828940) (lf 2007261) (lf 2007261))) (node (node (lf 11879587985) (lf 954875276826345483) (lf 11879587985) (lf 11879587985)) (node (lf 12886417590) (lf 981896874993221684) (lf 12886417590) (lf 12886417590)) (node (lf 1558295504352788506) (lf 1103466580228128776) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457321) (lf 972878684917268506) (lf 3457321) (lf 3457321))) (node (node (lf 10671579283) (lf 126453166309478) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172895966150788) (lf 954863184614424630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1103496268653133856) (lf 1876069) (lf 1876069)) (node (lf 3408225) (lf 127557845844056) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335429) (lf 105562176487464) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 119854821228568) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465227) (lf 954868682172563520) (lf 5436465227) (lf 5436465227)) (node (lf 132507192074449) (lf 6051207670890045292552) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1206973497100812292) (lf 1008906381149601846) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914795094032) (lf 1080983764853276712) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530389) (lf 1080980466855444564) (lf 119311307530389) (lf 119311307530389)) (node (lf 3211529) (lf 7969714097152671875092) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 116555346771979) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148511) (lf 1008923970718318644) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810645) (lf 1103464381473275916) (lf 1810645) (lf 1810645)) (node (lf 3522871) (lf 828759099465662500) (lf 3522871) (lf 3522871))) (node (node (lf 14832377997) (lf 7113867288) (lf 14832377997) (lf 14832377997)) (node (lf 15637995717) (lf 1035927976967716918) (lf 15637995717) (lf 15637995717)) (node (lf 9003056068993060733092) (lf 1103475378334548006) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391851))) (node (node (node (lf 4630585349) (lf 131950455947304) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 117653515960360) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1008911876761583680) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 882806691161735176) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 963872583899070522) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 954863182198259764) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 117655798104150) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326223) (lf 1044919786011836438) (lf 3326223) (lf 3326223))) (node (node (lf 47832447000599) (lf 117656804851798) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 123153356161076) (lf 5033730115) (lf 5033730115)) (node (lf 1008926177661403294) (lf 1103469879568367636) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3260743) (lf 101166210334758) (lf 3260743) (lf 3260743))) (node (node (lf 1319071) (lf 864791188308672536) (lf 1319071) (lf 1319071)) (node (lf 15638077577) (lf 8043699252721969889338) (lf 15638077577) (lf 15638077577)) (node (lf 131407143526567) (lf 134701986070576) (lf 131407143526567) (lf 131407143526567)) (lf 3391859))) (node (node (node (lf 13221798021) (lf 117653515960327) (lf 13221798021) (lf 13221798021)) (node (lf 15906201741) (lf 1026922976333217832) (lf 15906201741) (lf 15906201741)) (node (lf 14027432081) (lf 8412697194487219961932) (lf 14027432081) (lf 14027432081)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731789) (lf 963875882433953856) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1035930175722176564) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 8486529217773582450784) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277083) (lf 972878684648833046) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346069) (lf 1035951066443415563) (lf 48929945346069) (lf 48929945346069)) (node (lf 11953940565911115702338) (lf 837769593363054646) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1013430876934635680) (lf 1103489670912180246) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391829) (lf 127555698294832) (lf 3391829) (lf 3391829))) (node (node (lf 12953329809) (lf 918839882200645656) (lf 12953329809) (lf 12953329809)) (node (lf 120410416455883) (lf 8412679170193105797178) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098570) (lf 134703328297022) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060024331)))) (node (node (node (node (lf 548869) (lf 9060565016) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 1080980466318344216) (lf 55528088969251) (lf 55528088969251)) (node (lf 112713566560397) (lf 7822338327135587500096) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1103500669920936016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731907717) (lf 8053489675) (lf 9731907717) (lf 9731907717)) (node (lf 7449600047) (lf 981901273039798312) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 981901275053113428) (lf 14430134419) (lf 14430134419)) (node (lf 2015470) (lf 909828289194442764) (lf 2015470) (lf 2015470))) (node (node (lf 1204243) (lf 1035940071326973963) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 112157300195380) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569883) (lf 1103475376321282056) (lf 14698569883) (lf 14698569883)) (node (lf 3260715) (lf 1044925284241145888) (lf 3260715) (lf 3260715))) (node (node (lf 14698373275) (lf 9329115242) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 8855401025763917086774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603336999258325028) (lf 1103473179177041956) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3514795) (lf 1044949476047454278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 116557292929064) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1080987063388209176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 8486466149786613104704) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 1044917586049024008) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 13758505101) (lf 100064618692662) (lf 13758505101) (lf 13758505101)) (node (lf 16174686383) (lf 123153356161064) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406036) (lf 8855419057754612645974) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 828755799856988180) (lf 3326217) (lf 3326217))) (node (node (lf 29138736029701) (lf 116557561659476) (lf 29138736029701) (lf 29138736029701)) (node (lf 11732417495893667069982) (lf 1080981565829988404) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843419) (lf 1103475376589717516) (lf 1843419) (lf 1843419)) (node (lf 3309887) (lf 127555698196516) (lf 3309887) (lf 3309887))) (node (node (lf 120957017735308) (lf 102258474123288) (lf 120957017735308) (lf 120957017735308)) (node (lf 14027382921) (lf 1080963974181027894) (lf 14027382921) (lf 14027382921)) (node (lf 61029808365639) (lf 1103489671985922086) (lf 61029808365639) (lf 61029808365639)) (lf 3162479))) (node (node (node (lf 2483200005) (lf 100064618266676) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 126450682724392) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 8855464081656258527296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 972878683709308936) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 1008908580172857402) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 1026920777309929524) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1008926170412744794) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 828752501456273430) (lf 3277077) (lf 3277077))) (node (node (lf 84023517546408279848181766) (lf 1026940568519524363) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 13624713411) (lf 126450951569460) (lf 13624713411) (lf 13624713411)) (node (lf 193520556769312) (lf 134702523645972) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195211) (lf 936849888703545382) (lf 3195211) (lf 3195211))) (node (node (lf 1318945) (lf 100063611633688) (lf 1318945) (lf 1318945)) (node (lf 1044949476048404616) (lf 918836585679126586) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266394310) (lf 1103496269726875696) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619))) (node (node (node (lf 188423) (lf 119855827861556) (lf 188423) (lf 188423)) (node (lf 15906152589) (lf 102262634922024) (lf 15906152589) (lf 15906152589)) (node (lf 15101206673) (lf 981896877006602316) (lf 15101206673) (lf 15101206673)) (node (lf 7986667575) (lf 7305577262904345001996) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473609) (lf 1008911878707740736) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 918839882200645684) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565912) (lf 1035951067651424352) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244321) (lf 127553415659542) (lf 3244321) (lf 3244321))) (node (node (lf 18143619751945) (lf 123154362990688) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295802051) (lf 7896071254737473241142) (lf 14295802051) (lf 14295802051)) (node (lf 6778806339) (lf 1103500666028621846) (lf 6778806339) (lf 6778806339)) (node (lf 3359063) (lf 108863999754302) (lf 3359063) (lf 3359063))) (node (node (lf 1008911880453079184) (lf 1026926274868150296) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 981896882577490058) (lf 8412697184591615311930) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355938164155175485482) (lf 134704670638142) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9328459800)))) (node (node (node (node (lf 548875) (lf 131950724382744) (lf 548875) (lf 548875)) (node (lf 10773132748219717271556) (lf 1026938369496236056) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 130306155323533) (lf 918839885153534016) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 1103512765085892696) (lf 16040911023) (lf 16040911023))) (node (node (lf 221195) (lf 864791193341919286) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 116556286296104) (lf 11745452199) (lf 11745452199)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 1044943974596919308) (lf 3227907) (lf 3227907))) (node (node (lf 10134659219) (lf 1080976070084001868) (lf 10134659219) (lf 10134659219)) (node (lf 102816283967642) (lf 981901273039798324) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305051) (lf 1103489669972656136) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 828755800662294560) (lf 3211569) (lf 3211569))) (node (node (lf 8043618172539877081226) (lf 105557411561496) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14430036163) (lf 981884782378696758) (lf 14430036163) (lf 14430036163)) (node (lf 130307497681061) (lf 134701180764196) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457381) (lf 1044953874362466378) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 119852807553035) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 126451891093528) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712335) (lf 8265123235300205346880) (lf 1712335) (lf 1712335)) (node (lf 1085498367919390896) (lf 828752500516749320) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13758472325) (lf 100064618807350) (lf 13758472325) (lf 13758472325)) (node (lf 16174686353) (lf 126450951569448) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 1008923971389489238) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 909828289731313684) (lf 3260685) (lf 3260685))) (node (node (lf 10182981044251920580612) (lf 1008923973604081750) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288670369) (lf 1035947767908483124) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843359) (lf 1103489670241091596) (lf 1843359) (lf 1843359)) (node (lf 3195205) (lf 1044946175230820388) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 117653515960344) (lf 2214846491) (lf 2214846491)) (node (lf 14564335813) (lf 8043645209526441345082) (lf 14564335813) (lf 14564335813)) (node (lf 128108608643271) (lf 1103500667102363686) (lf 128108608643271) (lf 128108608643271)) (lf 3342703))) (node (node (node (lf 10000343173) (lf 105562176487476) (lf 10000343173) (lf 10000343173)) (node (lf 12550791339) (lf 864791188308672552) (lf 12550791339) (lf 12550791339)) (node (lf 14027448525) (lf 105561170198592) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 1044953869933281288) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1035930175722176523) (lf 1433735) (lf 1433735)) (node (lf 3557187605) (lf 100063611633716) (lf 3557187605) (lf 3557187605)) (node (lf 9076770979996205891734) (lf 1026940568922259546) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 7305658333195195957270) (lf 3277079) (lf 3277079))) (node (node (lf 118209782210711) (lf 1080983766665396314) (lf 118209782210711) (lf 118209782210711)) (node (lf 14161600707) (lf 131949449314356) (lf 14161600707) (lf 14161600707)) (node (lf 15101305041) (lf 1103496267847827476) (lf 15101305041) (lf 15101305041)) (node (lf 3391821) (lf 1044953871946547238) (lf 3391821) (lf 3391821))) (node (node (lf 10625612834976808763408) (lf 963872580610506776) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 16443179070) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3449251))) (node (node (node (lf 1237127) (lf 123151745187851) (lf 1237127) (lf 1237127)) (node (lf 129753781928076) (lf 981890277923356712) (lf 129753781928076) (lf 129753781928076)) (node (lf 5839167571) (lf 1026932873280389196) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 1044916486805815308) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 1035933476472012864) (lf 5436219409) (lf 5436219409)) (node (lf 1107986675685277862) (lf 1008911876090232884) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272279) (lf 125352379498596) (lf 15101272279) (lf 15101272279)) (node (lf 3309861) (lf 1044946174291296278) (lf 3309861) (lf 3309861))) (node (node (lf 10330573015638421454868) (lf 125351439925259) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 15369609413) (lf 864791191127326774) (lf 15369609413) (lf 15369609413)) (node (lf 6913024035) (lf 1103472079396962336) (lf 6913024035) (lf 6913024035)) (node (lf 3342681) (lf 936856486981271620) (lf 3342681) (lf 3342681))) (node (node (lf 2886000675) (lf 105561169854488) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 8412724206189379584058) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906676941) (lf 1103496271069052996) (lf 15906676941) (lf 15906676941)) (lf 102263641554968)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060122664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 117655797940248) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 8412670166292385923136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 202317723713616) (lf 7674476113383164837896) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1269899) (lf 954863185889493046) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 1080981565829988392) (lf 1450033) (lf 1450033)) (node (lf 1531272257522516036) (lf 1035944469642133588) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 828744804740546580) (lf 3482023) (lf 3482023))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 10403111059) (lf 10403111059)) (node (lf 532533) (lf 116555346772020) (lf 532533) (lf 532533)) (node (lf 15101305045) (lf 1103500665089097736) (lf 15101305045) (lf 15101305045)) (node (lf 3473717) (lf 1044943975939096608) (lf 3473717) (lf 3473717))) (node (node (lf 10403094669) (lf 119852807553048) (lf 10403094669) (lf 10403094669)) (node (lf 15503909063) (lf 1008906380142968886) (lf 15503909063) (lf 15503909063)) (node (lf 128108474179749) (lf 1103496268921569316) (lf 128108474179749) (lf 128108474179749)) (lf 3408231))) (node (node (node (lf 1089541) (lf 126452897726504) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 102258474123304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 8855419045659984740416) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 1044926382142177288) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 918836587893719098) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 131949449314344) (lf 3691421747) (lf 3691421747)) (node (lf 14564384979) (lf 1026938370838528086) (lf 14564384979) (lf 14564384979)) (node (lf 3211535) (lf 1044943975133790228) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 117654858416139) (lf 1237015) (lf 1237015)) (node (lf 12953452704) (lf 1026943867054456884) (lf 12953452704) (lf 12953452704)) (node (lf 1794255) (lf 1103500665357533196) (lf 1794255) (lf 1794255)) (node (lf 3342661) (lf 1071984265669754916) (lf 3342661) (lf 3342661))) (node (node (lf 4228112411) (lf 126450682724376) (lf 4228112411) (lf 4228112411)) (node (lf 14564237449) (lf 864793390150582330) (lf 14564237449) (lf 14564237449)) (node (lf 131407277777063) (lf 134702523826218) (lf 131407277777063) (lf 131407277777063)) (lf 3457393))) (node (node (node (lf 11074117765) (lf 112155286732811) (lf 11074117765) (lf 11074117765)) (node (lf 11879669901) (lf 954865381221548072) (lf 11879669901) (lf 11879669901)) (node (lf 16174948559) (lf 8043744298613848326220) (lf 16174948559) (lf 16174948559)) (node (lf 2007269) (lf 5903624713299868942348) (lf 2007269) (lf 2007269))) (node (node (lf 1695919) (lf 102262634921995) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 963872580610506804) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 1035947769116541018) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490073) (lf 882806692101259286) (lf 3490073) (lf 3490073))) (node (node (lf 963870386419851398) (lf 1026943869403299936) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8338874188302428700867) (lf 8043618185729653817398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101206689) (lf 1103472078725873686) (lf 15101206689) (lf 15101206689)) (node (lf 3211601) (lf 1044943976610185258) (lf 3211601) (lf 3211601))) (node (node (lf 10625756967207516176400) (lf 1035930175722176536) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 99739700883462732043010058) (lf 8855392020763685584954) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145191) (lf 134704134553680) (lf 16175145191) (lf 16175145191)) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 126452897726516) (lf 22541129293829) (lf 22541129293829)) (node (lf 3288719399) (lf 1080969471201902632) (lf 3288719399) (lf 3288719399)) (node (lf 5839151171) (lf 8265105231896812109908) (lf 5839151171) (lf 5839151171)) (node (lf 25233924214) (lf 7231844329804901122060) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 1080969471201902603) (lf 14026940557) (lf 14026940557)) (node (lf 1107986125593821334) (lf 1080969471201902644) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 190221619183690) (lf 131949449314410) (lf 190221619183690) (lf 190221619183690)) (node (lf 3260711) (lf 828753601236353050) (lf 3260711) (lf 3260711))) (node (node (lf 10404224882845061103626) (lf 126453166194790) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15369543813) (lf 918834386655871030) (lf 15369543813) (lf 15369543813)) (node (lf 15369789603) (lf 134702523744288) (lf 15369789603) (lf 15369789603)) (node (lf 3473755) (lf 972888582535184458) (lf 3473755) (lf 3473755))) (node (node (lf 15235063971) (lf 1035940071326973976) (lf 15235063971) (lf 15235063971)) (node (lf 1495239061920104460) (lf 1008908579166224442) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129856929895) (lf 1103496271203270726) (lf 62129856929895) (lf 62129856929895)) (lf 105557411430411))))) (node (node (node (node (node (lf 90117) (lf 123154631229464) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 1026937269984591896) (lf 15235113123) (lf 15235113123)) (node (lf 130306155323595) (lf 1035930176930496570) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143398363182) (lf 1103500669518282826) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 9740061023700435124228) (lf 131950455947316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449468971) (lf 1080976068271767592) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 963886876543598676) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 828755799320117260) (lf 1941725) (lf 1941725))) (node (node (lf 14027071633) (lf 981896878281670732) (lf 14027071633) (lf 14027071633)) (node (lf 1573049) (lf 1008918473160097844) (lf 1573049) (lf 1573049)) (node (lf 14832853195) (lf 1103469878763061256) (lf 14832853195) (lf 14832853195)) (node (lf 3522857) (lf 127555698114586) (lf 3522857) (lf 3522857))) (node (node (lf 12550660251) (lf 131948912394251) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 8265105215404137693238) (lf 1630279) (lf 1630279)) (node (lf 195719848542276) (lf 1103500666699710496) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440993) (lf 130857454469230) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597573) (lf 105557411561483) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1026943867054456856) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465223) (lf 8043744292016778559552) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074417) (lf 828744803935240200) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887797105876965343236) (lf 1026920779659116598) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11216124835161333678096) (lf 119854821228584) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 8265123247394833252438) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 1044923084412551188) (lf 3227913) (lf 3227913))) (node (node (lf 7748434236364146507923) (lf 1080980466318344203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96111964126363120197550110) (lf 1026938369496236084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1810637) (lf 1103469879031496716) (lf 1810637) (lf 1810637)) (node (lf 3162431) (lf 1044931881579446308) (lf 3162431) (lf 3162431))) (node (node (lf 14832279693) (lf 131948911853592) (lf 14832279693) (lf 14832279693)) (node (lf 13356277897) (lf 1035927977907241014) (lf 13356277897) (lf 13356277897)) (node (lf 9003074083391570215076) (lf 1103478676869480486) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441003))) (node (node (node (lf 1409392645) (lf 131950724382760) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 119852807651368) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434573) (lf 1008911877701107776) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023669) (lf 891813890416492552) (lf 2023669) (lf 2023669))) (node (node (lf 1302673) (lf 963872584167505978) (lf 1302673) (lf 1302673)) (node (lf 12550856883) (lf 963870381587218484) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415255) (lf 1080981566367072342) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178773) (lf 828750302432985110) (lf 3178773) (lf 3178773))) (node (node (lf 84022336846697872777953286) (lf 117657073287254) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 125351439925300) (lf 5033746499) (lf 5033746499)) (node (lf 1843297) (lf 1103472078591655956) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 882806693175001126) (lf 3293511) (lf 3293511))) (node (node (lf 10671579287) (lf 1008906378532012056) (lf 10671579287) (lf 10671579287)) (node (lf 15638143113) (lf 8265060181606887161914) (lf 15638143113) (lf 15638143113)) (node (lf 127008828350631) (lf 1103489672657010736) (lf 127008828350631) (lf 127008828350631)) (lf 3424627))) (node (node (node (lf 7231862348606289805445) (lf 117656804573236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879620749) (lf 1035930175722176552) (lf 11879620749) (lf 11879620749)) (node (lf 123709085556881) (lf 8486484170782192386124) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 828743704692031500) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 963875879145439243) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 102261695397940) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287332377) (lf 1026943867457142880) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293467) (lf 127555698081814) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768329) (lf 123154362876000) (lf 18143619768329) (lf 18143619768329)) (node (lf 11953868503918561476612) (lf 8855274924974350483510) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859683) (lf 1103490770423824406) (lf 1859683) (lf 1859683)) (node (lf 3424597) (lf 1044943977012838448) (lf 3424597) (lf 3424597))) (node (node (lf 15100813457) (lf 954868679756480536) (lf 15100813457) (lf 15100813457)) (node (lf 8043708269824413548682) (lf 963872581952913466) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1630363545429098538) (lf 134703462531134) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 116557292929035)))) (node (node (node (node (lf 155655) (lf 7113736203) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 116556286296088) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849485) (lf 8043699256020504772672) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194319) (lf 134705745363024) (lf 16175194319) (lf 16175194319))) (node (node (lf 79174032212100) (lf 9329115188) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 1008922871206674472) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 8412724220483030745172) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 936849886958714892) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 1035940073810214988) (lf 1543675923) (lf 1543675923)) (node (lf 12550815914) (lf 1080976068271767604) (lf 12550815914) (lf 12550815914)) (node (lf 14698504347) (lf 1103478674856214536) (lf 14698504347) (lf 14698504347)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867))) (node (node (lf 102815008776339) (lf 131949449314315) (lf 102815008776339) (lf 102815008776339)) (node (lf 12027736550504384708614) (lf 963870383869182006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 195719848296484) (lf 1103475378200330276) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375461) (lf 1044953874094030918) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 116553870016523) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 123153356161048) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 963875880487796800) (lf 7449731143) (lf 7449731143)) (node (lf 132506789224625) (lf 828750301493461000) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13758505101) (lf 100062672109579) (lf 13758505101) (lf 13758505101)) (node (lf 132504104607919) (lf 125351439925288) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002017000365523092) (lf 981902374564741206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 46732801155093) (lf 981902375571374166) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581121) (lf 117655797940276) (lf 1581121) (lf 1581121)) (node (lf 15101288607) (lf 1103478675124649996) (lf 15101288607) (lf 15101288607)) (node (lf 3350935) (lf 1071957877390688292) (lf 3350935) (lf 3350935))) (node (node (lf 120956615032972) (lf 105557411659800) (lf 120956615032972) (lf 120956615032972)) (node (lf 15638143175) (lf 7527136375461634375738) (lf 15638143175) (lf 15638143175)) (node (lf 61029808136231) (lf 1103490771497566246) (lf 61029808136231) (lf 61029808136231)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 100059182432267) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 7113965608) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12396716465226540220432) (lf 1026926276210622528) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 127555697967112) (lf 2023651) (lf 2023651))) (node (node (lf 1433739) (lf 1008908580441292858) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 1035927976698888244) (lf 12550824083) (lf 12550824083)) (node (lf 16577650887) (lf 8855446081551400173658) (lf 16577650887) (lf 16577650887)) (node (lf 3162391) (lf 7969732112650693017622) (lf 3162391) (lf 3162391))) (node (node (lf 84023517546408279781031942) (lf 1035947767908483083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 14161584323) (lf 126451891093556) (lf 14161584323) (lf 14161584323)) (node (lf 193520556703776) (lf 134700107022356) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293515) (lf 972878685722574886) (lf 3293515) (lf 3293515))) (node (node (lf 53328528793625) (lf 864793387331960856) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044953874094915720) (lf 8855355991966666555450) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9076870068535266394278) (lf 1103500667773452336) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375481))) (node (node (node (lf 319495) (lf 119852807651339) (lf 319495) (lf 319495)) (node (lf 96768433094796) (lf 918839882200645672) (lf 96768433094796) (lf 96768433094796)) (node (lf 16174948497) (lf 8412724216084984234060) (lf 16174948497) (lf 16174948497)) (node (lf 2023655) (lf 7453151215494289850380) (lf 2023655) (lf 2023655))) (node (node (lf 5435957257) (lf 1008911876090232843) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 954868679756480564) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900403601495457816) (lf 123153356243040) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3277089) (lf 1044943975268007958) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233365) (lf 123153356161035) (lf 48930482233365) (lf 48930482233365)) (node (lf 15369543875) (lf 8265006136212335362102) (lf 15369543875) (lf 15369543875)) (node (lf 6778806307) (lf 134705744887830) (lf 6778806307) (lf 6778806307)) (node (lf 3424599) (lf 118759604551742) (lf 3424599) (lf 3424599))) (node (node (lf 1335331) (lf 1035933474257109016) (lf 1335331) (lf 1335331)) (node (lf 981897982089117834) (lf 981886980462428218) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175177957) (lf 16443572286) (lf 16175177957) (lf 16175177957)) (lf 9060122648)))) (node (node (node (node (lf 286739) (lf 9060679704) (lf 286739) (lf 286739)) (node (lf 10773348921001831055364) (lf 1035945568885194776) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854109071898132676) (lf 7896161332227578953792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317645164718) (lf 134706148212846) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 352267) (lf 918834388602028086) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 981902372551442472) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 1008922872817385556) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260675) (lf 7969903243938975268876) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 112159246712908) (lf 10403094675) (lf 10403094675)) (node (lf 102816283967642) (lf 1008922871206674484) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853205) (lf 1103490769484300296) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 882806692772347936) (lf 3244337) (lf 3244337))) (node (node (lf 10805797013) (lf 112155286634520) (lf 10805797013) (lf 10805797013)) (node (lf 15503777987) (lf 8412724203990356328502) (lf 15503777987) (lf 15503777987)) (node (lf 125909316706469) (lf 1103489671851704356) (lf 125909316706469) (lf 125909316706469)) (node (lf 3506533) (lf 1044953874765119568) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 123154362794024) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 8053932056) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 8412697187890150195264) (lf 16040730831) (lf 16040730831)) (node (lf 1085497268139327664) (lf 7969732104954111623176) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1679501) (lf 864793392096739386) (lf 1679501) (lf 1679501)) (node (lf 132504104607889) (lf 1080990361923141672) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 1008923972329013334) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 936849887495585812) (lf 3293453) (lf 3293453))) (node (node (lf 14295408787) (lf 1026938371845161046) (lf 14295408787) (lf 14295408787)) (node (lf 106115221553312) (lf 119853881704500) (lf 106115221553312) (lf 106115221553312)) (node (lf 14698602703) (lf 1103490769752735756) (lf 14698602703) (lf 14698602703)) (node (lf 3227973) (lf 7969930278730879074340) (lf 3227973) (lf 3227973))) (node (node (lf 2214846487) (lf 119852807651352) (lf 2214846487) (lf 2214846487)) (node (lf 15638077637) (lf 8265006138411358617658) (lf 15638077637) (lf 15638077637)) (node (lf 128108608643239) (lf 134705745018918) (lf 128108608643239) (lf 128108608643239)) (lf 3375473))) (node (node (node (lf 11074084997) (lf 105557411659787) (lf 11074084997) (lf 11074084997)) (node (lf 12550758563) (lf 1080963973643681832) (lf 12550758563) (lf 12550758563)) (node (lf 123709085573325) (lf 1080969471739166784) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 1071984263790706696) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 102261695397899) (lf 1695879) (lf 1695879)) (node (lf 29140480991253) (lf 864793387331960884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 8855464095949909688410) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 1044928582104989718) (lf 3293463) (lf 3293463))) (node (node (lf 819742003734659206) (lf 119855828107354) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235342531) (lf 7527109351664846848054) (lf 15235342531) (lf 15235342531)) (node (lf 15101304993) (lf 1103500665894404116) (lf 15101304993) (lf 15101304993)) (node (lf 3457357) (lf 1071984265803972646) (lf 3457357) (lf 3457357))) (node (node (lf 10625756950164884619280) (lf 981886979388424216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 50033081294923) (lf 8265096210403906191418) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870067985174806694) (lf 134703329247300) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473785))) (node (node (node (lf 1368199) (lf 123154631229492) (lf 1368199) (lf 1368199)) (node (lf 129754184581260) (lf 1008911876090232872) (lf 129754184581260) (lf 129754184581260)) (node (lf 6107603027) (lf 1035940072535146572) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 8781316788803793485836) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 105562176831552) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277846) (lf 1026926274868150324) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15101272277) (lf 1080989262948466788) (lf 15101272277) (lf 15101272277)) (node (lf 3162407) (lf 7969930271034297679894) (lf 3162407) (lf 3162407))) (node (node (lf 10330573011789929414664) (lf 1080989262411497483) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13758931077) (lf 8855301946572114755638) (lf 13758931077) (lf 13758931077)) (node (lf 7181459523) (lf 1103473178908606496) (lf 7181459523) (lf 7181459523)) (node (lf 3359067) (lf 127556503666756) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 963882476215304216) (lf 11208532131) (lf 11208532131)) (node (lf 42336231399437) (lf 8486511182484352008250) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941733) (lf 1103500669115629636) (lf 1941733) (lf 1941733)) (lf 102263909990424)))) (node (node (node (node (lf 1106053) (lf 100064618266664) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1008926169741606936) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 8486457142587358347328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 202317723713584) (lf 828743704423596040) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1400971) (lf 963870381587218443) (lf 1400971) (lf 1400971)) (node (lf 62125695688745) (lf 117655797940264) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531272257522515988) (lf 1035944470581657684) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 7969669061156398088212) (lf 3514795) (lf 3514795))) (node (node (lf 12013723795) (lf 1008922874092453972) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 1080980466318344244) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305037) (lf 134705744773128) (lf 15101305037) (lf 15101305037)) (node (lf 3506485) (lf 1044953871543894048) (lf 3506485) (lf 3506485))) (node (node (lf 14832328853) (lf 123151745089560) (lf 14832328853) (lf 14832328853)) (node (lf 8486466157489704943750) (lf 1026920777712959542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 1103500666968145956) (lf 130307497435301) (lf 130307497435301)) (lf 3424615))) (node (node (node (lf 872488965) (lf 126453166161960) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 105557411659816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695943) (lf 981890279936835648) (lf 1695943) (lf 1695943)) (node (lf 811091) (lf 828755799051681800) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 954865384644313146) (lf 647215) (lf 647215)) (node (lf 3557187619) (lf 837769590141796404) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748119) (lf 8855473100950141190230) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 7674755343157132083220) (lf 3244303) (lf 3244303))) (node (node (lf 30238247673875) (lf 1080981567373705302) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115221553312) (lf 1035951066443415604) (lf 106115221553312) (lf 106115221553312)) (node (lf 1794207) (lf 134705744805900) (lf 1794207) (lf 1794207)) (node (lf 3162439) (lf 828755801064947750) (lf 3162439) (lf 3162439))) (node (node (lf 4228112407) (lf 7113965592) (lf 4228112407) (lf 4228112407)) (node (lf 15637979273) (lf 8855301948771138011194) (lf 15637979273) (lf 15637979273)) (node (lf 135805324288199) (lf 1103490771766001706) (lf 135805324288199) (lf 135805324288199)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 112159514787892) (lf 13221601413) (lf 13221601413)) (node (lf 15906250923) (lf 963872580610506792) (lf 15906250923) (lf 15906250923)) (node (lf 132506252353743) (lf 8412679180088710447180) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007253) (lf 6051198665889813790732) (lf 2007253) (lf 2007253))) (node (node (lf 7600842271574581133446) (lf 102263910498362) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 981886979388424244) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769431) (lf 1080983764853407834) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162395) (lf 891813891356016662) (lf 3162395) (lf 3162395))) (node (node (lf 7896026205551422750854) (lf 1026943867054456843) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 1103473178237517846) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244369) (lf 1044949474168406058) (lf 3244369) (lf 3244369))) (node (node (lf 12953329823) (lf 102261695397912) (lf 12953329823) (lf 12953329823)) (node (lf 99740291179273090748661770) (lf 954865383637680186) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145189) (lf 134704671424600) (lf 16175145189) (lf 16175145189)) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 126450682724363) (lf 22541666164741) (lf 22541666164741)) (node (lf 4228259887) (lf 105561169854504) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 8412679184486756958292) (lf 5839151123) (lf 5839151123)) (node (lf 206716307161176) (lf 7231862344203410636812) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805715081) (lf 105562176946240) (lf 10805715081) (lf 10805715081)) (node (lf 12886417590) (lf 105561169854516) (lf 12886417590) (lf 12886417590)) (node (lf 190221619183642) (lf 1103458883646619656) (lf 190221619183642) (lf 190221619183642)) (node (lf 3309863) (lf 828755800259641370) (lf 3309863) (lf 3309863))) (node (node (lf 10404368998033136959498) (lf 1080990361923141643) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377247941) (lf 918834387595395126) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 1103489671583268896) (lf 15504007363) (lf 15504007363)) (node (lf 3490139) (lf 127556906319946) (lf 3490139) (lf 3490139))) (node (node (lf 11476983971) (lf 112157300195352) (lf 11476983971) (lf 11476983971)) (node (lf 1495237412451287052) (lf 1026922976736215098) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856929871) (lf 1103500669249847366) (lf 62129856929871) (lf 62129856929871)) (lf 112159246352408))))) (node (node (node (node (node (lf 155653) (lf 125351036649483) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 1035944469373550616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 102262635315258) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503516619794991923246) (lf 134705745313866) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9740061028098481635332) (lf 131948911951883) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4228243495) (lf 112158239719464) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 8412697198885266473044) (lf 14698602707) (lf 14698602707)) (node (lf 16376496348) (lf 7674638245168773726220) (lf 16376496348) (lf 16376496348))) (node (node (lf 14027202705) (lf 1008918475777507404) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1026932871938015284) (lf 1531963) (lf 1531963)) (node (lf 14832853147) (lf 1103472077786349576) (lf 14832853147) (lf 14832853147)) (node (lf 3162411) (lf 1044953871141240858) (lf 3162411) (lf 3162411))) (node (node (lf 12550627475) (lf 131950724382826) (lf 12550627475) (lf 12550627475)) (node (lf 56630687883331) (lf 8486466144289054965814) (lf 56630687883331) (lf 56630687883331)) (node (lf 195719848542244) (lf 134705744969760) (lf 195719848542244) (lf 195719848542244)) (node (lf 3473761) (lf 127556636950590) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1204359) (lf 112159246352424) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1035951066443415576) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 8265105220901695832128) (lf 7449747535) (lf 7449747535)) (node (lf 132507191877809) (lf 675614715057192968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887797105876965343236) (lf 1026920779927552054) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91882494649641645491159056) (lf 123152416636968) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 8412697199984778100822) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 1044925283435839508) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 116557293224020) (lf 1220629) (lf 1220629)) (node (lf 11732417495893935570990) (lf 1035945568885194804) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15101288663) (lf 1103472078054785036) (lf 15101288663) (lf 15101288663)) (node (lf 3244351) (lf 891813892295540772) (lf 3244351) (lf 3244351))) (node (node (lf 87971266199692) (lf 8053391384) (lf 87971266199692) (lf 87971266199692)) (node (lf 14564335815) (lf 1080963973644107830) (lf 14564335815) (lf 14564335815)) (node (lf 9003074085041038983332) (lf 134702523793446) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457387))) (node (node (node (lf 2483134469) (lf 9060679720) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 123151745187880) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 8486529200181396406336) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007267) (lf 909828288926007304) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 981886982408585274) (lf 1433745) (lf 1433745)) (node (lf 12282388643) (lf 981884780365135924) (lf 12282388643) (lf 12282388643)) (node (lf 14430134471) (lf 8412724223781565628506) (lf 14430134471) (lf 14430134471)) (node (lf 3195157) (lf 7969714098252183502870) (lf 3195157) (lf 3195157))) (node (node (lf 84023517438318590189256710) (lf 1008926172358901850) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6644359235) (lf 1080989262411497524) (lf 6644359235) (lf 6644359235)) (node (lf 53332287299617) (lf 1103473178103300116) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 891813892429758502) (lf 3342663) (lf 3342663))) (node (node (lf 1302683) (lf 100062672109592) (lf 1302683) (lf 1302683)) (node (lf 1044953874766020804) (lf 8412634134196832010298) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 135805726941351) (lf 1103490772168654896) (lf 135805726941351) (lf 135805726941351)) (lf 3473779))) (node (node (node (lf 1105927) (lf 117653515960331) (lf 1105927) (lf 1105927)) (node (lf 15906250917) (lf 102261695397928) (lf 15906250917) (lf 15906250917)) (node (lf 132505178579089) (lf 981896876067078220) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986798679) (lf 666609714825691148) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 981890277923356683) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 1080966172666970164) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426865689) (lf 8855464099248444571744) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178785) (lf 1071957876451164182) (lf 3178785) (lf 3178785))) (node (node (lf 48930482233367) (lf 123152416636939) (lf 48930482233367) (lf 48930482233367)) (node (lf 11953940561512599404548) (lf 837769594302578742) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6913040483) (lf 1103492969447112726) (lf 6913040483) (lf 6913040483)) (node (lf 3473749) (lf 1044949474571059248) (lf 3473749) (lf 3473749))) (node (node (lf 15101075617) (lf 963875879145439256) (lf 15101075617) (lf 15101075617)) (node (lf 927853687049044106) (lf 8855401027962940342330) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630363545428901930) (lf 134703730999358) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 119855827861515)))) (node (node (node (node (lf 155659) (lf 131950455947288) (lf 155659) (lf 155659)) (node (lf 55528894308389) (lf 981902372551442456) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323589) (lf 8412634137495366893632) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 1103512764549021776) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 837769595309211702) (lf 1138699) (lf 1138699)) (node (lf 11879702695) (lf 116555346772008) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8486511196778003169364) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 127555697999884) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 112157300195339) (lf 1812111379) (lf 1812111379)) (node (lf 12550815898) (lf 112158239719476) (lf 12550815898) (lf 12550815898)) (node (lf 120410684874907) (lf 134702523547656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326251) (lf 7674593220167616217120) (lf 3326251) (lf 3326251))) (node (node (lf 120409073901723) (lf 3489988632) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027736550504854511622) (lf 981884781439172662) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 128108474425541) (lf 1103478676735262756) (lf 128108474425541) (lf 128108474425541)) (node (lf 3391845) (lf 1071984267951456326) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 117656804573224) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1080989262411497496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 8855401031261475225664) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587536) (lf 7969714090555602108424) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1155205) (lf 100064887128118) (lf 1155205) (lf 1155205)) (node (lf 12953460881) (lf 1080989262411497512) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834291348) (lf 8412724221582542372950) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 882806691967041556) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122309) (lf 981902375839809622) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356162593) (lf 1008926169741606964) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843415) (lf 134702523580428) (lf 1843415) (lf 1843415)) (node (lf 3547567) (lf 127554355183652) (lf 3547567) (lf 3547567))) (node (node (lf 120957017686156) (lf 112155286732824) (lf 120957017686156) (lf 120957017686156)) (node (lf 14564253833) (lf 7822284280641524072506) (lf 14564253833) (lf 14564253833)) (node (lf 13208400242012121219110) (lf 1103492970520854566) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 102263641554996) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 131948911951912) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078771728) (lf 1035933474525855808) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023635) (lf 1044943974328483848) (lf 2023635) (lf 2023635))) (node (node (lf 1695883) (lf 1026922978682372154) (lf 1695883) (lf 1695883)) (node (lf 837769598262853778) (lf 100062672109620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14430036119) (lf 1008926171352268890) (lf 14430036119) (lf 14430036119)) (node (lf 3211543) (lf 1044925283570057238) (lf 3211543) (lf 3211543))) (node (node (lf 100615985488019) (lf 119853881704459) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235326147) (lf 131948912394292) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401054597152) (lf 1103489670777962516) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342667) (lf 127555698212902) (lf 3342667) (lf 3342667))) (node (node (lf 53328528744465) (lf 918836583665713176) (lf 53328528744465) (lf 53328528744465)) (node (lf 1044953874766020744) (lf 918836586618650682) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 8781695141208057757862) (lf 134705745100848) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408249))) (node (node (node (lf 581639) (lf 119856096297012) (lf 581639) (lf 581639)) (node (lf 129754184630436) (lf 954868679756480552) (lf 129754184630436) (lf 129754184630436)) (node (lf 8855446076609906966672) (lf 1008918474770874444) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023639) (lf 7674512144379207122956) (lf 2023639) (lf 2023639))) (node (node (lf 3288604689) (lf 1026926277217255488) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 963875879145439284) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509781) (lf 1035953266674679908) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326241) (lf 7674755344256643710998) (lf 3326241) (lf 3326241))) (node (node (lf 48929945329673) (lf 123154631426144) (lf 48929945329673) (lf 48929945329673)) (node (lf 125908377182403) (lf 8412580088802280210486) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 134702523695130) (lf 7181492323) (lf 7181492323)) (node (lf 3227993) (lf 15570763838) (lf 3227993) (lf 3227993))) (node (node (lf 2617548835) (lf 105560230330392) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 8855419042361449857082) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 1103490773510832196) (lf 16175177933) (lf 16175177933)) (lf 9328558104)))) (node (node (node (node (lf 548883) (lf 8053260299) (lf 548883) (lf 548883)) (node (lf 15369281699) (lf 117654858416152) (lf 15369281699) (lf 15369281699)) (node (lf 8117504253868195217548) (lf 8043735284817523802176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 5460866824533992112136) (lf 1974385) (lf 1974385))) (node (node (lf 614411) (lf 918834388870463542) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1008923970718318632) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 8855464092651374805076) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 1044949472155140108) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 963886877550231636) (lf 12013707411) (lf 12013707411)) (node (lf 532539) (lf 1026937269984591924) (lf 532539) (lf 532539)) (node (lf 14832853197) (lf 1103492968507588616) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 891813892027105312) (lf 3309873) (lf 3309873))) (node (node (lf 10805797005) (lf 116553870016536) (lf 10805797005) (lf 10805797005)) (node (lf 14430101703) (lf 8486511180285328752694) (lf 14430101703) (lf 14430101703)) (node (lf 130307766132933) (lf 1103490771363348516) (lf 130307766132933) (lf 130307766132933)) (node (lf 3539301) (lf 1071984268622544976) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 123151745089547) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 131949449314328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198023) (lf 8486484164185122619456) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 1044925282630533128) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 864793387331960843) (lf 253969) (lf 253969)) (node (lf 1080969475564880016) (lf 131948912394280) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12618104419557713788998) (lf 8486529212276024311894) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3326221) (lf 972878684514615316) (lf 3326221) (lf 3326221))) (node (node (lf 14295408773) (lf 1035945571099918422) (lf 14295408773) (lf 14295408773)) (node (lf 12953518256) (lf 1080983764853276724) (lf 12953518256) (lf 12953518256)) (node (lf 1794263) (lf 1103492968776024076) (lf 1794263) (lf 1794263)) (node (lf 3260741) (lf 1044949473765752868) (lf 3260741) (lf 3260741))) (node (node (lf 4228128799) (lf 123151745187864) (lf 4228128799) (lf 4228128799)) (node (lf 14027366537) (lf 8412580091001303466042) (lf 14027366537) (lf 14027366537)) (node (lf 135805726957799) (lf 1103512761730449446) (lf 135805726957799) (lf 135805726957799)) (lf 3408241))) (node (node (node (lf 13221568645) (lf 105562444922932) (lf 13221568645) (lf 13221568645)) (node (lf 837765199679471754) (lf 864793387331960872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178595533) (lf 8412670172889455689804) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 102263910383674) (lf 1433759) (lf 1433759)) (node (lf 3557072917) (lf 918836583665713204) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348821) (lf 1026940569861783642) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 1044931880639922198) (lf 3326231) (lf 3326231))) (node (node (lf 963857191810515078) (lf 119854821228555) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161633475) (lf 7822257256844736544822) (lf 14161633475) (lf 14161633475)) (node (lf 15101272273) (lf 134705744871444) (lf 15101272273) (lf 15101272273)) (node (lf 3490125) (lf 972878685991010346) (lf 3490125) (lf 3490125))) (node (node (lf 10625756967207516225552) (lf 1008908577555300376) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 50032947060803) (lf 8486457139288823463994) (lf 50032947060803) (lf 50032947060803)) (node (lf 132506789404901) (lf 134703463465030) (lf 132506789404901) (lf 132506789404901)) (lf 3506553))) (node (node (node (lf 1630343) (lf 125353386082356) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 1026926274868150312) (lf 1433647) (lf 1433647)) (node (lf 5704933443) (lf 112158239965260) (lf 5704933443) (lf 5704933443)) (node (lf 16577650871) (lf 7969669056758351577100) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715085) (lf 105560230330379) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 1035933474257109044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687700) (lf 126451891126374) (lf 123159866687700) (lf 123159866687700)) (node (lf 3211559) (lf 1044949472826228758) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 125353654681700) (lf 1269787) (lf 1269787)) (node (lf 15369674949) (lf 864791192066850870) (lf 15369674949) (lf 15369674949)) (node (lf 15504023779) (lf 1103475377931894816) (lf 15504023779) (lf 15504023779)) (node (lf 3391835) (lf 127556637884486) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 1008918473160097816) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 1008908578226700346) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 134705745264708) (lf 1941709) (lf 1941709)) (lf 105557411430407)))) (node (node (node (node (lf 1138821) (lf 100059182333963) (lf 1138821) (lf 1138821)) (node (lf 30239321546787) (lf 1026940568519524376) (lf 30239321546787) (lf 30239321546787)) (node (lf 8707854109071898083468) (lf 954868681233039424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792661942320) (lf 7969660047360073564168) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1663115) (lf 981884780365135883) (lf 1663115) (lf 1663115)) (node (lf 62126769446953) (lf 1008926169741606952) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 1080980466318524500) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3547567) (lf 1044917586854330388) (lf 3547567) (lf 3547567))) (node (node (lf 14161207443) (lf 1026937269984591883) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244511) (lf 116556286296116) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843421) (lf 1103512759717183496) (lf 1843421) (lf 1843421)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 10805747853) (lf 125351036780568) (lf 10805747853) (lf 10805747853)) (node (lf 14027382981) (lf 8855464076158700388406) (lf 14027382981) (lf 14027382981)) (node (lf 9003074085041039229124) (lf 134705745002532) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 9060565032) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 112155286732840) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8412724209487914467392) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 828759097586614280) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 864791188308672564) (lf 3959873587) (lf 3959873587)) (node (lf 14564384967) (lf 1035945570093285462) (lf 14564384967) (lf 14564384967)) (node (lf 3260687) (lf 1044949472692011028) (lf 3260687) (lf 3260687))) (node (node (lf 30238650343447) (lf 1080981565829988363) (lf 30238650343447) (lf 30238650343447)) (node (lf 1597507) (lf 123152416636980) (lf 1597507) (lf 1597507)) (node (lf 1761487) (lf 1103512759985618956) (lf 1761487) (lf 1761487)) (node (lf 3211591) (lf 828759099599880230) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 131948911951896) (lf 10805829787) (lf 10805829787)) (node (lf 15638143185) (lf 864793391090106426) (lf 15638143185) (lf 15638143185)) (node (lf 135805324288167) (lf 134705745051690) (lf 135805324288167) (lf 135805324288167)) (lf 3506545))) (node (node (node (lf 11074183301) (lf 116557292929076) (lf 11074183301) (lf 11074183301)) (node (lf 11476967565) (lf 981886979388424232) (lf 11476967565) (lf 11476967565)) (node (lf 15101206733) (lf 8855401037858544992332) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 6124985642184786214924) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 954868679756480523) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 1008908577555300404) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348761) (lf 119854821359706) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195163) (lf 909828289865531414) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768341) (lf 1026943869671735392) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530505150531) (lf 8412553067204515938358) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890896033) (lf 1103478675795738646) (lf 123709890896033) (lf 123709890896033)) (node (lf 3342673) (lf 1044953872214982698) (lf 3342673) (lf 3342673))) (node (node (lf 15100813471) (lf 1080966172666970136) (lf 15100813471) (lf 15100813471)) (node (lf 99740291233317385788735498) (lf 8043744288718243676218) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582820) (lf 16443572408) (lf 131957033582820) (lf 131957033582820)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 9060565044) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449485359) (lf 954875276826345512) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 8486466160781729382484) (lf 14430150867) (lf 14430150867)) (node (lf 25233924184) (lf 7453223273088327909388) (lf 25233924184) (lf 25233924184))) (node (node (lf 11879456905) (lf 105561169854475) (lf 11879456905) (lf 11879456905)) (node (lf 12886417590) (lf 954875276826345524) (lf 12886417590) (lf 12886417590)) (node (lf 190221619118106) (lf 1103463281693196296) (lf 190221619118106) (lf 190221619118106)) (node (lf 3326247) (lf 7453250302382673575962) (lf 3326247) (lf 3326247))) (node (node (lf 10404369013426501148682) (lf 126452897874022) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 125907840311429) (lf 8265096208204882935862) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 1103490771094913056) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 972891881070067792) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 112158239719448) (lf 12013854883) (lf 12013854883)) (node (lf 1495239061920055308) (lf 8855464078357723643962) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 62129856929839) (lf 134705745281094) (lf 62129856929839) (lf 62129856929839)) (lf 116557292929048))))) (node (node (node (node (node (lf 286725) (lf 125353654517784) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 116555346771992) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 1080966173204283450) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 1103512764146368586) (lf 16175194343) (lf 16175194343))) (node (node (lf 9740061028098951421958) (lf 9060679732) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7449468967) (lf 963886874261880872) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 8855419056655101018196) (lf 14430134467) (lf 14430134467)) (node (lf 2023663) (lf 882806691430170636) (lf 2023663) (lf 2023663))) (node (node (lf 7674638256168252833928) (lf 1026932871938015243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840795) (lf 1035940071326974004) (lf 3959840795) (lf 3959840795)) (node (lf 14698569931) (lf 1103473177297993736) (lf 14698569931) (lf 14698569931)) (node (lf 3195179) (lf 828752502127362080) (lf 3195179) (lf 3195179))) (node (node (lf 14698111123) (lf 8053932043) (lf 14698111123) (lf 14698111123)) (node (lf 12027664488512300269574) (lf 963870382929657910) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1603336999258325028) (lf 1103512761327796256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 127557845057598) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335431) (lf 112155286634507) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 123152416636952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 8412679173491640680512) (lf 5302214727) (lf 5302214727)) (node (lf 132507057856689) (lf 7969669054559328321544) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187981) (lf 100062672109575) (lf 1187981) (lf 1187981)) (node (lf 12953460911) (lf 1080987063388209192) (lf 12953460911) (lf 12953460911)) (node (lf 9003002018649834406084) (lf 8486484176279750525014) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 828753600833699860) (lf 3293449) (lf 3293449))) (node (node (lf 29138736029715) (lf 116556286296075) (lf 29138736029715) (lf 29138736029715)) (node (lf 11732417495893935505438) (lf 117654858416180) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101288655) (lf 1103473177566429196) (lf 15101288655) (lf 15101288655)) (node (lf 3277119) (lf 972878685588357156) (lf 3277119) (lf 3277119))) (node (node (lf 120957017735316) (lf 100059182432280) (lf 120957017735316) (lf 120957017735316)) (node (lf 15638077639) (lf 100063612059702) (lf 15638077639) (lf 15638077639)) (node (lf 1892455) (lf 134701314981926) (lf 1892455) (lf 1892455)) (lf 3506539))) (node (node (node (lf 4630618117) (lf 9329115176) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508196) (lf 125351036878888) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 62127843418129) (lf 1026926275271098432) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007251) (lf 936849886690279432) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 981886979388424203) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 1008906378532012084) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 8486511200076538052698) (lf 14430134423) (lf 14430134423)) (node (lf 3227925) (lf 1044923084546768918) (lf 3227925) (lf 3227925))) (node (node (lf 84023517546404981246148614) (lf 1008926172627337306) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13356277955) (lf 125352379449396) (lf 13356277955) (lf 13356277955)) (node (lf 193520556769360) (lf 1103478675661520916) (lf 193520556769360) (lf 193520556769360)) (node (lf 3162443) (lf 909828290939273254) (lf 3162443) (lf 3162443))) (node (node (lf 1302679) (lf 1080963973643681816) (lf 1302679) (lf 1302679)) (node (lf 972891882010476680) (lf 8486421110491804434490) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143297191) (lf 1103492971191943216) (lf 131407143297191) (lf 131407143297191)) (lf 3506547))) (node (node (node (lf 73735) (lf 117657073008692) (lf 73735) (lf 73735)) (node (lf 15906250893) (lf 1080966172666970152) (lf 15906250893) (lf 15906250893)) (node (lf 16175079633) (lf 8855419052257054507084) (lf 16175079633) (lf 16175079633)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214731785) (lf 981890281211904064) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 102262634922036) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769369) (lf 1026943868396666976) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211553) (lf 891795194289569814) (lf 3211553) (lf 3211553))) (node (node (lf 48929945346057) (lf 1080987064931844192) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940565910645915652) (lf 7822284278442500816950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181475939) (lf 1103496267982045206) (lf 7181475939) (lf 7181475939)) (node (lf 3490133) (lf 1044953872617635888) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454609) (lf 1008911876090232856) (lf 123708011454609) (lf 123708011454609)) (node (lf 981897982156300426) (lf 963872582892437562) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630361895557480490) (lf 134704133701694) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060024344)))) (node (node (node (node (lf 286731) (lf 131948911722507) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 1008923970718318616) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912724033677) (lf 918839884214009920) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 134705745428568) (lf 16040911055) (lf 16040911055))) (node (node (lf 106507) (lf 864791193073483830) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1080980466318344232) (lf 16040468655) (lf 16040468655)) (node (lf 8043744303020015894674) (lf 1008922871877861460) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195139) (lf 7674737324360576057356) (lf 3195139) (lf 3195139))) (node (node (lf 1812127763) (lf 1080976068271767563) (lf 1812127763) (lf 1812127763)) (node (lf 12550750362) (lf 963886874261880884) (lf 12550750362) (lf 12550750362)) (node (lf 990912328639266970) (lf 134699301715976) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178801) (lf 1044926383752790048) (lf 3178801) (lf 3178801))) (node (node (lf 120409073868947) (lf 102258474024984) (lf 120409073868947) (lf 120409073868947)) (node (lf 13893165251) (lf 8855419040162426601526) (lf 13893165251) (lf 13893165251)) (node (lf 128108474425509) (lf 134702523777060) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424613) (lf 1044949476315889738) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 119855827861544) (lf 1597579) (lf 1597579)) (node (lf 100617059360931) (lf 125352379449368) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448519) (lf 963875881427320896) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919587504) (lf 1044923083607244808) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 13758472325) (lf 1080963975187660854) (lf 13758472325) (lf 13758472325)) (node (lf 16174817457) (lf 125352379449384) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 891813891221798932) (lf 3244301) (lf 3244301))) (node (node (lf 10182836929063844724740) (lf 1008923973335646294) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362477601) (lf 1026940568519524404) (lf 4362477601) (lf 4362477601)) (node (lf 1843407) (lf 134699570151436) (lf 1843407) (lf 1843407)) (node (lf 3178821) (lf 7969885242734605287460) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 116553870114840) (lf 1302559) (lf 1302559)) (node (lf 15637995657) (lf 7896071256936496496698) (lf 15637995657) (lf 15637995657)) (node (lf 131407277777123) (lf 1103496269055787046) (lf 131407277777123) (lf 131407277777123)) (lf 3309935))) (node (node (node (lf 9463472261) (lf 102263909990452) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 8053489704) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078755344) (lf 1035933475465379904) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023603) (lf 7674755336560062316552) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 1026922976333217803) (lf 1302663) (lf 1302663)) (node (lf 3557187621) (lf 1080963973643681844) (lf 3557187621) (lf 3557187621)) (node (lf 16577650839) (lf 8486529214475047567450) (lf 16577650839) (lf 16577650839)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 118209782145171) (lf 1080983764853276683) (lf 118209782145171) (lf 118209782145171)) (node (lf 13624729795) (lf 8053932084) (lf 13624729795) (lf 13624729795)) (node (lf 15101305049) (lf 1103490770289606676) (lf 15101305049) (lf 15101305049)) (node (lf 3375437) (lf 1071957877524906022) (lf 3375437) (lf 3375437))) (node (node (lf 53330676293657) (lf 954865381221548056) (lf 53330676293657) (lf 53330676293657)) (node (lf 1044953874766004360) (lf 7896161328929044070458) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9076843046387410583718) (lf 1103512762401538096) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424633))) (node (node (node (lf 1122439) (lf 123154362794036) (lf 1122439) (lf 1122439)) (node (lf 129754184630412) (lf 963875879145439272) (lf 129754184630412) (lf 129754184630412)) (node (lf 1728595) (lf 8855464088253328293964) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 7969660049559096819724) (lf 2023607) (lf 2023607))) (node (node (lf 5436088337) (lf 1026926274868150283) (lf 5436088337) (lf 5436088337)) (node (lf 828762948696850582) (lf 981890277923356724) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14564384981) (lf 1080989262411546724) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 7969903249436533407766) (lf 3195173) (lf 3195173))) (node (node (lf 48930482233353) (lf 1035953265466703883) (lf 48930482233353) (lf 48930482233353)) (node (lf 14295867589) (lf 8486367065097252634678) (lf 14295867589) (lf 14295867589)) (node (lf 6913024067) (lf 1103500666297057306) (lf 6913024067) (lf 6913024067)) (node (lf 3277145) (lf 909834889216999492) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 1080969471201902616) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921925) (lf 981886981401952314) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974509) (lf 1103492972534120516) (lf 1974509) (lf 1974509)) (lf 100064618266648)))) (node (node (node (node (lf 548899) (lf 9329115160) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 1080981565829988376) (lf 15369281669) (lf 15369281669)) (node (lf 8707800064226900869260) (lf 8265096213702441074752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856716849) (lf 7231754255613330292744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155211) (lf 954863185621057590) (lf 1155211) (lf 1155211)) (node (lf 1071953480082866342) (lf 117654858416168) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 48933972254741) (lf 1026937271326900308) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 1044953870201716748) (lf 3350935) (lf 3350935))) (node (node (lf 14161191059) (lf 963886877818667092) (lf 14161191059) (lf 14161191059)) (node (lf 483381) (lf 1035944469373550644) (lf 483381) (lf 483381)) (node (lf 1810651) (lf 1103496267042521096) (lf 1810651) (lf 1810651)) (node (lf 3391797) (lf 972878685319921696) (lf 3391797) (lf 3391797))) (node (node (lf 14832378011) (lf 117653515862040) (lf 14832378011) (lf 14832378011)) (node (lf 15503843527) (lf 1008906379203444790) (lf 15503843527) (lf 15503843527)) (node (lf 130307766132901) (lf 1103492970386636836) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359079) (lf 1071984269159415896) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 125353386082344) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 100059182432296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695947) (lf 981890278997311552) (lf 1695947) (lf 1695947)) (node (lf 974931) (lf 828753600028393480) (lf 974931) (lf 974931))) (node (node (lf 647185) (lf 864793392365174842) (lf 647185) (lf 647185)) (node (lf 1466419) (lf 8053932072) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 8855464093750886432854) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3162383) (lf 127555698065428) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 1035945568885194763) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953518240) (lf 119854821228596) (lf 12953518240) (lf 12953518240)) (node (lf 14698602655) (lf 1103496267310956556) (lf 14698602655) (lf 14698602655)) (node (lf 3293509) (lf 1044953871812329508) (lf 3293509) (lf 3293509))) (node (node (lf 2080595991) (lf 125351036878872) (lf 2080595991) (lf 2080595991)) (node (lf 15638143173) (lf 8486367067296275890234) (lf 15638143173) (lf 15638143173)) (node (lf 131407277777095) (lf 1103478677137915946) (lf 131407277777095) (lf 131407277777095)) (lf 3441009))) (node (node (node (lf 10000375941) (lf 112159246352436) (lf 10000375941) (lf 10000375941)) (node (lf 11879669925) (lf 918836583665713192) (lf 11879669925) (lf 11879669925)) (node (lf 15101206735) (lf 8855392030659290234956) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 5682263784414951669772) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695903) (lf 102263642062906) (lf 1695903) (lf 1695903)) (node (lf 1387137825643986964) (lf 954865381221548084) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882133) (lf 8855473103149164445786) (lf 66526426882133) (lf 66526426882133)) (node (lf 3424537) (lf 101165136592918) (lf 3424537) (lf 3424537))) (node (node (lf 963870385950048390) (lf 119856096542810) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15235375299) (lf 7896044233139708969014) (lf 15235375299) (lf 15235375299)) (node (lf 15101272225) (lf 1103512760522489876) (lf 15101272225) (lf 15101272225)) (node (lf 3178833) (lf 127555698245674) (lf 3178833) (lf 3178833))) (node (node (lf 87046201075363972919787536) (lf 1026922976333217816) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979623499) (lf 954865382698156090) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 134703731900490) (lf 15638257893) (lf 15638257893)) (lf 3539321))) (node (node (node (lf 1122313) (lf 125351036878859) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 105560230330408) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1080976068808933452) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 1044917586317459468) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 1080969472745799744) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675685179542) (lf 105560230330420) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1794139) (lf 1080990362460094566) (lf 1794139) (lf 1794139)) (node (lf 3227943) (lf 1044953870872805398) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 126450951569419) (lf 50031738740763) (lf 50031738740763)) (node (lf 14295801989) (lf 8412634131997808754742) (lf 14295801989) (lf 14295801989)) (node (lf 15369789635) (lf 1103478676466827296) (lf 15369789635) (lf 15369789635)) (node (lf 3440987) (lf 936859785516154954) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 1026932871938015256) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104516) (lf 8855446063959214129210) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1957999) (lf 1103512763743715396) (lf 1957999) (lf 1957999)) (lf 105562176487448)))) (node (node (node (node (lf 1204357) (lf 102263641554984) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 1080983764853276696) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 8855392024062220468288) (lf 1695823) (lf 1695823)) (node (lf 202317723467824) (lf 1044916486537379848) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1155085) (lf 981884783653765174) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681310224) (lf 1035947767908483112) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1531272257522401300) (lf 116556286476372) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178761) (lf 828750302298767380) (lf 3178761) (lf 3178761))) (node (node (lf 12013756563) (lf 1035944469373550603) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 981902372551442484) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 1103463281961631756) (lf 14832804045) (lf 14832804045)) (node (lf 3359031) (lf 1044926384021225508) (lf 3359031) (lf 3359031))) (node (node (lf 14832378005) (lf 126450682626072) (lf 14832378005) (lf 14832378005)) (node (lf 14564253893) (lf 1026920778652483638) (lf 14564253893) (lf 14564253893)) (node (lf 9003074085041039229092) (lf 1103512761596231716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 9329000488) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 116553870114856) (lf 26940786663461) (lf 26940786663461)) (node (lf 1958095) (lf 8486511185782886891584) (lf 1958095) (lf 1958095)) (node (lf 679987) (lf 1044931879700398088) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 954865384912748602) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 918834384642424884) (lf 3691405347) (lf 3691405347)) (node (lf 14564384919) (lf 1080981565830152278) (lf 14564384919) (lf 14564384919)) (node (lf 3293455) (lf 1044953870738587668) (lf 3293455) (lf 3293455))) (node (node (lf 47830836387863) (lf 1080981567642140758) (lf 47830836387863) (lf 47830836387863)) (node (lf 4765294659) (lf 1080987063388209204) (lf 4765294659) (lf 4765294659)) (node (lf 1761439) (lf 1103464382010146836) (lf 1761439) (lf 1761439)) (node (lf 3227975) (lf 1044931881713664038) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 8053489688) (lf 10805829783) (lf 10805829783)) (node (lf 14564335753) (lf 7822338323837052616762) (lf 14564335753) (lf 14564335753)) (node (lf 128108608413863) (lf 134702523875376) (lf 128108608413863) (lf 128108608413863)) (lf 3359091))) (node (node (node (lf 13221666949) (lf 116553870114827) (lf 13221666949) (lf 13221666949)) (node (lf 15906201765) (lf 1008908577555300392) (lf 15906201765) (lf 15906201765)) (node (lf 16174948557) (lf 963882478497087564) (lf 16174948557) (lf 16174948557)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140957193) (lf 954868683447631936) (lf 1140957193) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 1026922976333217844) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882073) (lf 1080983765390327898) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244315) (lf 936849887629803542) (lf 3244315) (lf 3244315))) (node (node (lf 13745439023113) (lf 1035951068658057312) (lf 13745439023113) (lf 13745439023113)) (node (lf 55531042086981) (lf 8486340043499488362550) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 134702523662358) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375445) (lf 909828291610361904) (lf 3375445) (lf 3375445))) (node (node (lf 123708011454623) (lf 102262634922008) (lf 123708011454623) (lf 123708011454623)) (node (lf 113813212455107) (lf 8265105217603160948794) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 134706147819630) (lf 61030076604459) (lf 61030076604459)) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 7113965579) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468903) (lf 1035940071326973992) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 963886875604074580) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 1044925282898968588) (lf 2007277) (lf 2007277))) (node (node (lf 14026940553) (lf 954875276826345479) (lf 14026940553) (lf 14026940553)) (node (lf 1515702) (lf 963882476215304244) (lf 1515702) (lf 1515702)) (node (lf 1558295504352788506) (lf 1103464381204840456) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408169) (lf 7674611231267590848538) (lf 3408169) (lf 3408169))) (node (node (lf 85232590957989897410068490) (lf 126451891093515) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 954863183674900534) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 1103492970118201376) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375457) (lf 127557308973136) (lf 3375457) (lf 3375457))) (node (node (lf 15235080355) (lf 963886874261880856) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 1026922977675739194) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897071) (lf 1103512763877933126) (lf 62129856897071) (lf 62129856897071)) (lf 117656804573208))))))
set_option maxRecDepth 524288 in
private def p36234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b2845c27b01da0cb414f471180e206fc86e47078e221c1a80bc5f508253f0e0dc806b05b6422a394c5591f850e6e03a839a8def1df43944323850a01ac0dc8323202e1bdc3e487248e9b1cac3a646db8fb21b6a87cc10b02ba050a87bc099038a439287ac20d1f5543ce03981bf05ca054a878c1bf01b543be01a8380a1db07cc10c46bd8732134205ec6bd0179409e027806f204d43ae0298fbe9fbf014c7ef50e9809e3f7a873c105085e036a872c10521c710c406d408b804e008404540a58d2e0292870c4670ac1437686e8152a1bf01c40aa90dd803e404a364c7ad0d91436e30b844aa1b30cb40e850d78126418286ac73b0d3d1a5603380950d2a430a83fd07f03ad0f761a183dca16309fc80b47498fb61d22823c09b0516036a1f3c09d07cd1ade03380bd0d6e1f6434f8083000e42c239fc2b101b51aee05e90470289020605e86b70d761f643e4869f0e7e02040048386a1a717642e743eb813a0faa868c073051a036a043c087219f41940eb50cb8372024486550cd85b61bea865c10f05b64182864c46101b5431e06382b4a18b00ec05250c38842019c1a18388a183019c1c450bf817a1adc3ec8757089542f6033800901011b0636080bca177019c0b1814487bb177c1ee50b986920f2285bc6a30eb542060b19080a16b1adc05e50b3817a1adc3ec869f010542c680c82268f831f743e08640a15f18ac15a50ad81ce42ae0338086a153019c120803f00fd0c8e1848322a14f1a8c38950a582c6039c12182790df5428e0338080a09f019c0208080a04b0cb415246fb80ce413c3be86fb044a004c0039024a09f019c35386d3209d1c9e3d68726a05302f481481d6a1431b3c36f502f803202f4817868e8e171df43855033813640ca84fc071038e12fc0aa47338f921cca84ec1f504dd426e3118fb68e8b1cac3a2509985f20bfa34bc69701791ae635c80bca12f0c24818c0bd206205e284ac28f0c59424e83281d0a123277418b89bca11f019c06f80a10102423635186aea117043c0a1424b8612092a844c47709f51ee603987b8a10f11cc24c50858126092a83ac2470e021f4a5dcd0751771420e18b83191771420603380e7036607440a1907f8d9e1ba283ec06f00a2404a7eec06f00a23f7283dc75d0e561ad2359c70b0efa1aca83cc28d04691c063dd8700a01311cc27290088d371a6c3b347b9851a1ee283bcfe70a9141d618b8af68eeb1f743ba50738a923f9c33d47cf8fa21f3a35fc6bf01791d863ee8760a0e3299418b8a4aa0df079419c46c58d8a1f6c350506d8866036a835c24d017a40bc38347058fb21c12834c1f10b5608b2833c7c90ded419637486a38f921a8a831c16303a1418603480bd208e052a82fc1030abe07a2356c7db0d5941762c2901d8c8240743c55051812601ac0f89051049a1bd482dc7db0e0d41060f2833a8de701ac82846978d6e1f6435546958e8a02f434b86c08d1b1bcc37d868d0d2a1a7c3a19040a0b31aec05e5041a082020a82bc0bd07121aec82ac7c90e7d414e37d877d0e8541460f88226a09f01fc0028142a087410c05e504d81420a7c35687118fb61c42825c0510115412604e842d01b5411682280bc8d9f1f2436750478d9e1f2435d50458d7a16ec0a150438d7e0a8c38ac6950e29410600483888d971f64365503f80d200fc0738163207b01fc80ac0bd202a1a7a370c7ad0dc140ee1068caca0731cec3725021a0421bca81bc1b7028540d63ec86f28dbb1f6c36e503383ea095239dc7d90e7540c636e902f8fb61ae2816c6e503a540ae05e9029a02a1b92813c0f301151be608881528da31b443d686f8a04b050c03f90238d9640863ec869ea03f1b9c3ed86c4a03b1f7c3df4fcd813a3f3280dc6950df51e863ee87a0a0331bec05e86950d7d064604c8190a02f07c411241918232064280ac7d90d6d1ee60f982348d331a643dc501381f6022a808c4410825403e04c8190a01b181c34447218cb60dbc28f84a68d3b1a74390500b83fa07fc32b50098936401e3b3867b0d371a6c3ea40a981521072802c7cd0e2f1f7438b5003853a186a800cfcf006d3ffe3b1849a8e3f1f7c38f4ffd88e6126a7fdc14105b91f0e3e186408ec71f443b146d98d361b627fcc75f0ee71f7c3b94ff783ca15823b4c7df0ed10aae15982ab01b53fd601880330afd3fce33484dd1fe3050425b4fef8a3e17c41bd84129fdb0d8c00c872f0fb21a2a7f5c6771fd3151c7f3c7cf0fa21e0a7f2c47109313f8e0fb81f506213f6e21d8fda9fc3133426281229fbf01bc7eec0fd01153ed61a78fb49fb712f47e04fd9813a10d41a783ea9faf10ec0e384cd0a811c8e3ec8722800300240028001084612c41c381451fab1d042ddc7ad0da116c62d885bb0cad3f4e0e384cf0cde056a7e8c0cd01a600da7e7c1f703f2195a7e6c43707d53f2e31686331f930a3c21f80da9f8f045c2474fc58a3610627e1c4311f8307042a04fbf81f63ef6037808a9f77146c20e4fb98bea1a127dbc10106620ad27dac09d086a0f8a2aec55d0d0915462a886849f6702741a483ff085a0f8a7d8c66309ce19ea7d7c5230d093eb61eb85e49f5719e42c28fa98f9a1e363ee878c9f4f17d47d2c51b0d093e8e1eb84fe88af115c23480da9f43198426f867a9f3f198c33d4f9d8902120c01b4f9b88ee13e27ccc223048d) (ReplayFast.packedGroup 6 0x47263c787a2a38f17ac31951ada35a0fea8e2c75307f5470e289847f095147063b0878d0b0618ec24c51bf86be0fea8dec47f095546ee32c8684a373176c2ce51b78a2a02cc0c481aaa36b19d417951b386ea12b28d8c47d09510dee1bd85a2a35f079419b51ad8f3e1d3a8d5c7810a8d46a60488095230e11cc7ffcfff0eed469e1b291a58e621d628d1c7cd0cf546763c087830ec21f3c24d86370cf525de0e7854c92c315e42bb8036923f138424d8499024a0d6c0d6841d039211042a6487b923e1de43d2887b12c21a144bb86592345258648f87790f4a17cc8d2487b90f614744b0496f812a024c2f2473f85521cfa4a5c6430d09078e30680da83bb078c0ee80da926f17bc342491f9212252c43d852912c12426048809509f92346157833890f72424048809512ee24dc342865b0c92196443d891f12de0c5c8cd88d10f4e0c343bd8189230e252a49bc091012a24dc3d3877b0a2e13f44a5493792ee24dc04a80932339467e3a9877892f70abc3184909921217bc4bd4909926e24248cf51a592ee468e8cd896ea34302540479198a33f02540498977233b17942fb8688a337025404991889213025404787a70eaa24228cbc68906160a4c8c5c43f0c2525fe3e787a2926f465c336893712fe136c32e8095011e19ec3e687510f42462c4bd89098bea24248ccc44507f1465e336893712fe136c32e86430122463c4a59195a112464e8c68776a3230624186518f8a2e1a128c6c7cf0cf5462e04a80930bd625bc4bb91898ace179a8c3c47309fd461604a84290f11460e04b80f501b546061f383eb06923eea8bfc05d043145f6356873c9d0b03ac06f80e91d0945ee1c49179a1aa020a871c1c10206438a8bbc04300d2038405087d922eb1b2c35551738cb208628b8c0e307e6011c051516f8a3a06b28b6c041071245ae86a90a2a2d30a3c31284330c25459e2fa841aa2cb19b43445121814244840e951638386054a849c32d036a424a8b0c1bb05b6050a88dc0e5008e446a8afc69f0105457601f8082a2b715fc32b51598a3e455e32d8684a2ab025c0d551538a421a121a9d02703490d461a983510cad45463a28386a29f024c1409096a29b4084113514b85b63f0c3688224a29311f425351478f521ddc27c514588e613e28a1c28f0d1142a60f690a92283408411250af820a42ba89fc43b073544f601d83f52277428c89cd08d014544de0e38152a26b0fd422550f180e243c2899c6290d0944c61419058a25f17b4342512d85860c42895c5ef04e144a6277847d0e41449e2a28448a24b0cfc1c351238222056a890c6ad0dcd447e00b8388a23b1a8c851511b87ea028a88cc54503a5445e2db839a803305142dd8018a22b166c34251138f121b0434f8745010600241c3502d8f1240b2888c4970261443e0a290a102f5443625785a70735442e1348684a213020c883d021216144163518082a207014c7de50f9867e0e22873c42f0735436e2b28faaa197117c31950c58ee613e21a6c1a10d090d2e1a6834b0cad430603f9023206d42ee0288fbca16b04dc852c5210351413607180452099423e8298154a0d3058c81b50538cea0bc217bc03302a90bbe177864f05ed41468298388810f019c043504d811e4132052c08f0149412e07890da8d2b109c34a468d80da1a3281fc1b3207d092e049824aa04b03ac2244fd384f640921eec09507b91f7e14290ca8fbb01b483447db811e423a3ecc1b321f11f4603a90e68f9306cc85d47c7836642923e2c42321811f0e04790c48f7709fc82847b180e23f4a041c067010501fe033807e810b019c0424179812205e2112c06b04490936049824c82f702440bd417f812205fa1c5c06d07150e2603683888143023c05043db812a0f6a1c3c06d070d0e36036838c82fb02440be422980d608a2116c06b0459089e0358226845701ac115414b80d2052a0a2c0690289051e0348146829301a40a4414380d2050a1ecc09507b1028e04780a28f5f11141fb424f8126093a3d6c07120951ea63e887c28f371f443cd476b8fa21daa36bc7d10dad1e3e3e8878e8ea31f743a846918f921a423b6c7c90ed91b1e3e486c68f131f6485a468b8fb21a2a3a3c7d90f511cb63ec87468e3b1cb438e47038e5a1c0a3c3c7890f0d1dee3c4877a8ecf1e243b347558f121d523d2c7bb0f491e763dd879c8ea71eec3a947918f761e42349c7df0d251e7e3ef879e8f2f1f7c3cb472b8e561ec23b8c72b0ee11d76395875c8e731cac39c477d8efa1eba378c77d0de11dbe3d6876e8dd71eb4375468f8fb61a3a398c7db0e611bbe3ed86ee8c831f1c32047bf8f8a1902349c7bf0c81006634980188d231a4400c468f8d1e0062345c68b0031424e0738067212542c603590b0a06f043c0349036a1fb06c487e507980e641e27edc5571fb50f8e04e83e28b3f19642cf423580e608d21f2c09d07c90fa604e83e8847b01cc11e423980e608e211bc073046d08ee039823a84ab026c12a44a98cb612a20a9c07102a50566038815882b701c40ad415780e2055a0aac07102a9167632c859c8b4b19642d245a18cb216822d1c6590b4512b632d84ac894f196c25344ab8cb612aa809c6e903a1013e038804f202544060b781d2a127424c03f50ff837e1be603886f8a1fb02440868178810f151404350fb80e206fc0a950dd8bea)) (q (ReplayFast.packedGroup 6 0x108c19f91a5224a1cf482a87310eb60d8c2718448a34b0fd402380e509b213741b191a5089140be048810f036e40ba9a0c4d909ba137c649533f867e108c1fa804722360294357813f20aa0e1a777c65f0aca3bbc33c4919a67e246426d8914a67f138426b892ea67b1594987d30f0cf14a862d592a0a677148c0d653398be219647d253378aaa4cd627b8540a66706cc07686baa663145420c532f812607c4347532d81c2028a995c65109554ca69048618a64f0b6c3e353258fa619f2991c28701494c860f68224a63f198433d46f384fe1bca854c24121514c760b281b303ad4c6e06880c105694c66012801b0cb604da98bc189254d4c5633792baa6270c5c46b53118cee4c3e34987caa61b059425887fea6171d0482a85bb20b200340a253098aea167a71fc6510c96134271cce3f1c714c1e8c2869ea60b1d2437a5303850a43322e8c67125b917362e8864b0b993fa67f4867c9e273b640b18f12a60317d4059841ca59319ac96452ffa0ee19f297ec34307b14bee33692dca5f3144c34252f7819e03040f492d0a5eb4afc3fb517b802e001c8bd512f8a4644ba979c3ed07014bc62b28582a5df0abc19d52d180e201bc96852eda2fa028a975c51725cd4ba610c92e78be61a12972c12b093d4b7e15c92dea2db0cfc8b648ed90a2083447652e386322172970d0a705414b7e2b291dd0cce407296ec07500e211f426852db8e620d8a96cc8a112be088c41952d791c20c6443152d59c92059471152d19d3e4b4470d807100de4b4e0ae8e22a5a301c474f806f1c553a7e74f816302d23a6274fce9f02be3b0a967c22d0da2052a71fc23f1c7d4b3628b8189034d4b2e9578ff2a59301d403986070ba14b1e3f592c5862e1fc2961c31711754b06464831710dd4afe18c87eaa57b0c5c45952bb80e601c416182f89e2b01d4038806f1db6390c0b18f14a57301cc0378e371e7a091478e4f218486090479052b78be6169295ac07500e64ace2ba85cea563006c0138218a55f1da43bf52ad80e601c417752ab8256476a954cfbd004208d285ec6a50e8242f41c3468d8d1a089a953c2c306194a960e184c102a94a8e0f692a1850e089a94fc137253b1484253529b871202ec1135299a20a1d6a94bc5bf24494a5606b80c703d14a4e204929186920f8a946c66f0d114a2e80582348e970f6c300877d0e9547ee184928b02f2001400991faa5171b8c370870b0d62092c00380a0a3f709dc8fd4cbf836e043c0a54cbb86ae195a654c50b1f69317613f822c97cb06ec0a5493b8a5a24ea572c31915c92e260d4916f0226403a49fc43906ae0f9249dc661127614a4654493b8cc218dc32e86630cbe4a2c6168cbb17121a24298852f0bee184418a8be5058632fc27b893f12760c2c186824902ea4a3462e8fa31f5a4a3e3d28778a51b036c23180ab0bea46047e2528b997614c434486110a5e24fc49d928981b6079c943c2ad06713bce0398237005a036a777c7cd0f1a160a73ac4df028239d477983f11ddd4a1632f8676a50711f4940c6750cad439e1e590e7079d49fe31e82d6a00b159c2c146398c721e442c286350c7a19e480282d68c731c643e982d70c7219e2935c57524d5472e2b391cb0bc149f62b3878b0f3e178293dc5f90ada178293cc5f5016609ba93bc36b06f200da93ac33524e70a6430d52718f1e1eda937c2231e9945368a68082a4db1da425b526b8bae1672806c66b201949a613f8788a4cf00b411a464186be1904932c7670931498e04b802b003a026409b81aaa4c3148c20c525f87ea0fbc744525d812e007404d802d043209c292dc097013609bc13585f30d39496627984a6a46f025c04d82af246d495e341826ea49f025c04c924e8d7b19c435e52558a3213b48d852538c061df435f43d587a60f5481752518ace1612927c51d03ca06a2926c3d70bc1492e1eb84f8a493138c7fe5247813a026428992409ff719a47fd524588e2136424d5233a466236a921c3d70bcd42d604b802b003a026485a81a4a48311fc287523f8d0606a291ec5af0cad48ee04b801d013600b43429239a2e609c291bc5ef04dd1f5e138869d803a00b410c42dd8cc60b7433d869d0fad48d601d913aa4670c5c4455231852207ec11b522fa046050a916c28d244948ae10082030cad48a63ba87810a91489e04982770d7d48960f98236a4470414236522180d607b43454211848207b4108521f82ce052290ec1012437070406d52198ace3eaa90bc47309f548562c592139f5219e2908c5670b11483e1f883ef1ccd48364bf85e2a417186c904c6990fa5481e2b2856d173545ae8b58386a40b39bc0b38e54a407040c07a8e6ca403108c8bc838ca3ff00ec395c3f101451c36395870ca14304340af90a0a3fb017409b51fb81421acc84251f9836e043c0bc51f7a11a0282888c04b22211b1624b86c5214547d6085810f1cad1b163628130882310442f7846c8d7701a435d50a1836e05e48508144a3e701848f8c599043147be0308036a3db15ec8f5c6730cad1c1e13b829f0e0e42128f4c27703de09328f3c1c30232056a8f2c337033e1a128f1c2c30615478629180b30359477e0e48548a3bb15942c251db88e2135424d51d98f2e1e2a8ebc78d0b0941762b2905ca3ab146425351d386b60fea8e8c47f0e41473e23f84a6a39b03e423651cb8b06) (q (ReplayFast.packedGroup 6 0x5086a108792a86b1e5c3e554338aca50c632f8faaa85f0ae43338692a12b4254319542d8bee1782a15c65f0cf150a62fb863099770d5465d542789ae138465654258bb6167aa11c29904d950863b3849ea83f46742a6541d86323042a0dc5750baa167a288c5110d09506693b859ca82f08348ee5415885a0f92a09c35f1fc9504633885c8a81f0d3c21a83e4a81b0f1402a83cca81705d427e540988e611c4652540789ae32c2a02d37904d9500e324830aa803147c1ff842d094e120423f83eaa7ff19b432b53fd8ce2174a9fdc7a30f1e40125ddc31717754fe61458254a3571dd48d5491f89c2247c33e4ae1862a2b829fbcadd062a2bc29fac31717b54fce18c831717652ef618b8bbca7e30c6418b8bb0a7df2b6c18a8aeea7db0c5c5f553eb863230ca9f4c31918714f9e18c8c4aa7cb0ae416b53e386e2262a9f0c98b053211049b853df86323142804c12b20114f7618c8c3aa7b70c0c6c753d98f3e1eca9ebc033004604da48fc5230f9a1f543b08787123d4f5608181a8a7a70d6c4c5530f8ada197c98753d18ece1e4a9e5c43905264f2a9e7c66b0ba54f361ab83490b39080e10181f50b3d4f2e12a803507d54dce32f937324f54f261b8926aa78f0d6c93553c58c7e126a9e1c7cd0cf14f063e7867ca77f1f3433e53bd8f421ed430c53bb8ace21629dcc10505694ede01b82cb276b122432b53b3a3821f329d8c06104314ebe07890bea75b159c87a477f8ee61dfa9d5c02304314ea6342864906194e9e803849ea74b083431c53a3862e30129d0c2ad04e52b5e56b831706322eb256bcad7062a2baa9cfc45f13153f9e2a68fe70cf94e763d487a30bcd4e6e1b885a286fb0df49ccc2170b454e5e3d487a2a72b0a2c15a539383f60a4412a539185fe0cda9c7c31717cd4e3626d89fea7170dcc20e538989c213545955377862a28e29a9c2fb1bb54d1627084e3137d1d2e214874a971314745c451fb84f647ea890c0e12241453e0dc914e810f03ac043532f81d64d7291cc67f247142f607590bca203039c880520181d648028a5c28522954cb6212904a8d2b03ac34a5301808a028a952c06b265d4a0e14692a8a4b3196c941441181f21042108c03f0421491602180a0a19717b4865513d81ca44f2125c28104953f4e0768fd287bb109c1ee47dd85061f723edc03b0fb5458e28c9258a13707f49bb4eff88424d4a77ec0432659262e2919300929f0a3c84d493d837e0552491c119254920c608c91628fb301a43ec47c381be1f0a413c5b32689202e06c83e48e9f15b42f3468d8b561a321fcc3f910161d3a407c43f0526036a405c80b104e1a0c0488095011e17cc2f7897323361e8c3d387cf0eaa1dec1fd84fd06b60d7c4a7892308fe129c40784ef127a3e844c5480b8bde260a1fcc74f104e1a0c0488095012620c49c4880b09fa25341fc87530f0a49140c4852912ca11142a581c9035209840538efd1dfe10dc20851a1888a151a1fcc831012a4e244138683011e0fe2405c831104e1a0c04a808f0ef21d4c1fcd1a107f22594220880b1fed4e26418831911e94e0604a89391f3625329bfc4d50931491618b88d2930f0a6419c480b906213cc49084f1130e202c49c8fad90e2242634d8fa0910b17cc4b8483589e61582418c5f3104e025404989090bce1e8c3d3878f0eaa1dec8d08091012a13f44428859106a14a4418490981220254049863b0ada159c43d866b0d1217dc2f287a70eaa1dec8d084ff110b22144ad490783e608d2413c5f3104e17d448348858a522522413c5f5121a466c2b387a30f1e2164413487f85860bc2438c12b2489216610685848e9f1d3c2fa88588e9f21c42f98877012a023c1fc874f0f3e4e22438d381110a17d442c844510e214a49c0888526fe0254047809310d621fc42c89090ef21d4c1fc86170f4a3eb2484c90910d521fe9c6887110d64e2c42f84f3012202542f8872110ee21fc237919b0f4e1dec280538b812202548c387790f4a4e2c0488095230e1de43d28753270222149bf808f01260fe430b8fad9f5a21fa9c6c86b012202549c6877909f94e369c088850ea61e948d0938b90b217c443b9389a33621fa8c9d1931f354e063418091012a023c2f685eb10fe216443b919b0f4e1d543bd83fb06b60d7c42f938110d613fc7cd846f10ca4e1e27784a6a7031a0c43f85eb10ee466c3d38755012a023c2f6885907f60d7c42f835b0f461f3c23f84a709a613bc444931f10c94dfe9bf85ef11094dfe444937f270217dc43f85f9270b21ec9c1c66b0d114e0604a80930bca21fa9bfc7a30f9e4dfc33c866310954dfe3d087b50c364df62fb928ca6f70a3411d53798062007c10c40818102000c008916aa6ef0b8411c537583e608e29b9c97f0cf54dc630f92090cf94dbe074868ca6db408c851535186624d429b5c33f071545ee21c82930c251a368bd868c98bb07c462e5369862e0c544d553679ef63e0c2ef8f56a6cb0d7c90853638a3212a29b0c6730aea17229afc0fd05694d762a2844ca6b707b41428224a6b315f401b5357968e4d5618b8bfea6a70d041f783d8a6a304040f482b5269f147449b534d813a01c417682eb2016195c1ab8036a697008c1a4929ea69304441718152a68f4d1c60b84d718854d1e26a84db18414d1632586450ca2402c9a1c28d046d46961fa804701ca) (ReplayFast.packedGroup 6 0x80e1018254ab4706f480755a1835a06a408991fcab3f0b1c807559d86322c72a5cc57928490d662438358a5a70c645604f518cea52e279bcf371ca209047a842e985d2195a74fce9f1c564b4c70d559b838a06921b6c36d090212aa9dac671276950962f594249d37027474d5281ab024a023a5c3430bbe16ac3a55281890a4a02accc1c302a93a86030859c9d370d2401b4e27862e2fba70ece271d4238740b18e9aab2f042c0a24ec5855e09ca716c4e1139d389e7168e2702d23b12716c15d02be38b2acad2a705fd564e2ef824cab230d541f155358caa194ca9a5527aa4e29b2ac7c659231d563618c8adc830306040d381bf024551d6184898ea11f423c17741878a2e12340c394af0a1d5106a3a94411911562e33995810cad3c8601e90a29c7b38f47188f211e39562618b8bacab0f0c5c5e95585823a195aac1c675276956061629580aa7f0b8c32b4e3daa7e38f2ac0c2c7006d55fe14a8236aafb18dc24c557b9e963c9c1208e48aa7f091411f8e369827304ca9f55799c963d84abbc2431e9955d633a8489058e195aab9c5211f3a00dc09984a894ab295418a83191471295652a8a3a94f70c6453d526181664982ab8c65505e155be2708b549c7b3cf47908e3c810301b4040556d80be04da5decbbd06320c545734bbd977a2beaab5c115022e195aab4c2c705e1559e0e281a8aacb148c8b3556386060bc2ab0c317103d557e41988a124de257aaaec1130351556e18b8bf8aab3046c2685557814e06a2aaac1dd01b6029c5c45553851e0ad2aa8c317180d295618b8a54aa9f0c6453c4f9995f62d4414e8a4e99af3e6466b554d8a3a1a12a9fd53f1841304e60984d7182613944f2554b803600a4037807507020f2a503ca0709ae139450a554989be2822609cc1309be278a1efc3df1f89551e6508a3509b2330aa9fcc2f09b227c21efd18107be3f32503cc7f09be281a201c4030d0947468e8953eaa8b44dc2685543879a50347de554196e227b40a08c2aaa7f14741b7845d0e4212b4240851d0ac206747e68414aa770924a9d553d8312143aa9dc3d10bcd54e618182eeaa6f158429781dcaa6b0d64a3f55338ace1782a98c467079954be8438a9eaa5b0504770552b86322b32a94c6730b95549e2398471184554961ad8eeeaa3f547c60e5523803a04dc8aa552184924feaa8fc319163154763a48758aa37060c18654f98ace53e2a8cc60d0d1119062388640aa2f07949c8547588e611dc6414463a8ea0c2a229c46308a6036aa8ac521095132b651184df1959544e26d84e71421544626d8c7aa51f0aac19d44fd8bc24a3c27e550f8ce2195c9acc57b26b14d1e9a38c24a8cb0d6ca32550d83924e42992d3250b09542e1a59482a4db49b43e55509a7ba2cdaa83c1cf02823b0a8cac4db2329541627791b0878b0e641e2550388be17b420e5501890e15eca2454ff86322b22a7ed07b08914c963c89324a9f750ec3e653fba7f65372a77d4ef0cf94c463319310a9f353943bb54f785aa53c2a7ac60b0a8153ce3249190a9e319dca77cfa924a153b627284d7141d53ae3b487caa9d3183415594e7a8ce036aa2cc47728b213ea862d0c50f15539615c86690f51538e2b287c0a72f4e5ca6e54e189ba48a47cd54df86b61622a6ec5670bc5536e18c8c48a9b315b433385f929af088c2d65459a8b212daa6ac4370a81432622890c8a9a74a3c2f054d1806a123aa67c49d27a24012920c521031249021fbc3d707ed0d461a8839aa99b0d7c84393d10b15510e1af9442a38b47143bc54cb834e06a4a64c057026d46563309194a98f1ddc3bc87cf0f4a19e431a85e2a98b036414994bea9870a749b854c1887e1502a5fd1650a8152f608e8156a5974b2c2a3501187a24042a5dc43707cd52e62438656a96f10b41f347bd8f0e1ef2a5ac4771fe552ce1eb927a8f671e5c3d954b18bae172aa57c43707c952b63e9879d0b59528e2ba94a2a8bf05d4a2f51b98bd646e2924c12b249152ae30584590c595046a0894a9852a08d2a53c39907995296345872f06c9528e1cc9410a83717aca0d542da85a4592a50c64f0d11527e2f585a4a93b1d4c3b2549b88e63e8a8f5c6590aea47aa906d20d0cf10b26164830aa93351fc185549781320c328d5d1ab211152560ba830ca92715b42fc85e2a923198c3308ac2a91f523c4da84df1641523e27384db13615236186830f013651faa45c09901360c3aa44c43f1f81521e23e93fea90b02fc06481e92169520ea3f8037030a0c32a40c0c70a8151fe16482cb006d455604c9154a8fb28541eb89f2a8f7069c0d580f503d151e6222947787ae51aaa3ac2930d1151ce18681c528e31504a37c43f0d1151b61a483e4a70f11f42909386a8d746ac7cd546988fa4e1aa33c1e10671519623784a6a8c717ac8dd53c98be24f22a30c17509fd517e0e481a6a8bb11cc48f545b8cb217c47d754598ed61ddaa2bc28d0c5d5156339857d0cad5146328864d28a1514e2f69158a8a308c42e9544f86b6484aa26cfa90ced512e2f585750baa1672a24c6710cad511e32d85ef25f125ee2f7897aa88b08346c75213a4264012a21d00524cb49943c9544188e232aa054c523015150fe095849aa87b176c1e2531185724c42a1dc35f2381310e18c8c4298630c6461854398c8619142e4528381fa4a0aa1bc24923c5)))) (q (q (ReplayFast.packedGroup 6 0xae427a814109a619a416c883301a6033c7d087cd0f961f5438b871f0ed21b643c382df0a823fcc27b851308fe11ec23c8173094a15240e4895882e7196c24884ab024a05c40b982d70fc60734120886e8397050426982d91066033c060807300e201bc0f482fd25a223047618e231d9e049425282b9039e072c0e68ed911f601047d082dd062e1f341428717064e0b5c39282412209213618c884c8e43033c0698541106621d442487ef116213747d087cd0faa1d843c392ab112e196c28987210d0921d6259807300e24c5494685f705f2192496388bb110e3e843e687d30f1a1e8434c851710e922ee4199315258e12cc039807105f2195418b88d71f421f343b085172556233445d48758d0a17cc2fa85ef10ea21f442b88830c3249d480248cd8cb601cc038931511ae0be440f8fa1056e1f343c687170d0a3c54255812505ae08342f988cc9e2b0d6c1ba88cd041a162a772d3152579258e1ba888d8be649aa3fbc6a5214512ce419888d12c6139c25987f7106622344b184e7257d3b4626e8812911b12cc446893591f60c6444349338c9e4642426c315109922be085847b096d2236259888d0cda4b5a446c66f115e20cc25980c1019e07a497a865d0cf61f2c3b4871f0f9a1c5c17e864f00e201bc78a92d1024a230418b8687126646444464933857205047f982d71dca0b7c71184790482246621581ed1211230603888512a0e2122457c4af0fcb033c06985408e4317d42f78893234222ba259c963106612cc33687210cba19bc3f247218cd620cc26d872112691f9633d87d50f0e54342a447e38fca1f8c1fc92f88e431974325864d01a6030403a806f09a6246439088c1078e11b48dc882d1266083486d48c186b60dd4777893290f30c5c46044b38cde2124336886300ea01cc038887909663b440a087ea896720cc336896310f219bc424886309b6197433d87cb0e3e482431f84b305bd482633688630cba258c41984db0cde212433d87cb0ed23fcc3f548798cde21243358879044620628afc0e703a225f683290a292c719b403980711282258c4be8ecf0cde22c40a0881292fb258c42288130cda2504419807100de006c01384dd22be388c770866f048222c47718ec904460edc10c859724d625f28afc94102824ab4458496985b20bfa4b1c66f05fd257e270907292b30bfc968494589de4b72497d2090cf124160af815d1c5d21be01f922122bd20ce419886f12d123a63c687a123ba232647494dc90df21bc46485db125e2562474c207049209b2464c8c912be197c9e188c912be21bc00d80270f4223a42f782af12ce432c2fb890512c615b42f185e104920f5c136826f128a45cc28b910a91d32324474807326960becaaf49678bde0abc317492f9192257c2b2865f2651232643788a18bb24b22437c96710de25a4960892f0bae25644b1856721ea198c4508317262a2322960c66b12cd24be4b4886f12ce01d403985cf256a158c4ac8963041a24bc992527587de54ca4b3c96912ce257c96c85f70cbe19e43e9869924ea400c4745275a5824b644af865f12ce19e43e985f70d3249d299fc29906694b0617f931525814b664b48967279e257c32f86790fa61e7499f928d25b2257c2d6856d12c54cae2f9932b0b454f3e03980750b9a175c4ac93cf251a158c4508663265124be32880d3018201d4038806f09a638fc48c892f0e421984236921306b60f1a9a5d315062a232299fc5f912c54ca687a886ea6170dd493553018b8e55fa85ec423217922a60ae88a8a48b02ccab252078a2e54f21bec5f506f90dee2f8837aa39f038c980518d81c2491288ec5f32b49411628991ce974b044449e4ba186aa4d2a5c6c069267d0f5604a83d4970f058488e49c580d2411220bc0692615105620b8683082924262d59051254122a60d995968f93058c85e85bb0f920054002916a906b014c8004307855a0a9c06d413f827e0c1c2948b8d174e271428e85610a5a134c5c3866108ee20d45bf918d0eee13ec0ba88a8906b04fc183851d106922a60d381251212126a183c52d08ce0c1c5d28b87088227142fb8ba709be22a45d09329250922a630888a8915b1e342c548a9915a22a42988456860f0c1c34445a9a0aa0e22183c441174a2e9c2968b870cc2271426f86770fa61a6430c87cb0ed21f343ba864f0cd62e842948b8d08ee12d427d85a902ea1a4c186830716c141b633586110d112dc6a958b70914f040c836413fa40e22b4454852f2b8e04fcae08b70827f2e9c2968b870cc219e4ae395c3174a2e9c2968b870cc214a45c684770aae156429785310aa622b445588a711521f343e587750ed207744e2815904ea137c77084b51bb63df409f8685084617d45bc844709f61ae418a86dd23f1571e0f282fcab8b094418755c3a40e1a2429788ad115218340ee5207974e19ac5d0865d0c8619342a986850cf21f343c685f30bea2e6c9038b790b060d6c1af916316fd078e30581e2ab831a2419b83352b7f0a3c90e55bd83ce0ce2addceb51c92057c77055b984ae0c3aadbd1e304ae0ce29d0c0a7274156d604c809d0a1d56ce0a782f4ab075604ac141238c9a193c09151fb81c647eaad5c5172b5556c636e86a0ab5f171432b516f83ca45baad6c473093956ae2878533038a036aad4c6730b9d569e23f8483201d56962bc82150b3d) (ReplayFast.packedGroup 6 0x134c32186490cb6191cb0d82d3132a4cf44ff820d28660c6418b8a0513c6273c1cc84d1038e14f423194e7860e539a169c2d32bfe0c5cb0b89d085a7138424984972c3614b437f82d3144918262ec8608ac37196432d8a11140613842968a22ac331bfc51256178c861924231951b09c2134c3408a0f0ffe14bcb0255cb8ee6572c966817509f62882afdd0d50fc54cf632d95fb12290b4e2b2865f0cf24cf43e682d30f1a161a80ed01d0b05585614382791b9d584e0f6961184f2089ab07c73b0e5d10262048380ac1b0e741d38df4a5db03943f183f125d9582e0dd9596abf303ac8274d73805e57e23a5cd7d1b0e35d46b9874b1afd5826afd90e2ac0f138c0958b40ac0b077422b8560ac0732342738a04ac0313842728a24abff04943409154abfb13842728a28abf7190c323807100ea1342afcc6810cb2196c33f801d013a10641c055f79e4618b2afac4e5142157ce23586328c13190c32283990b92191c21f84d1038e19fc30495f300e20494340915501b557ce235863301fa0f32af8c5650cbe43d2193c04b064d57be3408647019a57b6ada8540abd719cc17c44fd87ae13f29fec39927f957a6791928ca9af199ca6b55e7a1b64dec31753cda79a0f92af1cf4d1dc60b6c7b6520d8ada17e49064f158bf23c5493d4803814e09ca37fc80305fe1bfaadfc2991191454e32d91529007200c511899b2bc626d451388031446159c928878b0f3e0c5c4ea933fa3c609249be85e28dff1bfc515435586aa141c1f546ff944e56fc4018a230ace19acaf38663138621fc4cd821b0dfe1e3442c89b48dff200c51186ff136a0c6410689e7267e091aaf3c9b51006288c2b390f5133557968e091a2abc708344da4803a792200c4fa55838be609ca401c5750bae196433585f3223a1a142ce930906b601841b58375140226d440195830ebe1dcc28b8a1b08e613e41eb8a26ab07421c28b8a1a9007200c4198a2b29da4edcac155e18be6167aadfc9b52b070c5c4ea4f3fab0600da791c43f2b7d38e624295909c6b3c8c71c8e349e473cfc12182411e453cfe78f82451e7d577e01d8874abbb0cb413d904cabb712ec945517f83e645fa853ce21048a429a97cc65b25f157663308fea9da3148476850c588e6159c1af858307ae4312aebc05f094d575623b924aaba7198c33c55d18be21692ae7c5210955573604d8293114d572e34081a6993732f451884d9193555c632695708d1b10ac34655c9896222a2ae3c0df0105570e0da80ef0d81557e1498254aa5709240ba8309061e2f6a7b0cf291ec208fc7a6550d9cce3974734950b885607b419f8908a697071c1f383e50a4a00cc0ad5267867e07c42158908925f24bc30f4e25a4ce036a710c03f2a551db601f90a2839703849a5955f094a542c3b685190392196c342950d039601142b0832b0a860ecc71080a10d621bac0ea81b503663892710c1631c4154360e4826506714b5696a816f02c63b82710c16f1ded072e710816f0395388671981651c41393608781448edb0cac2a180e103b21ba4351950b03921464aaf84a50ac24d2c1d9839d279e12442a1832b03b21ba43b68e291ca2543472655b19f9e45fa8abc51922ad542e28c955f0946196c0e3811102aa149408881c702aa44dc33a805f013e07240d48071013206448f182c32456542aad2c4370a164a42accc4f72acb10dc948555f813e45baa9ec1fb0b7208da853d0a7053d4196832807eaa6b16cc32b552b848a01faa86c4b109d1541e1a1842707114f3e01d90a2a78710b4a3653bda08e478c17f536f838e0562747c42508563a3a83fc1b320fe050a9a5c1c90a324d2a7b4cf4505b63da29a5c3b507721582994c7390d694bd6029821925c317cc2ce52d981f606fc0f452d7aa6a0c2a88cc0ef22314b269bc815aa58f07ec1488234a583241c02992bd818a3ef293ac0fd24e30a3415a5221a8f606fc0d35209823256628efc051026d10d621a834f073547361a494aea2eb01a403582dea27717bc13651058222055a86dc295047542ce14c861ea13703a497080829fe7108422543578ca2143c1ab94ae9f5f186493885829e2b0fbc30c4ed19f3a129a765c5c7079523262b387910f4a23242c2495988be17b439f9279131602cc1b9827303ea00da4a0d3bd0bc123860308e9a91af10148e648cd8b563dd2460c27926dd22ee32488798bea3eba43ac067216521be04d809704d5202601e810d01ce05ecad890a286a3426c1cd8351006a0b9c11c47f1884612c489247e581360a4406d47e3884e0d0c1c3472187e644ea362c03d0d890c9e19f849706c5073677e91750fb105ce0b988631282073441987ff09ce19f43ea8787063223848ef8336839b0bfc98a88788397058c765417390661c840e681cb02e601cc4b48f4b05b63daa0e6c4db1da1072e0b9872105b201c417f8ee082e7134c0b98813263e1f343d084f50fca11fc3f584b3062e1fc490381890d120f4418785f7101209242f2417389ea134c39082d901a6033c0a081cb02e60c9c2a0847f0fc60edc0e647e3910e05047d087d50db20b6425581252a1a05c2193c0d3019e144c2a042dd81d2020a0b9c72109ea050416c817305ba01cc038806f05fe211471182411d9d0b760a085210cb61a1416c81cd00e2006c01382ff1d92165c10c41cd80e20bfc77141738e42)) (q (ReplayFast.packedGroup 6 0x98c12b80411a4648e46ba82831492360c22f83a5282a17246bf922d07e61d2a524c6251b0e0a0c6918d7b09a618946c3862b0cb2196c22f8459282a552c1928d7f035e10a41f980a49057161c31586250c8a190c157882b0b961724039842f064a117c1c983a51492364c6f9826302de1f6c6984a49835e019c0208a4904b2098c6c58d9f1b360a0cb10816f1b2e4c1c8514a49949207cc8b9805d282a0c0cb178dd71a5a05a4390c0410e4129266cd8d2502de1f6a415c067055220ac039922d046e48c401a81eb1b1618946cf82830126117c22c9415064a365c0d785df085241aa415c62b1b3a20ac013801b22e520ae312862b0b0e367412b82632472019c22f845907ca0c940d78df51c2634ec7028db300820fcc21493228faf292418b8a628b0f18ac32c845f0b0e4ec46ce45878cb2196c01090ee864b196415885ef0e7e411c04b87d683030abc18185870cb24de46c7803f030204446af80310c861924154832502c635e40ce82f31ba234b411a80df01423694357824105b6419c9ad4325830204440898d6d0cb24de46c7858700620aa46af86430c920bcc6e882351b4a09040f6914a8303009401586810c92191c15882a9064a060406d4325ac66161c15783030cb24de46c783251bb658b46ec80eb105558ce2c382af060658bc1928ddb00560ac4154815f02d2357c6bc90f10aae4a52b16c2af2c5958c63158ddca0bf06fc82f482b8b0e00fc20f8077021200cc00f80310cb2196c15485ef0c2a58c4851869f0d421aa481a875d08960fb41c083c90c46176411b882b1b520fbc21b8dac90571bbc01f80670cb609040f682132c6637b41af835d10561a3ab19d2a11bee0fbc21b8e06ac6310f41d5862c864b0abc19284af025258be1818d48864b161c15882a9055e17bc192962d8c56589e1818ddc864b134c0848033003e00940158681064a158490e84372c4d58a6075844d216e428ab13c6590cb60c0c6ec8d4924c203ac0b686c50702374a192c6810c92191c192818103d135066c78d490e47124c09443258cb24de4192849327b5161e00f82b1055e58a2249c65b0926161c26a84db1639161e24996270b0d124e32c84930b0e135c673820d1551124e32c865b09aa136c39143258cb204a42498d431aa235042a28324ac570bec68656299f7a588ab13c4d7168141ee83d844aac4b48c49168270ac470c0c6865621880a503ab0fc2fb1bb948e601a80232471559635d8417002a0e1a7ffcf291e9a09047254f2d9d9a3c7c16d8f2c8a0711cc7ff84f8880f101c2819564ac3b017cb0dc111026d242ea6f890a90ab0c5418b8854a89b15d4303866b289a172292ec5ef24b924c606580bf012e026c15a826e922f245c26b84e11261245e48b84db1235585e222854cac1311c426b849aa9bf117ca6f50a5812e0264852560789e64382affc37528d146ce28c84f3236544ae04b809b2255572e2799362a37717ac28e91baaa57145ca91c02b248e548aa69c3d729a613e2a6fc09d012e0dc420a544da89617ac1ce862c91cf21b418c88e6a25b026c04c912ca88b1d14ae1540b88de18eca6f95cea73311dc1eb94e50f4617827e2c52128c5114ea26900487c317d4153830708a60f847e253458be60dfc9cc50658cb24b9a0ecd06503b14cf6515844513f946de8db8b1c9f533ea48ee51b786be2c3281dc02d0136007404b92388927196c2498b0e9a03142c7e049ff81d603a46e449598216051a114c1ed048208a2391cc97041a2a42249d38916410c9681d8a9485a717741e6412989a61a04169816b02da04a427284e7064a35e46c28d0306060ce47ef8d710b0e0f042b0432585a604a427284e702da05ac09283250926161c81381e513fe0c0c6ee8d2d07820ebc6ec91a51ba9161e32c865b19162a2c1068b12892703ec9a28722864b134c169812909ca139c0b6816b2bfe049432c865b1a1a346c18182ff064a256463c8493078e582494686110c1a1772249c65b162619646458a8b041a0e64a198c8c864b0b4c0b68d0d06060cc409484e509ce05ac09286590cb625646458a8b16260834680412982da05ac0b081250cb2196c8db960715222c7464b820d02524cf42c381e1064a124c19887231a2234066828061043200d40fa927907011c8e7de90eb00aa364a2c3c6810b0e06b2192c32b0cb62c7432c8c97152208349a28d0d1a0a0bfc19882d91a1e0c940ca825d1a0254ac68443259a1609ec32d8b1d19f6038c05083170d561c8c1925345a04e43ac6928d9d07820ebc6cc91a51b294cf61818d5f1af24b6468651b7824a196432d895913fe0c0c24b8d791a1a2a4458e8c9721d651124ffc9590606124a4acc1e522de161e8138d02892737746e983bb1a190b4e1698a19137e196c50584970cb228bc4d2820d024a1a042968a2b092628d42c587930eaa161c8f081ad13fa027c304c44507f9161e4df8659145e28ac4d2820d0b160c5c4ef87930f0e1e2c3b986810cfe07242a58441088a27f40599261236e06ac1e8940b1441124e09284d32bfe196c5058497092626fc2968659145e269410688130c1228c42b285870f160c5c4ef95cb038227fc181929512b127fe4ff8431087e25ea4ffc1e10c92036c128830a92b3196432d8dd31b1e4de40308219006a25641c042d38cb60b4c4d79345136214b44da42d3abfe) (q (ReplayFast.packedGroup 6 0x437c8928743203603ec7ef8fbd1cb60084b1c828d046e1764b1dcfb71cc558e672e82870b5607b4116963785b63992b1ac0fb1f7a0eec73390df0856008c1e091251cda415430b80f10eb6112c1f694af0b0d58ce1988e62ac634a34388562d867e399a86fc4af2c5a39540df90deac5b12c4b14c3c31cdd58860758082aa9709ec7325227878639c23d5d2351cba07cc07887ab20aa1df4215806d0e1a169c9188e5f244e39940dd8e5504721d1e1728e628e1b430c3a38e6a8c030a0c126870d0c014f6e21b8354a7870f04738535d847e090c7388e5b1c2a48d4991c3c11cd948d62d5842b01e2185c73893011c2a0f0c8758e6f1cb236043ad905507120cf41a18e6b086e48d41f253078b5610ac82a90670712005c950530181e20a1c121868c87ff0ffc9e152f38a163f62964c1b51cc94536001800f22994a662db8e70a52b0474ac5523d87da503a91cc1bb1caa133490450cd9caa4814866523583924cea8a5cd1f0d091d1e211914b0f561d1c82a87570712412c19e83ed295d452e13e86170846180a89ad2311cbd418e1228e5aa0bf09f430b80f1054101e621585ab03e2024c143806b12120e2439e874320aa406c3ee82d900f2414482c407981ce01e472c92a5021243ea828c8311d87395c0dc8e649d1f39c41dd8e67075e0f047348e8f0b560cfc82883bb1cce024c143806b0b561f74215833f05b21c4472c8e6507820e24a228e6c8b6b16d491e44cb89ca139c64544c5898a132c8054e2b9e2e38ac0b38ec29fe7039c8314f139a160cb46874e41ab0246d26dcc47729a526a69b489cb063226a26bacf131c81161e2c38ebb07e639b22c3c3f507de39aa22dc0eb2532361a192c1630291060629f90e080930abc22d9623055e060402493530786587a024c2af03020bec0248d790e22357c2c38d4900de04a42588dd503820c920c0c2af060606046ed83c31bb906062c38d49009235e40c08129095e24f491c432588760c922c3c18120bd012622d81810cb60abc02482d92c56477c157804905b2161c315961e8b0f0abc02482d905f635242c38d2d231a1ac4375845b2c5607240c086810cb218546ec8d751abe427c9a9856102d604a46a09119095e06bc9644d75a31a1ad43ae86b10dd6038417d81b302ba44649a983ad077237546e984232269161e157804905b2116c6ba404988b60abcb1181810cb6477c2c39235055e3fcc181914b252a4b1c83c8d5f1b1e35246dc81eb00d2042c3ec804901261b341d683b90d1e375419f8dd2a52b0abc181914b2473190c32482f2a46b014c877514b9fe6060484f50a19a22102468a4ff3839206041578ff30cb6477c85050e1887a4382877c65921d9438698085c7006a0e6a2c3c45b055e588c2c381c903020ac415787ad213e428634083031fbe58bc6ed90e10e46363a835c1b30962052282fc65b23bd3fce22d82af2c453606211935c8b0f161c157830308b6060432186490cb60abc17a962b1a5a357c8bb91df1a91161e22d86430c920abc2c382f51aeb409cb154587855e0c0a22dc2af060635d412c80970b0e060432d82b105520abc6c0819d2c5e36e47f98d5f08b61c8c0ca8ddb1ada374427a8309095e428222dc61508b6119c2a1815f007e3764b14921d084601d46ea445b8a86057c01f8615083e116cb148dd89fe7025c87881bf252a14b40aa4d819b021a04870865b030235d4a6482af1af258bc2c38d810a86427c6af81b302d2039c3b686a50dd6074a6c0cd750b0e060432d82af1af25324b1787231bb63604365865b09ea427c25788a91abd3606073803f0d3e36046ed816f0ed9360634f80e70cb613d48518163097e357a6bacd7501d617bc2c3803f055e0c0c69480a10d5e1a8c04182411bba36946bfc5d92c4935d615783032c623762692c319148d161e6ba82af0b0e34a2524c0610701161e5248d751afe095c91c86590d3a161c0c082b105520abc30a8ff31b020fd46924d8181d6196c91a87c30d6a0c0c8fe8d809fe703ac32c865b00c20e041f692350f861ad4181956d1b0358bc3ae815f0896357c20f90f0949335d46bf82572472161c0c086590cb60abc6c08a4900c20e041f6845f1a6e362e06f9234949335d4524962d1a6d292615781810b0e35fc6c080df149248d26c0c65b060647f4b178dd902da057c6ed905f1abd29266ba82af149234a61818d2c94930fb46ba8d7f04ae48e41578a491a460fcc692c3031ba5348e1818dd6949350541818dd88813016c32c865b081120ae1f78d870bbe1d2e3ac874907b5161e2c380e701be35c41318d228b0f34942c381810cb2196c157874b1b3237c46c0826304ae01844158d3724724bcc91a474b9a4a06041578d7527b61d2c6bd8a491a611d2e157874b0cb2018410c81f3004e095c0c082af1056196432d923907020fb434082af03521f6c6948d271b161d6c8338d3b1a5a188c1d082fb1a7a34cc16c87dc9b171854225841f038a0c92204c349081135fe15793da9a4b34946bac2af04c64f6a692c2af0b0e1d2c020835b03021a042f78615083a35d469b8d2504ae20ac91c90a30d521d746bf843f1b0e34d41f1850b0351361e1f78ff29aff34f421294af08960fbc69a4d7583020abc9ed8a498fb620ae32d816923fa58ba3a5c3031af1161e03386450c86185431586250b0e20ac6b88d7b1b0e) (ReplayFast.packedGroup 6 0x7f40df8e5901ce070c72b8e6506a2035403f869f0e0a5a3c3a381fca07f07f406a80cf0192347c01f80411cb6399c0f98237046a19cc175814d23dd07f61a88e5503fa39cc95490c1207e5a0a954ce550e223964738968d01160b64b318e54a43f16fc11b50c183fa39cc72a8351035e3854b16968301ce4aa473790c1243e16ec35290aa83fb5a1c06180211f7a5a0c70a8e5502c607f2954ce1506a2039c0b192a91ce65a1c0f98e5b007e01fc35387152cf63992954ce1502c659fc954803f2cea396a954c16306a240fc07381af255201fc006922ea55358b40338351035e039cb1c903ca1833854257835101aa39bcb4084b11cd207140e090e11cae39647388e7301ce4a5c81f90c1007e396a045c0d5046a030c045435181860354b428351255259dcb215685acee395406180d52d0a38547de80210e8e08d2b42d6771caa0354b168e731cc65a141728906acef5a2cb3b8e1506a2058cb4156918daa1d141c6568b8186035411a802103e65a2c7de8e152c5a5a14739568b81aa08d401080c31f7a0d42b3bd68b0e22396473885b90b7e39cc73496772d1b0594b14567785b21c4472c932301de59dc732568b818603540458236ad1310ac73956638e2239641e183bb075e0f047378e671cd239b48358fd50fe10d460d780d51c2a39c4b449225046e48c411d8e5b2d0a397c16c82452c9639cc04982831cc23954b4590af06a239b472c966301d606f48fa89c4ad1339c470a8067035e03542d385b90b7e16f47398e6908565a2472a81c3037e399472b8e5905120244073916d0d72399c82d968d2d1f08d496381eb0496397ab46c0cf0192347c118964b05d605348f78e5aad130704b44568b9c2a398c1228e6106625a261a88e58ad0f035411b85b91ce151d69b58e6683fb399470a81f32d0a07ec72f81fd2d0e39640de8e57062651d2b43ce1503e65a1472d803f01ce01fc35387152cf7422cb3d56859cb60914b3dce712cf63982b16d6812c5a5a0e0e08e58ac5b39c406a8d1f02c63954731962d1cba0b9411d9283046a16f425d900aac5b5a0c73881631caa0eac73480e7035e019c73282890386395c048905920aa5a141db962d07115a162d583ab1cd15a0eb3f9681838e4812b3fc42b084a39a4b3ec3a51cd940fe16c92c71cbe0a0c04980d5046a07cc72d80210476030c7de8e15207e39c421585bf1cd10d467388e1501ce39940d780d500ce0d4416c8907258e08ec72d8e5f0b7e16e47348e730856593c351876c86a339c470a80e71cca035c06a8d1f2cea396c1228e611cc659ec73996771cd216fc11b84c506a159ee06b80d50c4659e62dc8612acef06bc144842b038a395c8fa8091138959d67388e1501ce03540f99297244a39a42d385b91ce610ac8b691f31ccd429e70a8e65065a09ec0738907214e396ab39ce211cb559c696380931cbd59be730966b84ae397ab1cc2891cc958d67de8e14aa1b10f41cd482784f60a247308e73020a10cc86842ed904e108c14680eb05da543401c803f0082396c73381f323e10bb60368d1f0d3e1a8c39d83890b4e48c411b823b1cbe00c40fe82ed0cae3994b2781af0372395c28482c9201d5436075842300da58849048e57012249d42d385b9071239cc82a8e65051206e482c5283846a00c40ab5275851a48b411d964b1cb5123e03982eb0cae0d2c08e8f9d091d40e61d78e709b031c4472c80ef07060f0c1dd8e6f1cce54342a296351b02185430b8e6124ea0cac9418e550fe240e498e52838e8e4a0ab1ac33f01de108c036875b0eba41541c485a72462397c049828325921b02b18c3430711437e00681428e2339c41d78e692c6239cc3888e61129e398a388c71108464c8a388c3bb1cce58d472e96311ce654f486f91252c721d0c72a901b0e220b64b3581ed044a08fc7318e61129e39c2b36c3ad1cdd59ae8758e5aacd3169c1488e5f00d2593c82a8e710b7e4b3e1c68e68a4a70a4472f8093051a398414a8e7300d209d407884250c2e494a65fc1bb00d20b6c65f905920c2419c009822c997f003400792ce8da309d41468e5d1cca07c416d822d0da232fa9d7c617275d59961408e64ab0b046cac25021a042020ab30c0fd1c2a040472c81051cda037406296611cba5994b318236accf408c19256658202396407e8e1502c606cc03380dd0eda1a8cb278e64acc7347c21084231cd639a42628434acc3058c0d9824126063992b2fc1632cbb054c72a565b9cda59661d38e70acaf48ac12a5655875e483c734565380de03f406d5651836a09ec3c4564f81260a0482c5299884610842128e691cd639cc94c8434ac9b4084115564b8482592673182e51cb947be1a591eeac8f06ecb21ce6305ca3952907c0ef00da108404a920f1cc254f4b2192c920b1483e1dd920f1cce03f4077842107863ef4737801f224e1d6c82a87e30fe212bc72a9645838e0552b21d0550fc612bcb2181b3036239549048e56ac8754f40368095084203bc3c48757078603bc2108e6f2c86449aa9ec27504ee09e413e8e5f1cba54f473956438776483ab20c43f1ce5417e730824520bd58fe01f9620ac7b056c72a5639ac6a397413c83c3077639bc73390eb1cb60f040f6823f1cda1fc43a1901b2c6e0892b1ad6311ce60a542dc823700423efab18c5f72c623954b1c96351cc158e61dd8e670856))))) (q (q (q (ReplayFast.packedGroup 6 0x94015808b01ba07f406d84331cd902f6012802b011602f4384c0dd03fa036c2188e6c8dc3046c08c842b085239a47358fe1086902f673981191cae06e4a3f8e5d00d6024408d936d021200cc01895c31cbe07c41848709049e177c7358fd9017a1b840bf84f71f993f6601980250056022c20f842507ca4324736470981224db4084870920b61b8435c817f085610a427b8e691fb239aaae1c30d04a951fe3a3947eab5f0c1412a5593806208daa3fc03104694db69b696391ce54db613a803126da0954b328e5ea6db00ac13a80252cfe00cc00f80311a3e51fc9b6823728a31704ad7536d806600ac012801f28fe048418653518116055286fc1551ca91d2e9548d1f0989161e21284411cd6161c86f85df06821d2a954c035227d44d6162945128a91f46212842b085239b47348e6b013a1f42392ce5903660b6406e80bf1cc20a54045807702c6041c7328827065a0ca473887250b721a8c9129672864b06ec03481fd02c64aa49a6869f0d461cec3658325028612bc006801524ea39cc8708e6908461f14b2785a722694d360fe90a2a55306ec03481fd00060024002803f0286396c36a86cf245a1d142d387c51cd2171c7399275884a0a2482c523d9cca06d472c81012479499e0358e5f01261a7c3c48e63247b39940dd8e550372395c08c81b51cb2022c828833105c605540f4830b0a4a403a7e1c69f0e760e9c1d983bd1cd2399c737833f1f860a3c739842b0b560e227e1ce650c561a9437590af1f6e0cac72c816f036a07422d7c24305b916a62d38fc286ab399c734833f084601b404e81fd011610dc2d78e73247a39641aa806f01fa43448238e5d1cbe39942d581b50b52593a1aac09d086e16bc739923d1cb239a473384410116347c70a83c9078e0bb42d385ab1cba48b414690d11cb6018c918937b046e397c018966106aa4d3472a42ed867e108c03681fd22da0e240b187451caa12fc17692091cba395c1438e650122570a91ec44101161c4408083c70aae58cc0f445af886e39a4733844101160a3cb2983c9078e188c2d791f5ac7639622d7c623011610dc14796531c2a108c0fe8d1f23ea169c8b681631caa01c425f909f26de007c019811d0b5e562a8fac041067e108c03681fd22f6397c7328093036a0a0443a90590d721a8c82781631caa49d484f8e5d02124a92174c2c7023a0ba286fc1fd088239ac2c3842108911eee19f842b0b4e0e243a286a900821df472c87bb1cba17349ae8e608f77010419f842b0b4e0e243a286a920aa01b426987bb1cc203a4851920505ca399496390512c9e397a3ddc0410efa39640458d1f051a4d423bec0e702de428a2e6c7111c2a04140458d1f1cba17341208e631cb60cc42aec2650aba07a22e6c5f7070617343158e5d0b4e398c7db828b1cbe1eec93385df1cce0ffc7354605884610dc8348e6b21861d0c3be90df1cbe0a0c2ef8604a1bf10dc73590c30e8a1aa40fe8257258e396c01f80831cca592c1448e5503761a5283fc2832b2541a62d390691cba58942f985dca0d3169c2d58e73087e40f614786128e4f0a140388e5503760b6c731894f26363964195816306521c9439386cf21be02f27e1c5ab0fbf48c472e4417882e0e1a0ded01b18b9022e7e18e6d03fa1f7c734808b1cba071c0e281c11caa399472b8e5905b606f470a816320d216ec73886a52c59113e8278e66837b1f7c734966d011639747e18e6d037a39940e38e5505b6070472c81c523ea1f7c73484211cd607f42a2816522c241fc36a96870eba185491e844e837b39947e18e6d03fa40f49b68e15037a39649549662ad0f030c06a832b065a0ad473052a9811639740358fc31cda07f495481af050a416483387df1cd20b6c1168013075a2714b40c1651cdd4aa604892a8a6db06f472c8fc31cda07f40458e5d2d020244001800d1cae070c72a8e6502c64db48b056819ce2022c72e90c10fbe39a41d08e671f8639b40fe808b1cba01ac0d790590d46413c1d59680ac5b413c1d08e66837b3f0c73681fd207a022c72e81af0e2206fc0de8e151caa395c8fa8e6501220a1416d86b7138a090c731962d1cc239c44a78e7283fb03ac07781fca07b1f7c734903d2072385281ed03d011659fe8608e5ca07b1f7c734967f207a5a167339683874239c281ed6810116397403581af0082413c81e869f04461b2c3c48091001a395c0a181c31ca959fe3ef8e692cf70eac73847df8fbe598ab3bc0411ccd1f7e7e18e6d0846022c72e81af0fbe39bc0e08e5901de07147328e5723ea0a1416d8091138a058c913d2271c2959d69138e6e8fbf3f0c73684230116397425896751cb21c440de8e151cae399407587deaceb3f0c73681af02ca59d436786e922313f0e7e18e70aceb05940458e5d2c6e41aab37c2db26b53f0e7e183c11c293f0e7328fc32cc7071c72a55db874e39a2941c3bd1cdd3f0e7388fc3077a5a027e1c08b1cba4a0c7e192a9838a395a941c08b1cba0b6c1428e71035e035436986f720364a0c1218e61215e0cac19452838116397416d81af26064d6c85880e92cde396a860c2851cc940f6b40808b1cba01ac0d7903d0122395c0e190cd1cc940feb1b8e5486a303b407481fd9cb21c4470a408b83fa0d4470a874701150d460fe80d51a3e0d44b1696811ce6398c172823b25061714aed4351a07e) (ReplayFast.packedGroup 6 0x3954034936d0b561adc0918e570066025473584370b6908ae0918e570066036411580950b7b39ac2dac50b07d508ae2da8e61018a0ca472e80bd1caa01a49b6801f20b2419c1158e730526397c2de90b08457113c734936d0b564d7411545b5865239742278e69017a3954034936d051e0a2c7398e5f0b56024c80c8c5c8653113c73480bd1caa01a49b6808b0da20364148828d052a397c7328e611ce6024c0dd83510d821d3438483291cb216d425784b10a82155c73745b58b6a169c05e8e5500d21b441468e6106a24db41488e5f012639940dd905920aa113c96743298da216d41488e5f052a39cc049936d051a39841a880bd1caa01a473281bb0d821d3438487890dca1afc37b80d901160cb419496688b6b1b441488e5f052a39cc049936d051a39841a880bd1caa01a473281bb0d821d3438487890dca1afc37b80d9021200c404586e31cb20cb42da8329837612bc2a0854303ae050419447098246395c2278e6909ee142c1ee8e6a8dc71b441488e5f01264db41468e6106a202f472a80691cca06ec360874d052a39cc06c81231cae113c73486e3095e12c4737855706263f0473584f707b91b8e368828d1cc20d4405e8e551cca06ec1488e5f01264db408480310b691b460918e57024200cc00f8025005600c468f8235046e562c2d98e70862710dc680417f8246395c01980310126025472f817f1cd5063e0b2967482ff10e412a818f07d5048e189817f1ce6048c72e80bd1caa06dc048844f1cd24db408480250056022c1478fd90da2036cb298101020a385472c8e6d02c6108cb1b89c48da305fcb2043139cc2399418983510246397401886d10dc63f84ad78e5e8da3113c73480bd1caa0094015808b083e108c06d8e6d01fe480c70a93271cb10c4e1a8817f1ce6048c72e80bd1caa06dc2278e69021200cc06c82931cca397c18483132cc21b8a0bfc1231cba02f472a817f1cc20d44453417fa06203642278e69024639742d580bd1caa06dc084808b0516397c73286d106120b6c25784b10fba1c2473786f503fa1b74736933702fd40c611e80bd1caa048c72e88a7ac6e1c262278e69085602f472a81b726da024403486c10e8a1afc80d81231cba16ac11646b78d7e1b0480d8745045b447c116423d804a00ac0458708824700c4091823d06a24d0c730423d824608f435b82911cbe1b8c73246b78246564a11ec44f1cd202f472a8025005600c4045841f0856108c7398e6d052a229c872823d01b603fc3928e14824702f40ba8123006239c435b81fd06a239b47309079051a0f0485782c705e6385419880e71cb11ade7328e710b7239cc2278e6908561b8c72f86b71fc302f472a8091036e04249b68069206105e636e81788dc702f472a8091036e04249b68069212d1ade1829392889f1adc22780bd1caa39c42df86e29d8702f472a802b0116041473290d105b63972385c1bb1cc91ade22782d9017a395435b86e3ac6e397235bc0310471113e21d80bd0dc616ec35290391c2a113c72e86b71cc21c2c370c351209e5a1235bc03101161adc14686e0889f40e470a86e30b761a94369901b26da3a3c2278e61016e1ada227c0bd1ce20eac1d09205089d1fde3fb80829d1f090c2d787f7800e0892371ce65017a395408481bb02861b8c70a870bacf64812371c711075a5a0472c46b7817a3954034936d021200cc371828d051639747328e5f0376024c35b905903fa596a371c0bd1caa4db408480250056022c06d965301ba040470a8e5902c606cc0a189c50b76000c3fb46e18fa239cc2e382368d6f1b3c833814b221a31722dad06105b208e2189c6e30e16592a05ec033062639cc2da80bd2c7239a22e6c1e91cb102f605e83131ce60a5472e82931cbe07c408c8e571cca0c2476181090b9a05fc371870b0495173600f80bd018a0c4c73982951cba0a3c730936d1f7a385403583511d86046472b809109ee173435086b9084e108c7358e6d0b5e3eccb3b45cd817a0c4c73981190526395c7328e5f052a39740f8905b049516f612196348b6b0c4c739811d0236347c2da43139d8602f408c8e570122047408d936d1a3e16f4730828b051a397c72e86b706263a3c70a8e710b9a16c473445cd9cba01ac21586b903fa039c73685cd1cb10c4e35b86f5017a16f4730828d1cba01ac08c8e571cca0a2c72f830903e2046c1898ec301224db437086b91fc239a42d592a11d1e385403e89d89fc302f408c811b01b200cc7f0839a8d6f046472b80bd0b7a3984732828b1cbe0c241468e5d03e23b0c06c936d021200cc82d86dd049e05fc2ef963a8b7b1adc72e80310236047468f8e711cc60b9411c85bd2a691ade35b824326ba385481c8e688d6f1adc212842b2c595966b2c8e68a60f1c5415046b780d60d4476181191cae02449b686bf0e2a399435b8e150e2239647e98617264639c235bcec300d6046472b809126da416405e80d900661adc9838e688d6f13341cd85a70d6d3b0e08c8ec2817b02f4732547f886e39aa05ec0bd087e02f408e811b1a3e51fc2dac5b51ce159860bf84272c7713dc1f58e6aa8ff00cc05e8fd90232395c048936d037251fc72e806b023600ac012808b01b658ec35f870b0062570c72f964b83e2092ab1dd6391cd2108c736963b084e39aab1dc61308ca52bab1cc4cd2a1958b6b2d8e689fb3)) (q (ReplayFast.packedGroup 6 0xa1c30282411cb6095c72f81f10c0108b6031822d1cba0e3c736964103aa385414386050482396c7318257247a1a54a3f460583aa38540fe868c845b0abc3418063083e036473896250b7239cc3028e6d098608b48fa44c3a58e1ee4138422d83aa385407384c322da08b2302ce7103aa181470a46e3864a3962370c0d91ce2452c3138e631f6e06b2300c6010bbe51fa1c7c0d901a6033404590e480c71b8472e8e7100c60e5473985ab071e39a22c3d65f1cb10e3e3708e5d1ce2018c1ca8e73050e0e9c1d583a11cce10ec1c743958c46554a1c7c08b00ea411c72f81d51c2a010473681fd1cde1b8472e85a7084a0e3c21a84cd240a499c851438f9cda022c2c385430a8a1732031c6e11cba39c40ea8e150116018c3118e73050e16ac73480750742399c020843b208e39c40ea8e15074e0eac7368e6f03fa1094933817f8efa05fa031c6e11cba169c73881d51c2a019c04582a70dc639b40fe86f11cd201d41d08e670082018c72f827f03e210ec06d8099005e027472b839b1cd613342108341205e3952031ce71074201d40ea80bd0116095c8238063071e0e549548fd08de341a47384213848207b401f962104261bc435346e39ce206f473985ab2bb51b862d38e710dc239a483486272c491b8614684c4845308a401f90208da7402c11b46d180aa3ef20eac1d51ce11ade73082571cb50d5613e905883ab1adc1aa8e612a7a0f0473681fd0e2239640ea8e552c52189621181b302ca12c431280112ac918960b2862486ab0eec1e08e6d0e2239641d78e69241e0d5473541d5a6461c4472c92c90d7e075473083bb0da213341aa46d18e223964b2a8e6a8d7f02f49a841d583aa1ade1d78e6883ab07541dd8e6683ab02f484f833f0e22396421181fd1cde15143888e59017a022c0aa84af1cca0e1c19687410dd60752312c1b30962105a2dec42321f116a67348e5d0b52396c21f8e73260238546c08e708b5348d4b2044c59ce21d2c90f4149811610ec0a4828d089e3bca0a4d67b0876347c73085a9073612bc26684c51caa4814370869f0d9605222dac1fd05220a547328e5f1ce606ec0499274829308e416c870b029116a60fe8035067a0d1c1a78e671cd61084918957f1cbe39cc30b882a8987058cb21444fa6f6040472c81051cda0c9673182d905ca39541928e64870b00fc06e877d0106396412281011cc10ca6121827906a2019c2d3914d0f12109473885b71ce5093e7328e550376433211dc42b04fa0d4411d8e5f0126093c72e935d0d19093e73793751cca0b9472a9205096206ecab2423b84fa0d4411d923126ba397211ece5f036a593a11dc68d0fbd087e0aa81530976130ca9f41bd847a03fc70a81bd1cc239c4731821f047639741218e5906a20ef41278e6e847703142dc823b05ca1c9472a423d9ce24a0c73881bd1cc208f41e08e15043e39641a8824f82de42ac353871521163992091c1b5024508f6219808b0456397412193c31c29087e219808b0e22040c70a821f04863974115c2950b723bca10fc3510c4210cc10f823d1cbe1a7c1158e5d052a59e211ec7111c2a020c020822d8766399a115c0bd206a42c416c90fb207d087e3888e1502061884219808b01360a4cae690f100ea395473483bd1cde481425890ab21aa1f8c735917b0b4e0ffca3a41bd9ce245a42dc8e5d078238541de83b31cde399c0208e63129e39640738fc30ef905feb198e5882970d0c214873b071216ac72e85a70fc612bc036872d0e0a025405e808b0296397c1ee85df09ee05fc730828d046e07ac12783050612403c72b417f817a022c1a887890376437a0a5c34308521cec2d4838882470cb40eb40b79cb238540b18123029639843128e6500ea39a42138e6b016e02ec0398e5d0182107c68f82db2152396c13286850aa21004236412382fe022c091818f851e43920bfc09d1cd639c421395da829701cc0a541239cb23854730817f083e022c06d81231cba1c9470a817f02c6429a0bfc29502973974091d3271cc902f6019844f1cd2048c72b80bd083e109c2de40bd8246395c05e8e5526da0424012802b0116087c0a581bd1ce605fc21f80db031e39b490190f701fe39647308e1502c64cca0c7c22b031e3962115c44f1cd206f4739822b0e22385405e8e5526da01a410f814b047a05fc3859112845706f473983291cba0094015818f1cb21c447918e15048639820c7c14b037a39cc0bf823d043e113c73480bd1caa4db408481b30f921aec0c78e14837b052c10f80bd1caa0ca472e823d26da113c1158e688297087c1948e5d089e39a405e8e5526da052c116822b1ce5052e06c821f065239742278e69017a395408480b503fa0d447368e611d860a3c145814b1ce6397c36985ab037908b610f83291cba02f472a936d02120a4c7328e5f03760b6c86b422b8b5632fc732421f865239742278e69017a395404584af096239bc10f81fd06a208f47368e6101b21554761828f051615047398e5f0b5631749828708843f02f472a870b1cca113c73480bd1caa12c473783291cba01a49b6810905b608ac2da8e7302fe416435c89c50d46419c11683851ce2087c3fb86b6843f0ca472e80bd1caa01a4084821f0d1e01ec913422d817a39549b6806920b2419c82a83291cba113c1168e688d6f0f0c70a45b5865239742278e69017a) (q (ReplayFast.packedGroup 6 0x413c73382571cbe0e8413f8e69084648f404041bd897e1afa0bbc063002e040472c86bf01ba075470a8177097e39ba0bbc16f2155005e35f801702b7133473440179cc2052c72e827903aa385412186bf095e056c34f873b206a06f40bb8227002e0e2a0dec6bf095e056c34f873b1cc2052c72e827903aa38540318243206a02f4736810708460e1c00b822505b243ea0adc0bd0116054c0ea8e151cc2052c72e82430d7e018c06e80c1017e02f468f8675098e12fc73783850106396c02081fd1f9e47bc733414b817a022c3a3815280c708ac10f8e6d037a018c0a58e5d04f2075470a824306a202f4045815b1cce010411688750d3e003c81a822505b20f720adc15b2d0639a2116c0412c4108ae0ad8e691cca06e491c8e56843f056cb2c41fd817a022c0a982e31cc506f6031814b1cba09e40ea8e1504860d440de824f02b639a41cf84bd1cce59f40ea8e15008202e40ad8e6900c6052c72e824308425884735869f065210d20dec15b1cd202f404584cd02a905de2d581bc82b7056c7368177037b06f4739417783aa3854031814b1cba09e412183510d19056e1c180630296397413c81d51c2a090c1a8808b260216a42118e7302b6397c04d829301b601c472a870b0fc2001e033878920b221d4889869f20ce001c85581410449056e732814b1cba07c4049842303aa3854031827904860d4403380bd0116056c82c911320ce12bc2e6822482b7108c0ea8e1500c6052c72e8279048602f404581bb1caa056c11286fd206a1a7c2d7800902aa12bc8a8415b837608aa0a5c177052a39cc031814b1cda0a4472f80931cca09d4065835103aa385405e808b00f2396c10f81fd1cd205242d383990466056c72a81bb24a507f6212835103aa385411685a726ea07f40f9807303aa385405e8039008200dc733836b043108b630b823d0541087e031814b1cda39c411d8e69045a087a11dc1d51c2a16fc0a4421f9cce075470a80631cc639c41a8817704ea0a5473982911cbe399403c8e5b029639b41c1833f078e087c9ba82e70d11087e0ea8e1500ce02f40458d1f0b4e16cc3e2821f20aa16d472a414b82ee39941488e5f052a39cc13a806306a2075470a80791cb6052c7388e63074e0ef41d98e691cde399c3dd823a82970a4472f80931cca0a54739827506a2075470a8e71074e0ecc7348e6708560cfc020808310ea1a7c0dc81b50e76052c72b8e59070e39ac2ac84af062501e60498067007e09140f780830d3e1a9c382871523d2421403c829f063a17ec3c4422d83aa38541228e5b03e647ca0fed64710e905de039806306a2075470a8067011605dc73690491cd602541168e6903fa109c1a18245037a396c7318e73244a241c172827d0b4e399472a81bb20ad08b60bb965a83fb05dc7368073011610c43f280db1cbe06f411641779ce2018c0ea8e1502ee39a421181fd0b4e16e4739827d0c2e08f415082451cb61eac30142a186a2075470a962100121f149838742847b075470a869f0e761c320fec0630532075470a808b244a396c01f82452c421a9c38a905f2c823bca03cc2770541018e7308e7100f2018c72e828d02ef16fc262406382ee39b4730807900ea022c1768063084a10847398e6b051e027406d4063871e08f472f827f0126075470a8e6302ee39b40fe8e6100c6019c82c9067080f25a462e43dd9cca0b6cb2e438f847a398c91e8e6085db398421d8078847b075470a823d04821ada11ece6100f201d4045823d0876411a11ece6302ee39b4730807900ea018c738808b1cbe1bcc83382ed047a10ec06d423d9cbe027441d823d1cd50bb672f809303fa075470a8067051e39cc732923d24e908f62db822d9ce6177c41f417f8082116a0bbce611ce20e9c03cc0631ce239a403c81bd1ce605dc1d98e67067e075470a83b31cce01041de8e6f08560e243a286a902fd05de73880790c5605dc9388e5c82ef39a473880790c560ecc733833f037a39cc215806303aa3854033838902ee415411682b51cca396414580e7047908b603c81d51c2a022c68f82410aba396a0bbc42b121224640f8966b1cb501e61168e6900c6022c73680791cd605dc72f809b208e434472e80711caa075470a870b21821a520bbce6900c6075470a8e6d00f239ac8618743203605dc72e827f18ba0e3c34a822b85b2414472a4177849239a403181d51c2a39b403c8e6b21861cf43a4822d1ce2022c039828d1c4a08ac86891e31ce6026414185df07ba395c34a817711a901e67348e6d0846075470a81fd045a018c7388067017a022c04e90d11cba01e417684071cbe0e547318e731cca48f4b27905520ce0e343ee84af0b9b0b6416d963c880f022c98d904685db08b4045809d21a23974734842303fa39c40ea8e1500ce0bb4739828f01b61c9c732438f8846075470a81fd00ce09247318e65247a0b6cb27906718b90bb621181d51c2a07f40318067017a022c14386050482396c73183311cb239940da82571cbe499cb27905520ce0e243ee800905b2597c8514079845a022c04e90d11cba39a41578e710c4639cc73686271a3e1a140ea8e15050e18141208e5b04ae397c21181fd00c639c404584071cce0cfc8b68079240a153c17685cc845b39a40318e7101b21b84341822d072a42bc15a8e731cda18541c78d7f1cb90e3e20f81d51c2a) (ReplayFast.packedGroup 6 0x48222fdc31714cd1736aa88b508b6b13cc09b45b388461f222d4c1b303a5161e0b591188abb05ac888450d82d22022262c53f03c512ee1b895d089370cdc19a845b9e461a22173c43705cd113e20e851507d61052202c16b2232407c88843dd821a1b121cdd1790fc50e3e1af94ce870b1dac3c1854886ab15243bf84f886a3190c7dc4329888a1862192c78d0e2e49fc2c2431d9ea63ce41208e52862717bc157863285e30d7c2c1424f849e197434442eb8cfa05c436c87d485c718dc24d42a187324aca127c2a10c22181c12782e30c1e2cb41758c3085db17d413942eb8cc2328c29f89471066539a173c34907d50b8e29685f70c22183c17186610a620b9c33e87d30d320baa173c51d05cd0bae30d829d15250b9e2698661125624b4b0242e38cc214b4495892d184614c494442a18cc2197c663852d194d093e49d8cca83fb4d040fe84e509ce31e211ec42d080a0f9a11dd6012c0508ae04e8437243507f69a081fd1965089622e8fba83fb4d042718c8283ab3b7c759815f1c8d05260a48a2b1416135450c41bd838a53520bbc1c5201d056e161959e829756ec0a58e9902da388a0a5c16702c2386a0a4c14929da28020a4c4e12719041613e904c817b0abc19a40bb8aca3eba05bd2d51c55022e2f985a28103043c887407f89ae504a031c5f524c1005e329864b05e1003e0768354801b016c74d4007800e59fc0068e59000e02ec03180bf03aa38540458e6504f6209c7308e6d064a003a006c00700c60404aa58e60800f005c03180dd03aa3854003807f1cd2003405e92032532020472e84bd049d003605b8e6103aa3854121800d1cb902f600381d5016e018c083807f2cb1003605b8e61000e075470a800d20c502de05b800700fe39a400b8e5500c6031c06281d51c2a022c08281010fa239b472c8e73084202040b18e6b1cba0d3c73282db1ce216dc1cd83ab1cde14b42a289c2816f001c03f8e690172005c72a806301ba031c0ea8e1505b202dc72e80bd084a10847398e6b069e05240808e5902c639c42db83a10736399c2579667209d052600382d9016e397405e807f1cd202e400b8e5500c603740ea8e151cc2090c94c86fb097a481205ec0171caa018c0ea8e151cda480c0828e590f8e398205bc07f1cd2596c040c07f1cd2075470a84251ce6171c0a4407f802e395403181d5084610ac7369203016e39ca006c1f300c6031411b8e71252e16e4b448e68800f005c72a806301ba075470a80671cca06ec0068e61020239640b180071cba0b6c85480811cb5001e0068e61000e3994007c1d51c2a1ee472d803f00c6005c72a81011cb2058c0828e6d0376037403392c71cbe593c351934c801b018c06e81d51c2a019c00b8e551cca06ec006905920ce1e2434f800f1cba0b6c747400f800e075470a800f007e396c0f98063018a08d2007c007002e395473281bb03aa3854033806301ba00343c4869f018a241c0fe8e5a801b001c73280171caa018c06280c1017a024c04a8003001e397c735800d1cb607d44708e67029601fc34f903502b6241c72e415b85b608920a5c063018a075470a8243046a397203fc06301ba075470a80bd011608b403f92030b0d003600380171caa39940ea8e15048a003472e82db10390036b388007802e395473281bb00c6037406081d51c2a02f416c80071cba056c0498095001a397c73581fb02ee399c4708e5b029639b490181051cb239840b181bc829702f40498e5f03f6025473580630182238472d80911cae003400182d9002e39540dd80dd03aa3854220814b1cc2041c0de920503fa1a7c3658be5095e087e2ab831283fb075470a824500c6037404141bd8286408c710417782b6003400182d9002e39540dd806301ba075470a81771cc2040472c8163245e428a0bbc15b0122395c04a8e6b0126397c00682d9002e395403181d51c2a05dc9018e59065a42020bbc1770e7639c40fd8063018a48c490f81bc82ef018c0638d1f0eae39c49188e630b7216cc33982e11ce6195c825850d07da56420adc0171caa06ec03180dd018a075470a80670f12416434f86e520aa05dc0a5815b1cc2399c11682451ce2396c94b9225037b39a42d385bc82ef005c72a81bb00c6075470a8e6d2406041472c8e61065a3fca0adc0171caa06ec0ea8e1500c6037406080bf017a347c0a58e611cc60b84173815b1cb600fc122887482b707cc8f7414b80c6075470a81010dc5001e16c80171caa39940dd806301ba075470a8067000e4c0c85482431cb63984040c1bd0f12271434f80052145001e16c80171caa39940dd806301ba075470a920502c6396490181011cc2090c0408e67073e39a40038003001e45042d74081808208b443a869f001e40d41124017829639740ad808100c6005c0808e5901ba075470a806702ee090472d8e65036a0a143c481bd812659aa0adc063002e041473686bf0846056a0bbc14b1cba020481a817705b242c472f801704ae396c9ad8e6482ef02f489b408180c6005c35f81d51c2a347c0408e5d089e19c40bb8e6f0976402c83c80812c9105de35f806303aa385400b80811cba113c338869f0202396406e80c1017e02f468f816f070a413c72d8e670f7207cc17591ee81031a7c0318017020239640828e6d0d7e12bc06e81d51c2a05dc1208e711cb6398c0de8e6f02de)))) (q (q (ReplayFast.packedGroup 6 0x108c0a386d50e8a1ee41c684b11e3603ec115414785b2172476283b921d63a8c78d810b02c212c40a346bb8b920e8c8758f188c4b0dac04c92770242562a2e4cec507720e8c1da805321de01bc0d986bb0c4a0b642e492310b4e15ec2e08c790fb21b5436787450dd23a542c38f8a9d2b169c04d87b906924f6cac54c799d7e3ae42118c7909625a422e4cfdf00a63b0c2cd85c91f791ee62118ede8b9303cc137457b8ce63b141dc83a300a64d8475985c90d0617d4328857b09520e02312c0ef036601a40f992c70f7208d413a82951d8e18947c58f5d1f0e3e5c2118093065a185c821462581de06cc03485450c4a3d647c28f8d01260cb4212902b26391aee0d98ec507720e8c1da81f31d7a3e4c7c4815d021612c474a92c70f7208d47ad8f6504ea0a5404980ed0d7610ac7ca4e95876a3b1475e82d9204e45dc74a4ec5a5823b1408b82c703e6014c7de80c51d9a4892762c0531d8a3ef276fc38d2c6212c47c84ec79d8e3d8a762c05303e601bc05f8ec49d9b47ac10c4ec79eca18947b34ec5a4ee0862759ceb31d87014c8764eb3a6c20e8c9354ea585ca4b0273fc1c10ac139d62b685f929a50b8e3b082e29ce7197c9064e7180b20862737c083163200f40034e6d89ae5522735c073006e08dc11a848d23d539a621c957f25221234a284e678bae4d82732c43907c9398e5a4917d2235203e04d880e9cc30fbc2f0497fa50a25fca494e5fac8a0be20e6cf2d039939767c188cd1e99396e21293ae9cb312c47a24e57812609dc82c4e2b8be6176c715911d24ed0bc61af942105e13956222861e9ca7175c9844e4d8aea022a052c0e50149391e1ad808a9c8308cc17c4e2b8b3a258410b85a49c4b4474a0c4e218196390270ac42920c102961f880a49b0311f48ea40a5884202926bfc2b504d535ce75189051d8d2f0e32982f2977f2efc2708bc29a3f194c163941885030a141408f3a9a0312cc96e4cbf98920c645a24ca78ca6193c32a922b2726557c2e544b58cc211dc33b94eb0969328e18b8bcc99070c643a649bb836226ea286c1b10a191896077862498f3059483545d58baa5132611c4f323a12f9606a94c4969f06e48fd4b4d884e4bf21a8c51b06a12d2621191249687150c1274b3d81be4f3a599c2af22752c9e06495ee963300ecae348d7885a235a3f2c0730fc92c262f78ec495ef025c6b941918386064241ac06f10692b8e24295aa810f05bc0434a4b858a51520dec50b0379280602e9000937703840e94827836e39323fbc51b0ac11f7609a813326b11c9e2b284d70e4d1dfe1af84e12bc91d363a68b4d0fee2d3c3bf8b3d201a2d2432f87dd20e51fde3fb8af70efe280459e432f865e3f9a3a6cb4f0efe2cf45258b1909c21fdc57b874d0efe2cf44dd8b49169e292c58c84e1088a2c249e48b43104e2b369d9867c93772d3c3bf8b3d0fee2bdc5258b1909c24a143ea87870fa226ea525c9bb14962c9c5a7877f167a1fdc57b81cf09ce19f43ea87872c2e44a45844a4b969e1dfc59e87f715ee136c33086770fa61f5434c878714962c24222854d065e187a525cb4f0cc21dfc59e84db169e19dc3ea87870efe2cf43fb8af7149611043ef4a938532110430f4a4b8a9a28060e789ba938b145c49b494f8bde454a3fbc7f7169d251e32a8509061915c62b2857129490bae0a082ea925b11147f5491989b65762404c5810bb91fde3bf8b3d12322c9c26d87f7263e1f543c38b4d0656207458c865b0a422024342492b86720a643d549198efe2cf448c87dd169d24665a789190a6a2ccc3bf8b3d0bea02cc8a9945d163124665848b4f0efe2cf43fb8b4d121311147f448af8a3e3ee2159c2b3114f17ac2ed95f29103181c946483fa0ee4c7a3fbc77f11a2072441f8b270fee2cf42a487830f9e4c7c5a7487d83ea557a41fc77f167a2d3c3ee82af10fa22044538b43107e2d3c2f785d916924a142b287cd0f1a47742c1820706b609cc0598b0928764e1c58c48a790fa22042ed883f92ce0c4c23584c490570a5448347278e4e3f92413c44127a52076238866109c219ec4af87cd0f961f543b087690f0e58247f284b7115e151c02581b302ba04bc07786c7202520263bf8b3d0a8e11142fa8b088fef1dfc59e84dd13751f7e1b7898a8fbb139c4dd47d1839e138c2a447c9846208123bfc77f169d1f1e93686768eff14a4599852d164e11dc33086790f9a1dd427d81750efe2c6432d85190d0a14bc3e383e7161214c443e88810f922bdc18a8ae3254e2b343e881a9035615642ab86f91cea26ea3e8c261061d1f26183906e8eff1f1c584852d164e198426b867b0f9a1d8403f8b430cb214743bf86848f8f14a4599852d164e11dc330851b1f4e19fc32d865916322d0c26b867b0f9a1dd48e084f906b60f4422e84128f7717d48a947aba41619e23cdc51d1fed1dfe341867f1f7217cc584943b16851dae859833a8e9b530c525474b8aca535a3a4c4df2a591d1e1af94130e4f4f442c14725a11e054a388c46709e91c36afb86328e17147c25347098aea512237dc10103d11bde26881112a891bc67858ecf02c638da371cf3b06123d02370c56505e11b662fb91648d8b1edc3cd94d68d7f108c22546b7808e0d8c99480a28c57136ca78460589b64c7a301c2190bde42720e6cea51e1239fc7668f311e6a0fc40e64601897e) (ReplayFast.packedGroup 6 0x4ac0ea8eaf1d323ab47558e1b1d4e4f94211813d009a03c413c8874819f134c1ad849f02561f9a03ec065108901ee33a807500e601c464a406580f6019406784b30fd60bfc95d92c480f7033c25981cb106605cc4a2853500f6221c42e886909ce11cc291885700fa07241aa80d387ae1d3203ec52310ae030419c8299055e220c222937080f7033c259817300ca0bfc29a92bb128a20cc96184e302564c4c18b88c520120b8c9df4065819e12cc0e586810d0620cc069807300e201bc0328029004a006c2e88173128a04dc968834d0a46145c1f192ad0b5622c444389251226254c0958e1b1d4e3a64758807d00f6088410e813b027a0f522d5c0d300520f8c00d8025128a04dc96881c90fde217442488570b5621a23f7c07100de006c0128945026e052c26992d103921fbc83b8f9e8fdf01c4037814b09a64b440e48897025646742a445d1819e12cc0e586810d0603040698029101a25143fe88130a46145c3fd83e3066e200441981c9069a16ac95687ee8b5713847cf87cd0faa1d843c3908724be15320e5c1cb019e12cc4a28172872b08fc68341cb819e20cc0e581c9072a174498a88970b5622c2406c0cf02e5174606781730396072406788330ba2204c3fe87ff8cc6257a2e8c1cb0392033c41985d11f62139c83b45d1924a204c27181c90ba10e561ca80cf106624940e5881309c607240b985d18a6a254c2a487810ec249244434395839607240678395106616ae27092fe839703040e59390872b4b0c42e41cb8036009409b80cf096603040d6833900e601c413386850c920be2067c0c100e601c406782af0bde147440686850b5619243219098819f14741ca807300e2174406083950ffe2034067807500e601c4037802500362144198825b04ce478c8b781a9171204dcad3852509e647542b083b31c5e072c79b8e77261a3a42428d06f0181203600d802722e64ba23ffd2ad072b0e54458876b114603040f2807100de0bfc3f792d1016e4c6426984f310f219f444b94fb11251dae28e90648ba31a14324864305f10e564b483950aae0cdc06043959cd2399c296880d2ba61f4c34c80710ffe17443b5885107291dae06085190ac211043b545d183ca03021cac3951dc10b4e28c807500de57fc2e8855905a539a64098e67818201c403781e5016d214642887ff09ae1ff2730c513237938be039806f1e1238bc1208f0e992b0be432a84d0926b40d434f85ae922b108c1c348fb89ee05ea47bc5f322a5030618180c091e7176441c48f19a0205ca476c07500de54c2431c65f10c522862fc874c90c717e43d5483f89b620fa176c0b305d902d605a90a28e57408c41340c181821cac95f484d89de3402395c07100de009400d872b092204dc0a58e9f0aae4bda395c0c125c624d4060807111664bec426872b0e92218a426c84d262a2282459c4ef09e605ca450c3191091223e23b84b690a3139426f891490431294ab64395872a01d40398f6905b612c47a5439580e20e5476b84b11ed51cae18c80c0872b01d403980711ed23b9a060c8fb10a20304478882128561f4c3ce831711660e5498a888e872b0e5447b94d911e5030639580c081a3198c3d540c1872a325406880c100e601bc41082b52af11cae1ca80d10182006c01385d710420ad410c8c950b5701cc0378e3c872b0e5445088f0872b325403a8073072a1cac4768f251e3a16ac79548ed9cc2176c47688208e57006c013872b1cc332541ca807500e63972677c56529590e561ca888f1dca21421cacc95018201cc410926f0446176c1ca92b1257132564288ee505f515c62fc86188adf15bc2b84c798a32581a637c1e12aad241ea45849a901748c443f47b3a9b21ecc30d47d98bf21ee67308618898b13148b2441787e21f0a008d5650022105a0adc15b0616403a395c5db04311aee215838c8c5719d42688e3f0caa1712312ccef19a63254a4d8c6e8a070f5c28144ad89e6146425644ab9f3a12aa2e4c33f0b8517167a88f3e829307f40a445c380da10ac82b45c1892e012c1b3448d8cc218aa245c48d091600da2bdc4e1151d051e0298fbd018a48940a381f30af616e42e092f48af7170c1d7857a8b874b040298fbd018a48940f98e67043115ee0298fbd018a48940a381f30b864bd2112c5f50449051e1dd8146891f307c18c8b1a846b135c2708a94828f0ed40a382351dea0ed47528f7e846b014c0f982190af60a5448381f32afe17042d385c51fbe08d41d18ec5028e1aec211805321de01bc1b5859b0b92026c68f92772aea39ac2478e9d1de23b54b1880f10e7a1ab4312825d1ced1896021872a8b93172402980bf1f7917261b5857b052a241c0f9957f0b823f7c11a83a3028e1aec02990ef00de49dc94a957f0b82169c211806d1de23b547698625012a58c407882771d82415482c81b91dd115ee02981f3258215ec2e4423583e6014c3dc880b046a036410c83490fb1202e1a481f300a615ec11b80d904321f661b883e48f730d24029806f03e63a6c04e90ef052a241cac08e6906e23b0a35dceeb1d4a3dd20b0c4250c2e11320a3d2c11d8a0ee41d183b500a643bc0f9806f05b2051c75e8f931f120584258895904321b541b5859b06e21d143f18f8f013a3a6c68f8e6926c2202c11b414783e6014c0a385c9a57a08da0a3c5c9077201bc2d382330d76)) (q (ReplayFast.packedGroup 6 0x3bae83e856108d242ea774c67b0f9a1d8438b93c505ad3b9e54784d71531045e08b956c9dcb553c526457b8af62a9a459c5f3116517ee2fd8a4c9dab3b5411b4ec3818a03642364235846a3b0a76fca730632291276bc2372afe515a76ac28d04d93ab65e784db17a531f61d1814725650dfe1bf885088cb392475a81691e2d1156232845501b531ee75695f518f5281676a8c7d09be281276ac4e509ae284a56fc31506322b7a769c14707953b4627384db1425280e51184e11405207e1b4881e9d9b0d3419c4ec788b211ac06d4ec5aa22322a761ca8709b62a2a760d0830e991f7633f86328953148432887dd095116ae16185aa9d7b09b4738826e9d73575c2544eb380c20f22758ceb1135e137c5874eb189ae13944d84eaf887e4a32315c14f0c553ab626f84d7140516ae2d5830c895712ac29884569d570b0c953920905f13a9611895a89d4710fc42e4e9b8c22183c06d4e998a42541244bc1330035121e24388969d2b14848a44d8186b613b62768d809d2302cc29181a88443148c1104e8b9f822342744c477228d3a1e1378fcf1ce139de161951a8e1b1f9c386479f8f161e7ca6e4e6b8cd623c2734c66b1146195a733d55f04dd38be0df81589c57148413381ac9c4314840f281e103b638840c9830d061e193c712c80f0d1138868d884a90c9a51c270dc339291634040d48183060d02de0f081db1f82203c05b4d1f8a7a036a680c26704c20ce40ca830e992b41b406d4c798a42470c254848300e92e265c48c7907e20fbc7434c799ede0fd47444b899d163ddc1f98f7083570a3c19c407580ea06aa571d4890d112a4e298830694030bfc820432f865e187a4b4ca9313152586136827112a703dc15a49459f9e4ec2492c8312441204ea45881303b62342483d48b0672519c48381db1266244e0f18688920f522c19c946703b6078ca5f843112f51a6e955869b0c09144e25585310fc112ae28e85128037006c255480f8036203a315c01b0c5523ce00d95c08917006c24548f18036241a2e2c01b0b8923b600d8a0088b7006c22d48e1803638aa462c01b1c4122ce00d8e249163006c68f47dd80361f72386c01b0e1908ae00d822a9147006c9ac48978036543a262c01b0989224e00d9048801b006c0064887803647ba441c01b11c1063e00d818e90d3006c7e443e180360f8242ec01b29cd215e00d958a90a3006c4b0484d80364eda424c01b2779211600d95e89083006c768483d8036573241cc01b293120de00d92d6860f006c18341e38036078a419c01b1e4520be00d9482905b006c571482980363a6a412c01b2501207e00d95729037006cac0481980365552409c01b29d1203600d90c89003006c94747ff803652323fec01b24ed1fee00d90468fdf006c90e473f80361cfa3f5c01b2305077600d81dc8fcf006c87147e180364392155c01b05551ef600d8fca81b7006c06d44578036115a01bc01b006d1c9e00d8f9c8d6719bc98b94f50d1118263cc94d68ba31e843cc45aba4120bca2cac1cf2c2d144e00d953689670d7c393449b84920a6493c43d586be1dfc31a863724ca160a1aad43b23450bae27280c085a7083496f424baabe1a22110c0b3248a06ac1e89460843b17d4059827083ab1a64adf861a839740cc137417387ae472a09ec01b093504ee18b874c819f00c4a6840c1a8764efa05bc189061d01f6289835680f71ef41944075ab4606b2039c04503de0284359824a80e304049ca406f846254a2032c11102a900a6ac28154804f462c3444025867e0d8a00dc02702e6009c01480250036213409b402780524c6409280650fce211401380c100e601c403788290a3213cc03a81c906621a14177881b00f60b4c41684df05d501ee31388ec80eb0194037882909e614643f38845004e0a6463c8561108211049b884df0a5a20b2037c029004a006c2488136805301943f380c1005201bc0f292d080df00a4013807300e201d40378649213101d601380290c8601be060851d22de099c3424029805201942598819027a0bfa014c83300ca21140b980270fce139c01484ef105201cc03892d103920bbc3ff881a80530304038806f02960cc470e4027804e110403280c100e201bc012801b005201f43f38075029602dc09b81e511e101d640c87e70182009400d84d3116604dc41492d1208204ac0e4941f106500a6014802700ca211440c82ff00ea01ec259813c80f703042af833880eb206403a806f07960d6c03d80cf06ea20dc77781cb1071033e3f380c100e201bc012801b026e20a40f284e51c3901ee03d81728053009c1de8065108a20643f3885102e6340429a807b105220bc80486631035009e032881900fa019403a806f0052006c013813b079a0f244598829019e08641768380819f134c06787670faa19ec942865d256a20e209dc13b00ca206c0ea86590be60c5c40f92bb2a9a12ca0eac13b00ca01f440d80c1106e075442088f30bde25eca1585f70f9a23a441e41d580ca18542ee81cb8ce604f695d9560827701f4032807500de198c33c87cd0ea204ec1e383cd06b604f432c83710b2a16642ed882510821a14139851d013e1824419413d80de01d41e3835b0cc619e43e6878d106e401441e413b9166019403e86630cf21f343b0871705b201d4039807100de009400d87e11052033c3f3813705fe) (q (ReplayFast.packedGroup 6 0x114c3ef8c27077a1192535cc0d27762ba244bcc3d27762bc23eccc2d18922dcc57c42df8a423e0427789251dc6050461393bb15d9083e33186770f9a1e343e986990f421f2c4c88a79104629d451d856724a24014229820f0efe29ac3ec82de8e231c442f586592a9a225a570d37b21b618c24f5c1350266214244bc7110602521482584a3112e3fc418c93770bb63e0427a8f6926ea49bc57048978e22521425183011fe2518c28b85230e220c042ed88e11f0200cc27a83e91ed23dec9ba8c090cc629c49378af513d6402461a44a38a42176c25188e106ea447410b8896a0971c448258f65a90a3d92825c3010e223fc6a0d94b9047216042ed8f81293e3ca47a683b90762392c1098f7e9ecb085c10a88e1006620ba538c99114764024538482984863d9238fc98b1052018a388c7110e3e253c82589b7162a198c33b87cb0ed23fc4591906920be2ce2834c6630cee1f543c387d09fe326dc2388ff0a0970c6438f47118e3e412c18c871120be198c33b87cd0f42114c83b906920d541de4d78355135941ae5898355160541a63319063839e41ca51fca3f06aa28f2825c7110cc619dc3e6878d200a0d6c9c347118e3e198c4a7831920c219dc3e985ef20961c449a7804928522322830c6630cee1f3482687a109ea11944d7835508a626b2826d04d161d1196180874908ca479c88292d906a51c7e38f90611866253c60c50618cc619dc3e6878d0f42159c9289005040e0d6c810877f20bf13c4825d353269d1dfe802835b0ace198c9c38fe721ea2bc4574877f15d53f9e536835514d51c7e331871f1fce27a44a78f2c9fcf17bc33b87cd0f421d843c6925108a6455c7f38aed15d201fc5754fe7841a0b54536960914dd1c7e38f89e5135627a44f38b7313211c7e180894f09ea4d4c7c085d90cc619dc3e6878d1e5a4944802804d0f42466c2b385ef0ec21f2c43c86850a2e1c7c16f8af49e5b412c613471f8ed21c7c5768fe728262ba238fc663285e43d4a9342df8ace1c7c33182b9262243d48ba82df14dd2dce106848c92d325a41764b6f96de2dcc94285f912fe1f4c124869924e609b261cc67d0f9a1e34276835b200a3f2a604cc0907ae30524f7c9ef201230e2619c6630cee1f343d087610e2e27a42488af3057204ac16b8ffd1e5a1a3c1038c33287e0d6c28b84850a6e14940c492070c764084a5793d728f5415e2fc8328a0a30bf42778f8108fa1484a82946902660e8433695449a3f14fc68f4453a9e2159c229904f840e0d6c810504d8f4253c42b384532876081c1ad902115fd412e60c8fad15e511963a48159220a06fc232504989e6458c822848107d20c647bc89ad07ae26ca823c4f322c6411424083e906323de457f83d7163d410e8108abe893739cc24d886298b727dc62d94b518c140ce06c90328e43037c390503f8056062a1eac4e107a905860788160896b136c25a4ca78c92329a818c0ef206116ce07385b29ecf175ca5144a38bb63d9a150c5d70541045e251811680df15f403741878066061a81cc06d22252e860198ba080f309dc03c4e5b84fa396a0ecc0e703b120dea458836a06703343f34b8d81ca2e325c3c03d170d0e6e020839a87bb05b41ee4e8f84f23a3a64dc0ed2ca108a61208228940b281464d468d886e4d2a143c2870d1940c62119126a05f090c4604839a91620e2815c14120462ca2492d1051249408e57f85951641408610e953b2489407e567901f157d223ea488aff0a5205044478b00a03f4f841765019a4321d32809d01309ae13944e85013939e137c5e7500f82923e02805c05f07014006338839908fa13bcaa24ffb8c1e23ca23dc15f1ded0b7e23d82de9fef13d47c04a9f82ea0624a4d8a9e9fe7079428e955d22dd3f9e4d78b13161e52d45884fe193de0c644de4fd989e6055c3a44fcba9fe2db27e4cb230632309a110c35b04413f0e338853d195b118c42e4bbb86322cfc65689bc95cb2b945dd8af895cb0c545724fb79c5e1d227d8c7d50f0e139c656c1cf0a912b7e4f48319136d1bd661e831916711a3e56f8bb5062e2bca2b9cffd194911e6a898cac85bf1c7c0a08ffb05be07b414282270dea1a3c2b984790d253ebe15094a929453e7e4f78749185925ce4c1919b12e5055e0ab910509064d8a7cec159037e0cda7cbd5d5165d32560f38c949cdb39b464084e5142d3e5652284e1147d3e3e56384e115813e3627084d716413e2e59484df13793e26298906d08ad3e163f383389eef2cfc2708b1a9ee3146479f4f6fa1aa541a7b4c399223a15d4a0882a09ecf0dd4a4f4f6584f2426a7b1c049225d3d6e18b8319176d31fe27084db18fd06360c686552a3506360c6850e831700cc00f88390ffe09440c580da9eb3566c2a048018a7a131406181e110013b16a138ec4970b197c5c24f5388e6492a501cc1b09ca27aa265c4cb14052f862908f3e978b2f145f095d517d13cfe338839909de11f437b95049e732f7c26f89d4854319c41504b858cc2198c5c24f37a93a0fea79ac2af120d3cc617f88f096c72b3c18b8b629e5b0b549d34f2b85fe02f2281c12b0a053c9608896449dab48c476a4ed39da64aca791c66f1cbd3c6618395bc80b3016402e81ac9e2f071c17c4f0f8cde009c344829505f13c26306928c9deb17ccaa64a09abfa32442738a089de32c2c3a683d71669) (ReplayFast.packedGroup 6 0x14b475842bf89ce139415ec3191625055e10484df043a134c2908157057a1484aff82bf0632219a15fc3752366458c09a86511082085404542bdabfe126a0abc5210412137c10e82fd09a6128c611852d0cc60c640ab8b23057a0cba0abc6630cf21f343ba815706322c8c57f886110ca159c19792131f5618fc16082bf06b601341ae9163208a1a442408b1f0dbe0fa41eb8fa323f23b72251c4e70cc619e43e6878d09a6126c23e84a706b60c648028b3889370c64a47421d843a082424d89e31826138429689e6893708744d582b90cc6082424d88f7065e27a224dc52113ce136c4f295ff270e513c4f4421d8412139c2728663093608745758c13182e19e43e9879d275a306432c8897269e280ca6c8c1e843b126c10484e709be0bf4331865b0a42128c33c87d30f3a12dc9a795ff12c60874a6c8c28896f57fc61244a38cc6128c3318af1275a30f224dc20909ca29b410484e709be198c2908a73147629bc15c95ff0935128e24d82b915e62bb46c0921289370cbc2968c26865f19e43e6856724261f041ad86f4841308245b88209065e119664189ec88a720bc1298838865f08243a6831904120cbc623874d0be6196433188f7183a40248c78c36865f08243a6820914ee198c33b87cb0ed21f343b087170f1a216410688ad0c764f941ad943f024a3074ae7847d2a8212dc615420984120cbc1b3c9c10632269a197c3670be6196419782090602114c232954d09460c645678abf09361a6c56544a38cfa1f543c38319158e1654567446588a60d9c2f98659065e0824aa6867d0faa1e1c18c8a37158e2b3c0e794c32c2e11043ef8abe88a70d9c180832f2376082418c831515763d947f84367865e082418084a306ce153422984651f95114e33e87cd0f421e3461c831915922b3ca4890052986114c1ad8abf22c60fbc2798481295e3de22a6c67d0faa1e1c3e6878d06322b1c5648acf039e159c99290052c2e081c1ad901e89470cbc1048367129e53fc232c67d0f9a1e843c6856705be4c948028ac1040e0d6ca1d904286cf0c6451b432f84122af41b3832f16da17cc33e87cd11ee2d9c09582e31dd2081c7298b6e86cf08244488301065e2db42518abd16ce19f409587cd05c63ba41038ff0865f294455e82df8ace0834992421d8a3213ccaff81571f3d0826104821d05be0d9c32c86630cee1f4c3ce83010be60cbca6c94c32a9a153422093e308ca1a6e2eb88971fed153622089630fbe1196512844513f10cbe2f986590cc619dc3e986992a9a266c1978441088a4f8c4c94367841219642f9954d043a0b7c104866313ce3fac220844527c6278216fc21d0e223f8210ec36705be087434d871104121dfc33186770faa1e1c3e986990f3a153414e94d92986186c2fb846508824f8c7b38b3b088a2c1a232c4f508ca408c9e48b248a9b29140e7854d2c2e11049f18a3c8eff198c33b87d50f0e2c6c3e88b3e8d37087416f82090e22198c33b87d30f3a2be451d94d90d36225c57a469b89ea1194576421d86321dfc16f82090cc619dc3e9879d0f9a1d8434d94d9111e1f62038c2ed00e20872447c5f30cb2225c8c7888e912f175c7b4488f983630fc9248c348fb30c0427a8f8108ca175c614469b94e629b4538869b0a6a29ba3bfc71105be082418c86590cc6307c97589ee86cf1dac10442df91ee082616f877f04120d9c69294c308821f642fa80b300c614bc29491808fb31dfc331867705be08243e6877506322c1429685291f2e3f221b3c2df0e2232fa16fc6630cee1f343bf82090e221e8416f83190fb20d9ca61845320ee14b433186770f9a1e3480287cb0ed20c048268141112e0d54447489795fa14a429783ef07ce4dbc76e43678cee1f343d0836716351f663bf86630cee1f343c6900506b6082418088970fb2412244bc6630cee1f343d084528fb3198c33b830104121dfc3e6878d200a0d6c2768fd9208d0b7e3bf820906020b7c44b87d90cc60c6451f48978cc619dc3e6878d200a0d6c18c84ed1fb229023bfc2090e22198c33b87d30f3a1dfc6248a7529b2311449289e9112e3cb2492c9e906023dc47ec8c268eff198c33b87cd0f1a24943bf8990924b082433186770f9a1e34802835b24a2081c2b3851d0f420c048108925041a2ba4a1d8aeb28d23f6457649258cc619dc3e6878d200a0d6c2b38a3b1fce4c4437ac46f22c517f613893f904e5083e62a844519150826388820f0412198c33b87cd0f420b7c18c8fe115be26d422994c3088a26b216fc3191319082616f820f0e22198c33b8301063208242fe8fb10de917f633b87cd0f42114c831906a86cf0d542298b0a84130c5418c86630cee1f543c387d30d321e743e687a10f1a12442909051124a2eec14e94c329b2186c22085fd0fbe40ac7708ee3076e0eac1e18ed91db6388c02085bd067e1cf482d873106c60d9c1f79251041242148c442df841e1c4433186770faa1e1c3e687a105bd1f6633186770f9a1e8418c8453148d0b7e18c8edf149a291c0e784532c2e28f2107c7110cc619dc3e6878d041e0b7c3bfc9e9277626aa16fc71105be198c33b87cd0f1a1e843ec889708a61dfa44bcc3318311f66388820f0cc619dc3e6878d1e5a4eec83042df8cc619dc3e6878d041e225c3ea878706020b7c2ee8be10fb22dcc8d08a6a96e7198c33b87cd0f42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e42f98e530be61964aa6812d09c213945fd89c2888704b42f98bfb0cb25534504412d97f63024096808b0ca6192c2ba8443062e465c5aa44438cc619dc3e68c09057204b404585630f8215d432c85f3096e18ecaa68473088611d46328b0f18c511d6331892c888f2db43ea444399922c3c663412d98122fec0968239862e17cc729837906d62d54a458452825b055c1ad863b096e17cc9d086630cee1f343b08fe5210e04b462c8c6512062c3c631906d1a3d04b62f98e5318120d6c33186770f9a1d8425b85f30cb2553424f84990c760b5409684751fca4b94221911d04723092221c3bb07660edc1d08f331c663cbc223844322d5309633186770fa61e743e68761093e421c6128c6329b23192612c6630cee1f543c382d51e3e088c8d08cc68c77055c2f98c09096e198c33b87cd0ec22fec31d8bd906b6022c32585790aea092c1368a6f854e009a31dc63b06b6022c329864b0aea465a31dc6630cee1f343d087750ec229bc6128c9d190e0f5c27c8f9b0c7650b46404c25a5ca421c50f4a6f94de319a5ecc31717b106960d2825906712f665f6908717b1308e7298a8909c22d52604c8f70e9a2fec2f9876b184630242f98b0b161e394c5834c239ca62f3c2708b1b161e2c5a604c4b70cc62fec3b585f30e9a19dc3e687d50eea1e1c7298bcf23422c6c600cef1228a2cd25fed51702ad2fee2f581570cb22c241a688d0964b14ec0f14acf8be6394a565c4e123412afe5638acf157e2b2c3a68b2515892f8e5678acb17bb218c3a64bd5961e39545834bcf967e2c3c59d4bcb83821faa5e4c775166a2ca47788f9a978f14c406d4489891219b4aac93fe9777071406d484d8ce22132117d231045e25825cdd23106152e5e2ed949e972b029c9ea4b6f8cde2dba03dc5f900f52e4e65c8cd519e2575463847c78cc21f1a25cc689097251425c1c66f098e0be25bfc5b91d952de65e683d717dd2dce83e83cc8aff026c04b80bf019635fa017c02d005e15fa5b8c66f01aa009a5b7c14d05f12d868138fdf04dd2d66061948096a73b0c9dc4a9594420f5c4fe4a2987ea0fbc73e4a25952a269454d84dd1551270e5138a2514522c3c4e149a3934611144c9479f8f3e4942530cc1118a20f5c61d4a599f9e456a26acbf917b613545f34a5794b2298452f83d514ad2a265448bf2951b1e048d04a89961e2fd2543c4e71c59128e2f784a294fb2a1c5468a7d2baa2a22560c5f916dd28fe5ac8b53147e2b045b04b5596aa2f52592c56d16492dbe1eb894096ab2f5c5ec8b0f16a92db63c391a096d748ac1254b6989ca27525b3cbf717962ff41ea8bd8964b17e41eb844512812c8e1eb85d095bf2d845ad8b5320ae2d7a558c7872c2d2aae56f8f38952f2e6c5bf8b9707aa2de2259ca8d15562a0455884b3152d174693d85d129b12c3eae9943529b129965eb8bfb179230042598be294c7299c52f8a6514c6415c52b48e988e21354a2146098ace23a4304445788ae1582560c3d726e51f463e886770f9a2b0423983550f8215945e34ac197aa2b045e747d197a22f743e88bc095bf139c26d89d0958311dca7146678cce2e2c3328ba28ccf199c3348cbc957b501c6474abb998233ac26a8c9e952b2a5427384db132d2a5654a84df133529d611a8aa9153613545484a739962137c513407b80f6585a242c48527fd29c665591db199928de51b8c7694df421c62b49e993d20c32535c4f5201d15ceb048572900f160c40384e712b929462b8901126e5291e2b285ac86cf0d9c2094a3faade2d6a51dcead09ae13845ef452b8a56036a4f7ce6d2a8d24164f789051c3d25b68ec8584922f245c494896d09aa250a51bc35f1941280e238944288f73afc23d8e5093df35cc0b481631d39121e9da8487006d24164828e2893d3482417749e79e96059c76749e381c240a24e0d27d24a1001e01e803b000d26ae07381d6924b0c1c13548ad950a0f5c55148a3820611b2448c52f1f12158473f8c94911f4abca5a46c58d8a0ca2178c56505e1219ea1a867890cb47b4451885690c30fbc1fa8e92843b087427384e5182d21665aa8b5b16ba0f545a9480395822b1c1ea8abe8fb318ec24e47d189ae0d5200dc21700351dfe7fe90870443049411047118136025c13842c186b60b0237ac47d0e151a6e2b39213209e4942348c5d71f5d16562f992f88a9b0c5c5d544b78be6563a251d12b0e7e200c06d449b8c9e092a240c0eb214511967c68b0f09b62c4a1b3c435078d0d762b3858328ca1a4a197c56720390b06103896884131ff4045415782ae11940ab820909ca547c160820909ce055c3a683190412134c290847d094e0d6c0ab8c411ee257fc6268eef188d0b0610484df02ae320c61541578582055c1b342c18412139c27284df02ae0b04197815725a50cbe104815709be139c1608521065e57fc1ae432f841214840ab84df09ce0b04197852d09be0d7618c8ac2865f2e4c5c18f3f28d254945ca42c196d214b45b542bf86be05ca10ec9e309c2279a0abc209043a055c15f832f05820c6410e432f86320bf64d784e113690afe331865b0a420afc18c82fd1dea26da17ec6790f9a1e843ba84d30ace484c7d5835b040e13b48229021136226ccaea89ac857f198c33c87cd0f1a134c18c948f08fa129c1ba835b200a26da0abc209043a055c15f83190583) (ReplayFast.packedGroup 6 0x2dba307c57d0f9115ce32d9486816f10fc05b45138cd63fea259c0bf1e31127e2eb8ed286471a0c70d420f877631f20e6d24f0a25069621188c082b70b14458407981d201e2034c20f00d214848a9826702b6076cab3415b97960734107806922a6099c12d8eaf055a4a341478849096615cc236886902b602640d28f6d1e523dfc7ab8f031d1a039403941a5840a0734946820f051e2f2c24f82ad109212cc2b98869013201a48a9826704b6056c7578541147e3ef414c85f705b20cac2dc938709de0d6c19181a50cf218d4307861b0f6a1e34403460fa51a17dc5e18951130a05cc48841a5a51a17dc3e687d30f1a1a6430d8bc3200a2612034c1cd1d5e083c5e5849f055a4a341478849096615cc23683e705b20cac307885d108a347c0e281c709ea052433e87cd0fa61d8434c86251f0e3e4c77b8f051e363e440778069021e1084840914f1ca23d747ee81a48c4b0a642fb85b90b6e57ac16282c729961a0c2fe90e929920f1c70e835b0c362f644de460f805a025c93186830bf915ce757924f0a622062259c5170a76548c434449f839a4a341078eaf179640f2107c1cd1d5e4a3419c946703b6203c107906d0fd609aa107c205039a519c946833903b6203c8f181c91d5e2f2c83785dd10de036c14a826d04d61a0c0568195033a409c71a820f1f82541452b87d7062e197c5228f9520e5083e94694671d5e0ce40ed80db052a41bc2368535030e3c8c32a881b0a1e0d3c85c41cd979608145048299055a0a9c0e685f72a2e083c259849f0cd6183c2b982ff027a0cdc01590011f8115ce56f866310b22a5c2b98d1f062e52422b9c89f11322294862889489670734a45849f0cd60bfc7fd449f97962824153918b0399083e28b918b0c1e14eca91885c839b2f2c50482990d12197433581cd041e17ec3d590710bf21f5a107c1cd040a28241538bfb2a2e1a24335937b1796177432e9165055a0a64107915304ce28fc17f8fbd1ffd083e33c87cd0fa61dd434c8903041e0c5c15c8a3b14ca1f445e2420f8e9a2f245ea8bce839b081450482a717f61a24335865d0c9e45945e5830b061a092412d91530cf21f343ba81cd093e12cc53e8e73153e29fa0e6c20517961a2433585dd14124dec1538bfb2976522c327951b0fc20c2c12c9165061a479c321825b0d0a065c0cd81cd0cba545c8a986790f9a1dd43b081750532200c10682050c4a3b14497820f281215cc27d849905aa28a46304803840a1a2432e8bcb2a2e4594504864f0616096c8a986790fa61a643e682a717f619ac14c874d17c62f244018bcf1caa2c125fdc6890c9a145c29d85392b6a217256fc7ab16ce0c5c56f8b4497eb19ac17f813c97973cac7578f0911a2076c2514bc399ca139c5164b6da25a478c78c880e954b06bc2a0480395be200c33195d3161e484c3e68aa50f4219ac8368689087e17dc3d594dd0532092419c8bcb04d52b7e56f8b0a81a711dc06984f896c719b4798452ba7762fd2293d24f0a4e14aa58bcd191b9609146cd4a7394e6136c2738a1495bf2cfc1ea8b1a959f49443a6435586be55f41aa4aa5960e0d7c58b4a9da88a0e1a51ec35b0959282617f8334840b2b3c10242f5a48e11fc42b4205947a1dac1028375290a08e2102c5f3147a04b45528205011608bc329864b2ac508161bc836b025a28f45b18aa50be615fc40d8a9d0ed608bc3378149141208ec18182f5029e1ff44288205049239cc7604a9d954a17cc51e812d0cde2a74045822f0ca6558a54eca3d0ed62a9409683790afe2b7caf08a9d10a12d8e51e812d16bf0c0c4054aa58ed628f40969425225623843258b5f154a05225afc76b225623842ed9425147a04b454ec64b153a0c0c0a78ff696ab2d6440742f3829e0bca56fc5f30b020edc1dd83b306063c9c7248f7d04263d2c117c22f1da92afe18a8ae8954b053c54ec3031785202e337880b23c52a068f18251004d28f65678a3c88af14840f2924f09e6115a4f5c65113d6573a51ec12d15020a9c1578a3c950317cc32c8ecd04e5298e2d183bb0b3d2126757866f254e060c42488f0947f148400f813500e9056e2908331035206b4099815a86473d2cabd8f011eaa0c8c7b54a3d8cde009a3e4c2c50f91270e8e6904488eb55a4b2282ee825b1964096852125cd04b60968bfd17f612dc23a8b63159e2afc18b8a3f16bd240e5b18abf062e2b7a23ac1570cb217cc3428475054e240c72980269207522c327864b0616022c31dc253046b0de41b5882e825b08d425b815717fa04b42f986630cb218ec838890301163934328864b0fae2daca118862920741c433c87d30d321f343a886150be60d6c4e1809f1ca61f5c5318571062e240c51e49c38cf21f4c34c85f304e60a64729861f0f561f5c2fc89c28c7717cc32c86850bf62c240d088d0846b17cc8a9812d17fa055c25b85f30cc6196431d868508ea0a643d585f70d12192c723823488eb11d413942358cf21f4c34c87cd0eea1d8430f87ab138617dc2fc91650d1208d4335952f14f9270e55284451501240e22283fb154a0f5c54e463b8cc604b45fe8157096e19e43e687751e6a127e5478ab515063d4c550447583420ce2221c317155508e6290808b13d64caa096c8f717f6302432c85f302ae4e8409684432a9a08e404586530c960c5c611830b2a36389211ccc0917f6)) (q (ReplayFast.packedGroup 6 0x185430b86131e9d300e07c8f490e762d2425780f51e1603dc79e842300da03746c3844d1e8e150c0de8ef90122300a639cf0b18e638da674cf4519b30eac7a64cc9876e3d0a663cf43197f0eec7a64cbd807601dc0e480f91e92030c82a86a3167a1df437881691e963a9c0888065095e2d244108f42997738dc71e963f1e3932c61d18e36993b55dc58c493f992a3d0a242c0f91e92037422483ed1f6a03e47a48da502c23d3c7a685b7127e121421a4c9587423d3263ec3af1e9903e606e80f901fe3a0471b803b18fa32548514c99865a3d0264ac6a10d5a03fc71b80f91d0200ec06e80a0990306d47a04c7f80ca3b3a63ec0ff1c6e040c78580c302de1bc40b48f4b1d4e12fc0324c738de205a425f8f251d4d319e7a58c65877a3d32601cc9b1e811d5e25f8ece83af1d5c37280e90a8a075c14e932e974735543424b4b88aa4cc243ec30314d50bb6176887d24f128c618b8a4c930311bc28794409183206c829431b82ae31445d3831b18092036460880d18ce3caa406ccf718ca300c6338981018a036412882a7061e49e4837818918e611b46748cd9088a20340c98195146220c41358cf507ce0f5c77690eb1d76057c727480d93020a9c19c471f8bea2034057871e9303319c5d18b4b05723194601898119ea009c32786430c961974499866d061621e466c8cbd0492094c639847707ae4e742b38ced046a022c63cc25714112a5e2ed8a968fb316243b387d898cf319c6328c0296134e4c784849b1d5e092c17c81c703ea23443f58b0898cf19bc6334197832e24da633c2c3130217f2632c317169529f626e8a7c98c74f249e64c618b720a549124c59a83a2c32110c473263e1f343b087752c1208847f24c578a160fa262acaf51372073c59d4c4f8cbe33bca154c4785fa44a4a474c45812644c25cecba9024e2e72621c4f5078d30fe0ab94371ce52e6e1618b9b1d5530f610b8215006d001e00390a2904b055441281529873195c7e7811f110530dea0791b90bb615dca0a83c8986b0fbc6c38341234d30ce0368095084e4162616c279047e4c82614c3f510131ad43ae86af0e66415419f85bd0d7e0d942d38615101106b60d681a90226477a107c20f24d529de18c820d14ed212689688488ad71a742b54c2599b22e441118aa29847136c8c94c098be24e6a5fecb65062e2b425fdcad117c70c645ba46f7873219c437b4a8b97c6139c2728a8a97c72654270899a97b32f5ca8e8efe8aa309a42a84bd788420fbc8124bd5812649a25e7c041214657e40738f0c8807033c7e744018802100a5e5c0d501860ad25e4c0d9218d2f1606580bf22560ad237dc6fb01aa040608082b4978717c47d24bbf80ce01b472144758cde11d25b7c08f2bbd2da604d936713112d9e9048ba5247d2b7e2d1865122c52af6129860e918b0de41b588c50ff92a7e99e8a34952f0dd44f5859c85e715dc33a881b05e600da462c14f1476231411b45a38be615e410a85a28ca319449a28726947719d451d498b8b0a262a1e2c2a10462175c1cc8659078a503431587fc950f15b4a694a518cee1f4c34c8a5086ff0dfc4f54a7f8b3a167c03085c48da708dc06786d2844b07cc11246278c4e1772405d00d101529f6914908891ff0dbc4c59245088223fa532c655058a3ae440f4a5793260d7c4ca4a3f8a5a16aa51dc2c72b6528a60148ff502a9280665d83e8930b3abc2a0491189de240e40f8377826a0ddcae749018fd609ba47fc3d128d523266218b409183313c18c8b4a9163567461048a598a60c645a8489996824e2458e487f8cde21fa44ad0050e9916ae33785aa90b3137c576484985862192422d60f0049210612982c886e702b451f4225aafe48b431840b181620dcc112481f903e21023ebc12702ad1616059852323c216140d440af8a4602bc9c54639830a0c4210ec21d06320bf22b4c3b107663e02230cc7f157902a623080a8824f15a43dd81268ad3049c29185f51f7248ec4a586490ad217f6a8d84631d461a222b4c5230bea252c91d85fd08b615a22fed279108a0bb22b4c5230ad11616089956c8ad7227c4764569816617d48f081a90226568409b80210bf90f861db83bd13150f7e68c87db1a710bf617e84e509ce2c4a1aac111299507e605985f5039a15541ef81e50a4602cc0d481c5249e0f8483741278b0201a41039379112a15a4093865b0a42442c1aa84d318f2049409a821903f207dc2b98639291d0d56290867d29de1f343a6878d064a162c092835b1cc201d2093c069040e225409387d70ad20c5c1aa8bbe8ad32824a4582ad054e095c185830f0c9e071468f818928e10d562c088590cc63eac90a856706be2f5a093c069040e19f4a7787cd0f1a226419285850b1615a42b581271e5619f43e68069040e22643c691dd062e1f543c3876129de22541aa884905fe39ac64c4849909246845e9489580d222548a982651401073683782a70399227e01a93aa824f27ec02581270256240447f8fec913301a43e8c2070fa1225603481e50a3a0bfcad08263208121a65438b6917a521262c0831716cd21160fa824a90273ea494248038bea200c3e948078bea200e15788c90bee117c4bd47d79f1e198c80c47d1a9de1d323e4c5670e9912761af849c8f731f343e987a10d321ee231ac60b1025126e100849a834b090c0d24625858e) (q (ReplayFast.packedGroup 6 0xe07c8f4900223c2c64080031e86002471b832d179e010435086ad22360032022c4f71dfd00a61d68f44801b457c74080f719323cf2001c00d1c6e075c001800d1c6e03cc74080111e16320407c8f4922321bb43ae804500520d1c1a48f451e8e0fc4818404581f23d2400180111e1632042a2800d1c6e03cc8908e80805303cc74081230c9e195405f8da5008a010c78e8ea7022a20d2001c0111e16000c09186530c9e030c6d2816500523b3a006c0111e1603e47a48077065a046c76781b3001a3d2c2a2805b1e8a0e8404380f480b712c42d9400d80223c2c08d8ecf036601dc1968067024603e47a480dd073e3d14211817d01ee016c79e81f70d46395c79d8201066602540488f471df2047c006433386663d020fbc077024603e47a48cbb01ea07dc8f8433380ee0044785839f1e8a05f407b8f3d01f23d24211832d00ce326c34f83b701e9046e001812302365912196c0110006048c329864f0186369401486f08023000c09186530c9e030c6d280fb1c6e00447a1832d00523b3c4f3815f0aae3a9c25284f4865b00447a180c7018a030c3f58e8101f638dc07c8f490eb2362a008c0c7018a030c3f58e8101f638dc07c8f4907ea362c0088ef90186031406387eb1d0203ec71b80bf0fde3cf400181230ca6193c6d280291d9e06dc7a0827b01f23d241fa808f00ce396c7a781230c9e030c3298da500523b3c01d87c3171a02943578f451e8e1a8c21a85b71939004606180c5018e1fac74080f91e920fd407d8e3700061f0c6c586ab00221cb42ab8b59037a13dc2674011865a3d2a001c0f91e9212bc0088f4300060ccc71b95f90d3e1a9439d86cb0dd62d247a284bd099a3d2c76788271e823be4b0581bb1d4e1214360c1931e15133e77f8f46890b15148804333800600447a180f91e92037407980fb06663a047858f45097a13347a58ecf0a8a33bc35884498dd616a2001c00301f63c2c1998f45097a13347a581651d9d0cce0088f4301e63a0402380f91e920fd42578b490e7a1ab46c0400380223d0c07c8f491c6e0ccc7a28423089212fc7a591a51e82000c7404449895e00447a180f91e9238dc1998f4516921cf435680c70186031437887eb1d020fd46bf4333897a13344f3401181f23d2400881d1884632547a240f59c6e2cf48568e8101ee55e2008c4af0246194c327865501f23d2406380c5017e36947a080031d0203d478580fb0fde38dc79e827b00223d2c0e881b903763be476784cd1e8a0cb459e869f0e7624543f1833d1e8e315c61c83ed1aa90cb60b681931d4d074671b803b1e7a023c09180dd10ea55dc71e81f723e500467a080bf018e031407a8f0b0fde3cf413d80031d0203ec71b803b00ce023c257812301ba12f425f8f451d9e06ec00886c110ea057c3a28e3d1d4e1f8c0fb811511063d1a07acf41039203d471b80fd00aa0ccc0e881d787723d2a0e8c0f51c6e03f479e832d04f606d40018e81011e12bc09180f91e92030c05f854503a205ac0b28ea71d9e133437c8f45103601b419e8a9c83a3023c3fa89e281eb06d40018e8101f23d2401d834b1e9615143be80878d4a1bac880400381f23d2406e80f301ee03d471b8f3d1e160cb40da834b1e96021c0e8800303ad0d2e25e8cf51e8907462a2816f219e1df2091c0f91e920d2c7a2842303a23a0465e8f4b001238dc07a8f0b02de03dc79e81230efa42b40018f4103af05bc03381b51936075a091c0f91e9207447408cbd1e96002471b80f51e1605bc2a280f71e7a037435286eb02463d021a5c93f197a3d2c0048e3703a23a0407a8f0b02de03e47a4854501ee3cf46018bcf0d4a1aa4375875d17ae3d1c24280b9193226aa0e8c0091c6e32f47a580f91e92030c0e88f430696279c0b691a51d4e3d142668064869711240048d8b1c6d074622480091c6e362c22480bf018e03140e88f0b0fde002471b8cbd1e9603e47a480c31b4a279c0b68ea700ca044426784c7069623b46aa444981f23d241f6844899ef369434241d1801238dc01d8cbd1e9603e47a485450efa05bc35086a50d5a1bac4dd8ef91c363d0c67b83ed07e2074270dc0091c6e32f47a5803b0efa1a843568cef81f2446c7a44009801231f47a24c7f87463d12004c0f31d0232f47a580f91e9233bc7a180090eb30fb41f891cd1e8d002607c8f49084603ec78580f31d0232f47a580c320621d6c3ac90550d5a3bf47538d8100120e1c25784b118fd36060798cf71d0133be07d8f0b01e63a0407c8f4901ba0fd402390310eb21ab40514cbd997a33261e18f4c997b33bc74080f91e9233647a280c7018a02fc71b817d1e161fbc65e8f4d1aaa332410380bf018e031478587ef1e7a03e47a4803b067e35fc35786b520aa1ccc3ae8b490b7a0d949968665148e47648ee4d7f807633da6b9c4af1691355679e8f1d197642348e74cbd87da33bc74080f91e9211261f88f4707ea47347a1417d9d0238dc01d80f91e92108c06e81c9197a33d463986af0dbe1ba43ad913d1e8605f422489bb07da0fc4692cef903a356947a3417d81f23d2406e854316b213dc67b83f11e8e142c77c81b103a20c540be4cf781ba028a67ac4af097e16cc7674cef99b203cc07a8c7318063d0c676c3b71e99300e07b8f3d01e638dc07c8f491e8a108c06e80c7018a01048b690a30b4e1a7c354875d1806) (ReplayFast.packedGroup 6 0x41147a1807d1e9a3d2c03b8f49092201cc1848f45075e38dcafc86a50ede13a4199c5451e160cb621d8fc0861307dc7a180251e9601dc7a4849100e62d243a0876f09d215140ce8f0a83ef01f47a680251e9601dc7a4849100e60dbc1b483bb074238dc7a281f71d0206747858545010e283a0fbc073167a1a9435486eb0eba07dc2588ecf174a3c2c2a289bb20623be41f88c571e8d07de0398b3d0d4a1dbc34f86cb020a13a47a385451e162e9462b817d1d9d01f67a680251e9601dc7a4849100e63694257912903ee3d1409a8133270e0eec1b48e37217a16ec3b784e90a8a3c2c0ce81c103263a0477c8105104e3d1c767809d07d201f441242ef904e3b3a100cb49008e0fd442241f787424e1a043c4b11e4a3b3a012c0771e92124400184a51e86021c1f68025035f42ec71b402580e60104afc86a10e6200946744087810e12947a180771e9201cc27789f3141e0fd42228e81142e067497789e5063226c2043c4a51e8601dc7a4849100e633647a2833f035e07a471b8041010e57e20f4c003217506be2528f4300060fd4740819d00ae3c2c0cc8ef9035e3ef471b41af836212bc03980412bf2457c34f86db1e4a3b3c18a91f882cb57e41f78341010f4b6c3504077810e05947a381af18ca41147a58f4300ee01cc0f481f71d020fcc4fa84db13f907de039807702ca3d1c0438c65208a06bc0f48f4b0006068c253894f2ae211b4a5e842f1cb23b3a0f4d47d141906be7a18341092201cc257946903463a0402383f306c61cbc39c873b0d521f8c59e8f45075238da0b2cc6700ee021c2699045296d021e1d98f4c80ef01dc0d78f4502ca3d0c3859045075238dc23e8729010e3c2a0d7c0771e960fb4248807306de3d0c3859045067e11f42288541035e07140e382ef1df23b3c08784b1028a1b3436a87310ee20d843eb84ea82fb209c77c4165881a45620a9c4b1020b57ec59e407787da124403983bf094a38dc7a1804100ee0e947a280250e721aa459e819d1d0101de7a183bf1c6e01dc78540879e960fb424880410efa1a843988363068250047a3407781ce010403983a521463d143508731004901ce0438f4900ee3c2c2ac800300ee3c2c0438f4902ca3a040a98e3702fa279c0df8f4b02da3a9c0398f3d03ee2e9408881e903260cac77c8f41169e40cc79d88a3107a44a47a791fd1e3a38f408241f788ce0cd40f4407382a638dc0be8f4b02da3a9c03b8f0b13ce06fc0438f490006369403984670c5247940f4407380e6021c7a4807703af1564785407380ee3c2c0a98e3702fa279c7a5816d1d4e2e9408881bf02ca3a0406f80871e92000c0c98f411df240cc3fd88a31e7644a403991fd1e3905f60438c651e9105ae83e8f0a82cb021c7a480771e16067475381531c6e05b46334153810e047e7a4811787823d3208ac47502b103d60dc8f40810f01dc78580870342369434281151c6e03ac0ce8ea7032a3be408680f51e8a108c03682611e76453c7a04115a04e021a07ac087204e021c03b8f0b01ea067475340f59c6e05b466c8f4a810f03d47a18087022a38dc67689e6822b03d46634087810e045c08a8e36822f01dc78581bf02aa007c07c411580ee3c2c0438ba51d4e03d47a1816d19da3d2a043c0771e1606fc07a8f43023e1be4753808709823d2c0b68cb0810f3a0403b8f0b037e047c08b8153005604540728f4500da01dc78581bf0df23a9c02188311df2054c0848033003e00c47a081b9229e3cec3ff8086823f3d3407a8f43023e3a9c1dd8e3702da12fc7a5411f895e03d47a18e811e9a0eec091811f013a3d1c71b80e523fe1abc82a83a10fc63d12091ce37007612bc1a48122823f017c460411781ea3d0c74080771e16000c3688e370076047c7a589e702da3a9c5d28165022e3d320b2c4af1742048e1a38f4725da3d1208bc0771e16000c07a8f430da238dc08f8f4b02da3a9c4f38ba521fe19d425781111d0200ec1d08f4525da3d1c08b809d1b4a23b46aa83ed2399047e740800301ea3d0c3688e3700763cf407283b723ee327208dc1111041044e072907b014503d674083f506b6110408d8113023e01dc78581151c6e019c1fa80e522361ad43ae90250896150c30a86fb054e01dc785911b0d563d0408a81db060e048c14480f482473d04072808f00ee3c2c0018789037606e47678ef9086e04644189209105a1c9416195a2823f3d0404c809b013a522c77c8f3b082a0c2445c4113823638dc740811f0e66046c71b8e810226047e1fa86af0f85044e79e8e3700ce0fd4023835b011e01dc78590550d462c6464e8e3d048a047c753805d0226048c7a28165174a1324260929e82cb0eac4f341239d4e01dc785833f08460e245a483650cca12bc2b28ba523ae064c76787991df206dc72d8a4682273a9c03381090222044c76789e71df206dc72d83ab1e8a0cfc211838916920d94332856f12da291a08fc0771e1605b40af8f4b1d9e047c1d58f44823f0cfc5a48365095e16049bc893c82373a047a683c3075e3d2c8d28f44822b109407ac8331e9d01de00180771c6e03d4767815d21763a9a07cc0031f7903de1fa86b681eb01dc71b80031e9a0f0c7a5816b0f5a3a9a079d0271d0101de0e4807702de31cc7a54087811e557c7a780a105121a5a008c2591e79003658c908d223500261fa94fd2235)))) (q (q (ReplayFast.packedGroup 6 0x3d142159124833f01cc1478f3d01c23d020c9c0091d4e06c42c38f4901ce0f747a18fb309ee14320b5c1b100123a9c0868ecf02d638dc0738b8707ba1b7c7a1817b02fb13dc7d9416b80123b3c753810d00e60ed47a191110d861b2cae480f987523d12070c0ed21b101deafc90b717ad015e1d38f4c804b01043be4009804a150c03980091d02015c0ce81991e163be40d880771e8603847a480ef03a61ba435195f901f238da070c0771e860024740819d1e16066477c81b1004a150c03981171c6e0104073897d03a501de0048e81033a3c2c0cc8ef90362009403b80e102370ed471b40e18a8601cc07381d30dd21a8c070876d1e3903866d2855080ef0024740819d1e16066477c81b1012200942a180731e9203bc0e986e90dda1a8c3ae80771e8a01b4211902d01c238dc856876d089a0a6c0d740e19e9201dc7a2842300123a040ce8f0b004a150c03980ef00060ee40708f4a80ef32c40048e81033a3c2c0cc8ef9036200942a180731e9203bc0e986e90d4636943b68f1d04d25532004c0091e1601dc71b811b0049048e1d88f4a8237037c2a18073167a1a943758c8103a5002603b8e37007600247a1802500e6064c77c811b1d9e2e9429285591e92048c02d83ed07e20fa47a3411b8ab238dc06f8067011e3d247a6811b0102108c1d08f44823738dc039869f167902060db80730d961b6c3c4903723f20c7c7a0407782d602047a4802500123d0c03b800307723d2c2a1807307463d1421180e181461eb476740a3836616a425881450dc90206004807d876a3d0a03bc0e5008b0ed47a440098012037c070816b1c6d00260128543008a3d2c03e8ecf00ee0efc1d68f491e8a108c00440778a8601cc71b913d1e92157c78580770b5101f60228f4b0222427a03bc6e90d462cf2022c003008a3b3c03e80771df200942a18073227a2cf47a486a50dd626ec0eb407d808a3b3c03e83ed07ea0fcc7a48f470a1652da03ec04700e6000c02d80778f5a38da022c047004a150c039804509623d1403b81931e1616a437386ad01460fb41f98ca91e8d01de77c8025235e011c039807701461aac36d936923f101de03983f51e920ea40e84045804a011c03980770e821ac402280a31e8a0fb41f98f471f6a13dc6548ef9036e020203bc0250a8601cc2dd86eb104e16a43608ef8808b0cfc023854300e61fc41c38f49017215648908f0a804b369402280770802009202dcb3d01be44e2012c04500e6046c740802507820742012c04500ee10b4001846d02363a0402d8f43004a01cc6d2807d1e16064c0cf817d20fa10b4001846d1e9636948998ef900e638dc1e59579167a29d434f84af099a1b2c177417da2660efc61b957902f901f6022811b1d0201cc03e8f4b077e07463ed8e3680fb016c0228077085a000c08d81d109a60f2c3d6807d1c7219b426841e989ee52ea0e8c1c91f6a145c65481a88347119444c411b808a01dc216811a82fb295c4ce4077808a01dc633411b8822068c67b40779e9a000c03b87ad1c6e016c7a18f470682011403983a71e8a109c08d8e81167a0fcc082869f095e1cb41ec8431038e4cd208dcf47008a0e9c7a2842700b63d0c00180770f5a38dc0208067012a025c0ce81991e163be4073877d03621a7c3c48431038e09d406d40779e8e01147678f4d077a0e9c1e08f4b1e8a38dc258807680fb00940a4407780b63d0c02080730e423a040ce81991e163be4395877c80b7011403983b1076a0e747a58e371e8a016c76784b107fe3d1c08287e31d021d042dd819902f9016e012961c808b00940228f4300be586c7678f4902363d2c0228f4303ee3d14258805b077601f471b405b82363d2c0fb8f4900b615145b98f0a80b701147a18f49004a587476781d1008a3d0c08d8f4b00e6016c25784b104023d1202dc05b03ee3d140f481b700ed07de022893e83d3046c7a58f4900e600040a2869f03d2120471b41e9a0fa016e0228f43197e016a0a2c73b0d960e1c00a814480b738dc7a48f0b01de01147a1811b1e9601cc0fb8e8103323be40d891190dd61ba435286cf0eda3c740f48ecf00b6209c7a284af04031bfc1a3913e83ef03bc039803b167a1a8435286ad0dd6028c8ff89bb07da34920f4c1111c6e01147a1811b1e963d2401280731b4a06641348ef90362446437486e70dd61a8c36e877d000a05ec27b87b11fae3d141e690bd0b3212bc12e840304c63af20d7cf1d04c63cf2022c0451e1641f40228f0b1e9207dc71b404586b6046c7a58f49004a01cc0018da50a8a06bc76781c70f5a38dc1e383cf2bf23f5c266869f0d4a13dc39691230dd62f640228f47122e3be41a784350a0e26ec2d88e8100ae206a0d7c1af03d238da0d7cf4902363d2c2a280ef00e657e422486a4808b10ec0de81c51e8e01142a0411b9e92000c08d81af1e1600941a584f482373d241008f4307723d2471b80eb00e606740c98e811df200ec59e869f0d421b6c35680a323fe0fb47a388210236042476781b72b3205ea100c1f720fa38da0fbc073033a44f474040879866541c13a85ff23163d3a03ec073217a016c2dd8f0b104e01de0c98ef8804b00947a580771e9212447a6807d03ee3d0c82283331e8a021c10083091d010cce03983af1c6e57e4354875d06662f5c7a384351f6a16dc1f68f4f084a4092184c02503ee) (ReplayFast.packedGroup 6 0x1a7c354873b0e5a1d74a838b4d07b6112c2fc84f729823d3a000c0091d4e3b3c0038f471e8a109c03980011e92003c7a183f31d02004471b80190962319a00cc04b224a004e3a087450b761aa405a959680230024753810b000e3d1c21380031e1601cc0ca83bf1df23d2c0db84b122220514361400f9d9e00047a48f45001e3a0408d80071e8e01cc1d881531e95003e76780011e92001c7a38f45084e000c78580091d4e01cc6d281951df206dc0058f3d076a38dc01e80e9024612c485181450d3d002e133834c80030024753810b000e3d1c7a2834300da000c785809500e60fc41f78e811e86065477c81b7001603ac0788e371e7a0ee412c82631e963cec78e84b1000207bc00c400b836e3d140018f0b000e3d1c00586cf186609d40e087eb087e3d3c13e82830021002e0db80091d4e001c7a38f45084e01b404a80732b2e12c47a583b91c6e00f485180810d3d000e0038f470016109c2108f451e92000c1ce8f428007003c0038f47001610a47a78f4b00123a9c0098e37007a1df435286eb0d421cc405c841f0006125c1a0836307e60f4c740850d012e3be40e2819f01b5004e0038f470016109c7a2842100b5002e7a081b5001e3d2c0038f47012a0024753800b1c6e00f4073877d004a1a8413d82810d5a3cf402282591d01002e08b80091d4e004c7a780031e82010c00580770502203c0e28ef9021a071c76781b5001e3d2c0398f490a8a10140518c7f1e85002e0078f4b000e3d1c0048ea7001601b47a2807d1e920e8c7a1849707de015203ec06d01f101de7a0800f1e9606d40038f47012a1e2437280732232047a022c009231a3a9a012c0670049004e7a08289036a003c7a580071e8e02540048ea7002638dc033803d01ce009680a877c8027004c7a18f410512003c7a583a31e8a01b402281b5000e3d1c04a807301de151481640139e820a240da800f1e96001c7a3809500123a9c24b80251c6e004c005806d1e8a01541f7805b87523d2202ac0071e8e0d040048ea7009601cc1b187350d9204c2009c0071e8e02540078f4b1e8206d414480251c6e004c021c0ef023d004e0038f47012a06d4144834100123a9c24b804b00e6416435c91850d8e1ccc82d86e506c60fcc74080e122223cf4009825920fe3cea012c06701ce405401240299fa6326c387400f99b23d140038f4700123a9c6768029001e12bc25f87e300fa3b3a014cced1e86001c7a380730a8615547a48077199238da007cc651e86001c7a38cd91e8a0d0c21380731e9203bc1f78f4d078638dcafc916d0d3e1aa435185a70e761cb43ae8eff07b61afc27b86150bf23d3c21f8aa5010d001e0038e8100520052003c043086e00a47a480071e1601547a1800f00123a9c02d84af097a12fc7a28ecf0846449403ecfd51151016e003800f0012016c2a781a70a1652ea02dc007001206f40d3851707cd00a6632800e800f003c632800f1e9233a403980551e86016c71b95f90d4603ac033807d000e3a040728ecf005206fc77c809101ea108c04e800320b209d406d84391e9e311413e801180223cea072c423001e01f403980551e86016c71b95f90d4603ac03380030aae06f41158ef904ea02440db905880fb01547a1807300fa1a7cafc805b1c6d01f625780551e86003c39d8b49097a3d1202dc0f3000f003c00383bf0029001e02d809f001e38dc06f84bd1c6e12bc02a8f43001e002475380731e8a001c34f873b0d96449405c95970ead016e007805500b600541df80ec80b7087c007405599da003a014c1191279003e014800f00863a02014d1cd1e8610dc0048ea700523be40868f4b00e6444436186db07ce13dc0bd402980523d247a5800f1d0210dc28592931e860024753807300aa3b3c08591110d861cec3f892f31e8901560e2850b0232064489b82c3211d010e20585f519ed00a60078e810a1608f2007c009013e00a400a800f1df2142c216933b07cd003e0148f0b00123a9c00a8f4b021a06c40b581c7001e1b1c2ae807d1e861b9c7d986dd11f5003e374800e80533d2c0048ea700e600a471b80df167a010c77c83dd032600540be8f42808700a471b80731e96010c7a28b3d0d4a1dbc35087310d3e1cec0048ea70a1600547d987291e8612bc24b833f224a4dac27585c10856313a021c0291c6e0d3c02d4029822e00567a480091d4e010c00a802900aa01cc7df83b91e163d2c2a28c81224100a671b80730fb500567a48f4322361abc363905500e644f471b80091d4e010c0d98f4b002a1254072812f0052446c357873320aa1aac1fa808f00da0cfc5a485bd06ca1a2c332820b05764172072c0091d4e042c0868ecf1df2248c9048d731e89005688d86af0d8e039402180f7002a04c20d9d11b0d5e1b1c07284972222005407b405b80123a9c0218073167a016c1f68fb518ae06ca089c42307ea044a0d9cef909ee064a0d7d60b1e81064e0048ea7021a1a7c36d817b81ea05ea076c0091d4e3be471b80df00e63d0c89e83dd18ce3d2203ec0091d4e04340398f4b0326444403e8e36801f000c21680091d4e1b7c87e800f1e7a1fec371400f80123a9c08681b10dbe05ec27b80031126067c7a7807301da074c0d78f4b001e0e947a2400f83620244036842b001d06be2a18fb31e860024753810d085a01cc0b591110d861cec2a08fd7095e)) (q (ReplayFast.packedGroup 6 0x4c61818a3e825f26fca1587d30d321f343d0874d0ace197c7d5820701ca04bc4318e731e2a0a6412490dd135904be4de8073135a0d7c4a789ae824726dc1f689bf024e01a494682070bee1d342b389c11f560f5c33089b30a6a26c208fd1e32a421d3208dc9a70b4e26fc09389b7040a4dd402d898c8233045c10286590a32445427641178fda0dd456f89b10cc226b44da948f125904564d685f127920dc44dc865f022a045c528874c822f148c4d64115822a134c1b893c90be2523c28d845d1f76409c1b34115a25214b417e410d841a5332082ca95146503f6750859e81f32de460240f78cea558a07ac6590e1102ae2f6851501ea0634a31868524ba012407b827304da02ac128880f08aa18c207bc0f50bda1454342946324ba0634a01825104ba2d2a07ac5ed0a2a142c9d440f382923ad2077c51729e624da076c25304a21c7a070c5212bfd0206070945b0101038607080ef1eee19f43e68775163603b460040ef81da020432c8bc31de2038458d80ed166a11cc29684f916521ddc26b93c081db12dc040c0e116362d140768b2909ae198498f87cd0f1a1d843d0941301022c2a076c0ed0a5a2cfa076c0e1163613845a283d50cfa2c2c3e687a101da03bc1ad874d0ace4082077c0e1163613845668b4481db038458d84e10fa22d12073c207159d038607088f7168903863dd80e1167e039c0768b2900d2081c246874c81db038459f89bd09ce19f43e6878d270e0d6c44a40e781c22cfc57c89bd039e139c97f40e181c214b47c540e5a4261d32070c0e10a522cd2070c7bb0a5a2ca423b80e127821dda070c4f71de213e205cc51920c902d62b3933e8147198448c8c2308820f447f740818d361d32039c9bd00e64a3430389b90bee26fc32f80730e9a15b44df80810cf21f4c3ce85ad04360c0c043c87f135102060408073110226e432f874d0cf21f4c2ed8807136d02067b190ca80e73d8c504807280fb088c00040778c464a32039c157137d016e11182ff0001015e94287cd0fa61d843d086991fca3c543a6405588e61dfa027c65f10ce16b2025c4611575011611a926a80872c4cac380431926055c64780450c9e19ac1858c8d049239cc79a8c90808b010c64981570fae322c83288f1008a1414aca4045808a010c64981570d1217dc21f8b7d0cc63a2c7e0892b192101160218c9316c6055a021c043057a305a021c91b1d5e19bc589831717a60b0c231951b10b900ce15785ef1d5e19bc78488d103822c24480402b9d8e1cfc8e340258bf20a743d9401989ea052470740139d9238c40b18f06802340f4504400b8022002c0098021006a2302009c00b002228ec003821705e622ca005c01100020b6400184af0132026c0468097013a3a347258f571ef63c0c06f827f002655e400580191dc63e0c0db810f1c29004e8838b188017000c00882a100260004abc8019099a002a00cc09d1ef6025c74680cd01960044150861322d2537c8968f7f07e2216c18b88b8802702747bd80971d1a033404d883b12f255e49b3903d22d2242c1f88f7e8023000c00885a707322efc00980990136025c04e8e8d1c963d5c7bd8f751e06037ca83842720aa3db400ac1b92c9d004e32c80110aea001c0f986912aea22ca008c00726ea489406581f3118a4b840039375244a032c0f9821705e5001e0088007284a15e42f5941b000614f476b8fff1c6a14fc38882ab0605004600385eb09760814423801108d61312008c63305621312004c8572515001e25d8205000e000c88e92b72bc217cc1ad87fd0ac6192c2ba880d1daa002404f801104da061c00986d9063a0a3c0134013956e2ae454288ad0bf246b42f04011813e092412c8e35156e2ae454294930f4e1d541fd83fd115a11142928aa8801317ccaf085750c96560c138828b004d000e0048003000f026c04b85f304e1000e001801107720ed400386d1018a031c17f83c50c264a32008c009256d000e004800300221684726864b0af255fc3444011a04e002436880fd2b05000e8138007001212ec10282a100061b4495b4003901a031406380ff01fa184c7b08003150a0e8ca078b88800f00245cb942507460de41dc8e3f1f7e001c428811102320d4a003c0090bd600ac00340098012014c7de80bf10a222ca004c65900120e8c2c983b90911003e01580310c55000e001800b919a3e0a004c147001228ec01982a100a6409c7de80c701fe17cc22783e500a63ef47ef90eb028e03fc19d902702ae20340018b89150a088c5bd4009806600ac0a3805305fe19d40a7881b05f1001e2d2859f06f21b4405f88508003000449f80091d4e002c7a5849700e6000c71b80071e8e000401e816500ae3d22005ccd90001000e63e80018002045c71b80091d4e003c0038f471e8a000c78580731b4a04143f18e810e8a1aa479080e900163cf2000c0031e1600547408f490002004c07580108027001c7a3800f1e8a1f8c3a286a900063c2c00a8e810002002475380731e4200460278e36801f12bc0018f0b000206fc08a40019e8a3b3c000800f096233247a5400f9d9e001c7a38f450fc6002475380730e8216ec0d740019d9e3d140038f4700123a9c0398e37007a000400987e2800338dc0008ecf1e8a12bc2588f4b00063c2c2ab81c100123a9c01e80071e8e3d141a1842700e631947a480eb2146) (q (ReplayFast.packedGroup 6 0x1d843ba805482e34fdc0b891e3254e0b0c439951b030a03b20b8d45b167205ae3eb8b4082cb039c8068b3a82a717bc88e8ed729563c2447086250055039e0a98b3f1682197c0b280430cf21f343c680e716061b8459c817128c6145c0b58473165905c60ab8b4082d7419428b8b2d16061d343ba8fa302ea4a9c9fb40e79682197c33c87cd0f1a054c59f85ef28b621e40598b390092039c139416582a6253c59f415396822bc4522829d17b9054643985750be6196433c8661164255d49e48205187a05161b5926a825f2cec94685f70cb2197c2f992e700662cfc3d582990672519c1a681c1101e495a08fcb41160621cc946806900ae081ca198b3b025a0bac132811e825b519c19c81c11d35047e8a9804281cb2c0c072832b16062d0408f808727ed047e2fc8b3b0bee21cc08f804305d626d208fc3990cb644d408dc47d12210396439811b0a42196c5a080e50cba198432f8b21167611f427784a914ca195a072c5670cf21ee4072411b8656010c1af811f27ed045e5708000822b04540708bf0822b045408b8adc81c32fe4070811581ae56340198bb281af2fe456e80d7025a2b742908a5f022a5414aff8125274a2fc208ac12d14be275456e8bdf1f421f343c6812f024a04542958bf0822b1484465837506da27acae7811b022904be0968a5f0a42196c56e93a525ce2fc2096cbf70247010c56e89d510d204ac33e87cd0fa61d84171869925ca3ba41ad820712d201a208bca5f13aa2d6c5fc95d30f9a1c5c2f9811717e6516c096820727ca04ac9858042822f035c7958bf716b6169c5448bf881c32b7409380d786322eca02fd37b066900d602f866b006a1a2202fc33703b60784335906d0d1223cc11587eb00be491c894836f0e52105202fc03522a6144c735833504ca01a49194035806a0cc40f081db24b63a6a01ac5210cb64294254805f01ae454c19c8e2b026a207c1338035035207142a082f505fd035e85285210cb61e6caa6906f031e0714091405f8a42196c9c3847d2a0a1af437b805f026605449a4886481a7037c8fb8e6e809f2cdc0278b2a815722845a8407b80f613cc666801b0156073c61d915303922cdc27780d71c4d02ae4a7807b19be13bc00d84f309a6196c4578b37199a31a4b0b87810f061e349ee86d7166e32ac0978b9111ee050466a817119ba049416a85672816539203dc4f309de045c3dd807b19662d046368477062e2fe406988f703b6339c4c2947119d62e64327865d0ace0f5c15c830b04924e7203dc1170156253c3dd801b09e613bc26980e10a421eec32d8685028a317c66080d703b651c4335880d00f6330a0a2ca7d02ea0c3406b864f03b651c2070c01b09de051418b80e0828b2f9c07c94e0825f3abc4c28fc1038a0ce429091530247099c0d441178156006c27784d30246045c0438bbc822f045c18c8b2b15a2223c2a44117870a045a091c4f3119102ae4a780ab01c32d442778b2b09e62d0426988ff161a51e43a640ab8392253c00d84f309de134c05581cf01c2314c61788ff18221114530946a81c3148432d91531f72035c18b8be702462f342228c0681af038406b8322824751ac8d581750352340407c4117985e52d45ba40ab89e6072427780ab01a7196c290811701a606a208bc1831192038619b898505fd034e4648d010d0902ae279955a809f034c586401b929e134c279801b146a1eec4fe84ef00ae28ac2908a19146646843c0831713be1dd440b95d514420c640c4853b0a7227c463795c501b5006e055894f009e045c4e382c301c228b41ba88110cb627ac00d84a10cde195a00dc81113d60454290801a8237120c61e4117809e253c26984ef142e19840708a2d0cee1f3438b83751022015c15c852113d6045410382d7024a006e2d1801a822b0dec10240e189a613bc027894f142e198433b87cd0eea02ac07092a702ea422498b8a1e81c3013c4a781271fc102ae4a7804f212101ce0558fcc809f13cc27784d300e6283c98f87d30d32289cb0c85f90ada4dcc2b88057009e110410d80e114461f5c18b866f1d562752070c3d109e63fbc18b89f513aa0f5c9208a1a80e713bc2698073142a015c0708a13121227cc9e48a1129de08344cb40e189de01cc50a84d3250a17e49b987d307a21a642b88329088227cc28f836f202d01ce269866100e6038408b8119022a134c33b87d30d32015c3e687a1062e186422087df13f227344f0856d11ee4cfc09389f682330c6402b411789a601cc070865b022a17e445789f8822b196c45789fa81c31984496407389a61984496866112c61eec0394087860616aa039c4d30cee1f343c689f713f6015c9dd899280b70c5c02bc05700e60fb408a405780ae26dc09189be80af015c4de85db00ae26f480689b90bd60384181911d1dae021c02d40e18fda015c4de900d1372046c18982af1e123e1202bc057137d016e4c6805b134d015e0708119135e015c29689b11d6211c498f87cd0ec212641ad888c80af03844d68119137214b44d789b11d62015a070c0e105fa26b448489b481c3038408b4115937e048c08a89b682471f5c091814502a626a2091c7d7025e26e42c087ed20da3abc091885d135a076c0e28e9082a704bc4dc93830bee40344de89b50e9a478c08f824906b61e7ca6e82070f421ed44b48329135905164df87d71352) (ReplayFast.packedGroup 6 0x58e425f80030795022610b800701120e441ac853528b652ea05fceaf0cb20c1c2f98ecd04dd022632c95750cde206c0448036800f02fc1b88007040a0de41b58bbd0c7620e207ac37906d6206c32c83990bae15d40e88486800f001c15984c4800f0de41b5881b017e19bc32c80070bae163432b928d1d5e067c14a8612817f0de41b5881b0cea19642cd85990b2629fc044c65703e6067a007c6750cb20e640c985d72792003c1b5837903a2000c7e887fd294e02fc806846c8047052433882c30046077c8da40238586052429e853f0ce2134c011956320da2172011c2c3098e03d429f814f061614f4119823105ca1f94735871f0046086443281370479008e053900d0ce2008c044868901ea16e4a288b7f294e19fc5248b5304e509d6236843322c909c609384ca847b35046ed42219a921a120d0c1a10675087e614911a841f07cc738420b80ae080e18b807e83ef08341af82d70e321c6c3c887d883df4de48fe41e7866a095c18541b1a25a22da05cc1ef0362134c0fb80b9039a055c0f3868e83ef23dc23c41ef83de29cc269874d063207dc26f81cd185507de0e689ec83df1f5c0f78319062a015c26f81e715b107be0d881ef03ee19843eb84d3039a0806576831703ce2eba0fbc5190ace134c33c8fab0f9a1f2c3c6835d059e073442c805683df523c3eb844303cf19bc89682c30b56077e2fe830283af19bc95391e3038a2d5434441b1836231ec3eb81491d620c5c18c90131826478c0eb89ef08ce0abc46885ef0c62079c0ef880e83af06c463d87d71d620c6460983172026478c1248149140e44b42698e73140a147444841b18ed605220cdc55b20c9063617383c682f3032c013410f89ba4b2a051ce8501e2038c70c407f93be01fc051810f13ad048e29e853f1e12036a087c0570fe626a4093928d1d5e14fc42e80730c220834a1989d88147277c05187cf11ee1dac434867c8147516c051876b0229028e2a189df139a028c3c1807f0fe626a447b82ff10d220048d089dc81db0a7472a40a38146277401989a88147277c3db807f28b627344d4928d0a5a23dc2fb8329024501fe03f89d70ed6277c555811500fe275c4e886610c0a1f343b080a3139e11c424c835b0f9a1d848ed84710f96015c168945b0d2617cc4e68563088e16742ed89dc814701fc47b89d680ff277c4e8805700fe03b408a8aab0036028c09383191395028e4e886050f9a01fc08789d3238604940518324821f0b648ca883f08ee1f1c0d89037021e05e436640ed8cc219e43e687750a52274c3dd89cd2baa276a03fc9d10cc2273c80984710cf61f343b0807f139a02cc2fa8221123e274c294811481470834039c057062e263c051899b00e626743f489a50fae4a9c98b91e302ea060c0c2899901da094c8ca8993132e0f5408d89948147015c18b898f06322644039899d03ca07e44d287d72b6e01a2039c76b11ee26944cd8a8b28b6264c039805512122692039c9a528b6264c54586590bd640344cf865f0cf61f343d0918f133201cc4cb91650bee05944d04073a8b6266c4d280a30cc212bc512818d06b6401c039418d934a08144c984af1336028c27a8661144a19dc3e6876100e606344d18918831b512c2ed91b90aee439c81380531d2e3ef41fa846b1f25028e00d8375208a266448c84b5014611044d18383287901ce4cd899508e24dfa02aca3114ce2934421805514a60b0c33783190bfa29e202acab91462299c0398055149a0b6418c8a79024e01a45568a0920ca095c0cd830e80ab2ae4772818d00aa049c47b8aac831b01540c68aa700e62a0c0eb8a9903de39845508ab52baa1ddc3e78605157107be02a85fb11ee07bc030821903ea478a0f7c0731dca01a455c41d79d320152039c7bb00ab2934aa78ab9031a2a3c2bd807314a619f43e687610eea17ec98b92a7154205d455a805529362a0a039cab9031a2a9c547866300e607244af4073951e063455c857b00e62a6416c8127155a19b419c889714dd01ce16c8127155a198c33d87cd0ec23f941ad8471149a0ae42f9926b156a4c3c559401f80e652ba007c01f001d07561078e5280d701ac5ea41d386ea2b7a0e8c57d1d49073e5c28666837b02045a841b38cd612e20d7d4971f85067e32a8b82816f079405b40c3818612ca0c9c49f1c99044e0238112831f0b647db418d9dca0734526818d09e62a3a0c6cab9092214b454c893b1dce19ec3e6851d0ec24194b048ab529ee2ab20bec03f126a30b20b5c11f01c9054621982af11a240fc0d08e66823f0c5c08a40e581ca04bc59f8f2b168204bc59f80e502a22cec32f816b1672047ca29874d05fa200c33b416b81ca04bc59f82af0bde21cc45388e10bb6259c189845920ca234481f81a124ae0a4c10141658ada49320a8c12f11022cfa097c74d168204bc59c816501ca047c2fa928d188e17dc33e81d50fa504be0b280e5025e2d044398151251a1f4c2fb86990c360a64096412f96822cec0b280e51ce650dc0974165948a2d040b58b39158e2c3c59d85d7158e2d040b58b39161e2cec2f9930b02d62ce45a08ac7161e2cec2ba85f30b3a0d6cae987cd0ec2225c0218b2108ca3f92073c249061503960738b3b0cd61d340b28b3f02e22bc45a0815701ca2ce42ba820502a2291410387d3053a1c0434c82470c36086c2fb94b082f7))))) (q (q (q (ReplayFast.packedGroup 6 0x248433e802f0f9a1dd49c093170275086604681df23361e8c3e7878f0cfa401426980b906b608bc74a8218845f02348cd87a30f9e065a049c08d03be024c8cd87a30f9e1e3c33e900509a602e41ad86f5032e08660ef801f0632217c27080e48363077c00f832b02ae02e4270802f1241024e641801e811b06c443d808d0f9a1e8404a809304321d3c09d4219843219640d8887b011a1f343d081df012608bc739888505761a12117c22f012a024c3a78982845f077c00f832b02ae46ec0038e770d6508660d8887b011a1f343d081df003e0cac0ab8095012625c42b6937d0bd106c604687cd003e08bc0ef801f0656055c0d892a703be007c1958157058647ac23787750122025428485010461082e12986508363077c00f832b02ae082c10c91eb0606077c00f832b02ae55c49c981b08433126c00f832b060606c6048808f01263bec741819503323c44754902702d238ea046c1df003e0cac0ab867d0172065c0ef80070119065e0ef867d0a5a02e2046c80509ce256a011c20d00a9007e0ef801f0cf2077c0cb8091012a024c31b86630046212c435928d0bee08643a6402383be19843318637032e024404a80930046227444d91650a0217dca6388aa80470c5c0ef865f10f6007c33e81b104ae0234296802f0045095e0ef8637032e024404a8093118e234c94685f70433531c28041b18172077a0cbc1df003e14d4077c0b90cf9007e07787cd0f4206c41408973003e065c10c8282847b025404791be8433077c98b8126832f09ac28b83f929e61a1200fc7cd0eea077c04880950432253c145801f024e08f44a4401f812a023c8f192a704ba095c44f8339003e34d40cb42198f421dd410c428b8eea024404a828b057a0c5c14d42bd8eea22f418b828a8433077c04880950432466c4a68069230e514c4904219812202544a4918704322472140c2bd0f9a1e843a882811e5617cc04a808f0126516c487898307f6179c1ad856d24d621ea140c659011a0b0c8f192a70be6094c14082172a9a062441781830aee3d444c242bd8f9a17cc3ba8091012a454c25b828b062e22f414dd187118d0a2e0488095051506c607781b105350aee3ba8751012a023c15d894d0a52145415e42bb812202548c384ff08ee248401a893885371f3414d81df024e0aec4b842bd92ca466448642bb83be049c3e6829b110a1964aa687cd0ea2025404789652332516c48642a18bee4e0a14dc7a112de17dc049949327090a2e42f918710d506c60d880ee85071e848cd813a83631f340d8874d062e234c04681ff858619bc2fe41b18f424df44b740ef85061f343d08775036203bc47c81df011a024404a81ff0586478c98b88f5187e094c472919b10f6461c47788dd0ca247aa141c1df036219f433c866111c614b401788eb09c223720d8c15703bd03be07791bb11de150c048809511ea466c3d3894f0ef623748c381b081df03bc14588ef0506214a145c2070503077ca2d820481df23ac47a828b11de0a043e6877503fe17ac0468091012a2a5c46e918701de2392140c2810ff10a2e92891c923350a0e10688228503077c273867c84eb141495341df9112077c18c88fc827704ec469426b919e0c5c43b423da30e2472118c31910d508be18c887683ff22d418b885283bf22240ff81df0a3a02341fc894b2a9a19242fe41df902a25ac0ef895511120fe41179153124d08be09584e3235108661fc915283bf22240ef81ff862e23620efc535031224cc29d830f0d12203c05b9286836716e4abf41b191ca14a4475419f963a136459541939aa2351c30b8d56832311743fb411b82ae2ef2044ce8704d900d60178be1011219b401a82af14dd00d6044833908fa13bca8a81330cb600bc9c38375011214d433683691c4206745b5826b1f9e00d206bd09d04e502262968088811710842264089929e4e1c1ba835b225200bc044831901ca022c0ab8b46811706f40ab880d161a111405580ba811300bc9c3837506b644a429a815718a220344528c11189630ec2fc8172806f0bec4068b89150a01f45bd4035859a2962017c02f0cb6035c9c3867508fa2512017c0d7011619d423e865b225200d474c813306ee4e1c1ad8369023600bc01b852d0ae6253c915856323c602245de8ae50d1e26a42c18eef09ce1e4c7ad8b0718aa2ac2017c02f0cad046e23e83771d3204cc045865b1cd200d45e2886e806b13bc23e9515006a035c0459259005e44a433a847d0cb6148408d922b032214dc1ab81990a6624920c8c675006a035c0459259005e046c0ff82f90cb619d4045847d006a035c92c802f023648ac59991e30a42064463785dd099a44a427795430a5a09d201ac47d0cb6292c01a811a81af11f41ba9163000d022604480e481170b1408d808b290a00d691b803481931a0c10c8710806b033406584ef251a00d4309408b8196032432d92550a321a1483285ef08ae0b1c33a847d0cb615ac2bf40178fde06a2007c74d062e2352003c00700062154896884f063206c2003c003019a032c9468007246e184a003c6590bae0a84007800b05c206ca001c017000e000c5cb8e4d0cde009c29a8be516e202fa00bc00700062e5c7268303011617cc117801681130c5c06b40038112194c2bc85750b22163c001866f098a3b5c1599562800702242c785770aea194c003928d1e1e) (ReplayFast.packedGroup 6 0x1140088071015e4fc4296808702ad02c606280c7103102be008807127d6004403880b1017e02bc18c8bb0815f1f5c057831918160f5460a803503ad02be8f1825104a64a9c161948b015d02fe0088c3100e100460388011017e04b418b8be901c2297403f820d09ce53bc5f5412d817e0044058811511ee516c5e88bc109c204bc33e40bf802201c49f6876b16860c5c5f4856721ea2972008d48b0c2a02fc34485fd087e22ec008906d025a21740e295b900d10046344843f291607fc00840bfa91607fc09388410c9e192c336866b06160c3405c8249030a02fc668897f199d02fe63c8208808b01c44ab950919ba02c45f7884103fe2e4415c80450c9a193c32e866d0cd60c2c40682490ada524c3d187a9288201ec4814045817e21046668cdd12ae185434485fd0bee10fc45d8c69088a05043c6818b08b640f455183232776011466a418b92ae05c60ff8a0882831e043da854b0392261c30e40bf811e545a058c31700e102bea8d81850e3d01c659b8a43017e2bbc14e8071160202bc072824f0f5624bc2fb844116022cdc28e852d0606015c0588b1105d6419459740b1963e015c2798561031e4a3456240af95de1114a6184e109b62c4401a8b1e80e302fc59b8071015e19f430284e1163e44a458840af94861f4c34c852315de0a74436831515b6187c2fa80b3088202bc20c841d0692114a038cb37017e2bbc30a81710a5a0c0c0a0831515b64ce40588879117601c459790ef13d21f5a0a0c0bf02e211740c884f3131502fe59b80bf00ae07e407284e70cfa1f543c387bb0a8e152422081c9131502fe59b8b0100ae02fc07284e7121102fe59b80bf00ae01a4103886d0a5a14642798b1f1122137c598881303a62cba05fc0bf00ad04be3ea8787159502fe5888b01166e139433e806905d61f545978787017e2b1417f814103163e7205fc659166e19f43ea878710da19bc8d0812f0a6214b404780bf0806092a0a0cb371622139433e87d50f0e0bac59782d905fe050458f818ba34214b407241418cb212bc0a087491dc613d42cb954c82b306fc41e40f389ea03ca08fc66f012b19b404a41058cde025617f805f80be12dc04a405f812a14a402f92f9017a19ac2ee8a6a80bf0414335866f00be0cd419b86271c5e578a082c0950cde193c8c88bfd024e2b2418b8b5c812b0cdc0f2866b0cde017c19b866f0cd602f40828127023e056404a8cb482b30724335865d02b232bc768907282b30004337864b0c9e04ec0f381591586088c5204159862e2d5c03e8a5a823f19bc0828127017a0724335883f023e0254670411f8392041441f80e50c96193c09d81e7023d04ee6048204820b02f4337866b0c96190c406809520ca17cc29081db23ca13d40188159029643ac5314095865a19ac2ee86871cb9024e836853901b502462188bba811f14c49468eaf16d9016e6a98cfd02ce34fa018c0570062016c047847f062e01fc903801b1385023e519805b011a2884082803100ae0c5c03f80350a4241940eb8a19145e272423b94f91f35016e3dd8031823227c402d80b30a4600c41e891670b0a076c02b820300c617d4291811913e2205c4a588bb086232b202dc03107a2041402d807f128e481a018c093146a02441248a0b1466015c0398031145e462410687a30f1e023c9084031823227c415785ef102e0acc47085db00620c4c31784590316557a049c09100ae28cc1248073012a28bca2d8092812b46248e493ba812728cc30a8249011a28ac4fe8a9f0126203404a811913e2205c2fb928d17e902562f293d90651024e2b685f9128102460488a33023227c40398057062e01fc8f189c905fe02541578092812b04644f891e305fe17cc32c826f03421a12048ca33023227c402b8073062e01fc8f189c905fe0244049ca350ba239ac40640918bde2ccc15792ef1d7a09bc0ca8fe2811b024425b8091237628d404989fd011a28cc5108095141604ec0cb8e4d1019065e2398e748277288404a8a0b08e6024c04891bb146a04644f8851d13fa28cc40b835b1ea639d43bb880d0ec6421c2698890812b02441ba8091011a205c11c4091823227c40488095024a28bc08c89f103ca147404989fd1466282c1af813b013e06a40ba8529144256b47fc949a8277025404993d7201628bc4fe8a0b06be049408c89f103ca02342a180570276061ca6491df026e39e470b8e7b007208340ec413b93fa28840828f372b5902565198a2f023227c40f2851d012627f48b781a7013e05d409d8a0b0a5228840828094827704644f8851d03ca069c0ba916f013e024c01a8a3d143204ec23f95ca827728cc4fe8a21020a11dc1fd919f1f4502561af91c52935024e08c81f913e1023608c89f1011a049404980b322dd024e02b820301261e2c3b989fd011a049408c89f1146614740f2916f034e4b3413481751442454ca4d8a0a811b081c08c89f100ae016c03f808d01261e5438e81e52b6e4f944e4408d823227c428d81e50119024e3b58a2f1466081c08c89f113fa4d94505809180360732047c35b06be4e7c4fe408d8f7602ccad0401f811a024c10c890d003e1f343a8808f047a248200fc197003d023e0498219121a0254047875123a61dd40489163003d024610c8091012a11bc23f84ff1299007e0468093043224340ef801f0656055c4b283d50362)) (q (ReplayFast.packedGroup 6 0x24c09081c903c2046c06494bf027a2b8c407803525fe25740a9845b24f1054e0728cc518d6288c6718503008504f600e812100bf017c50440c9803a00b4090811b03c207240938093019a51bc06486430cda19ac33e88790f9a1f2c3ea87a10ed21e1c09e8cc519ca31ac67194b319c104f609e8b9d145a334ca5a8cb6827b585c62d8b7680bf19b4198805e824300749c8411b817200d413840c983c625ea016d517003b3abc00e924f152641ba00ec11b024200b400e80c924c5048609081db251a078440791e30066046c757809310663a6c93c85dd00d211b444f910314920f3c7ed83c88243046c9468eaf0cde024c85a83390356217429f81c51d2201a49bc91fd04c6048208dc5210cb619bc04980350f7626145718069038a442c0d440c38a5e41b4a4580c3178d024ea95853b0a7214d408d84b70a520c1c19c81e101b6024c0828a091e124a3414a85dd05da061c034846d1cbe43ac44f950d1d66206a08dd48b128e14d4294810502361a2417f91e305862e6c75580b904a606cca28865b09ea383a08dc105027903f605f802b023502bea5595ed122500ae2ed85f301fa194ca5594970be6176c057951b005503f62f985db015e03f429f853d291600aa07ec4b70bb617cc057948b0be6176c07e92e123762d640a5836b0ffd052e04881c50f7905169f980e4827719bc78b40e195a2088c527407f80fe15d4161912d0cb200240a585c480fb237c09d81451836308403e81530cb215d4004820502962bac10a8317175a0b0c0704153983204ec61080290f9a1e345758c1d277629b203ec07d28b6306203ec13b184200a43e6878d00fa0d6c8028c1c80fb01f460f813b184200a43e986990f9a1e344b4820724a230720a2cc2115d601f460f8317175a30fc60e407d80fa04ee0ab8c2080fb04ec53681451832001c575807d2b1105160a2900d18361594a188c20827704ec5364145841a2baa09dcc21237630648068c1b2be22baa090cae31eb100de0ab803680ff085455e400982a600a43e68575062e175c3b0896325c20d6c05c8009225a230c7f288be801302e42eb86730be607542ba8145027608540a5896302a60c5c004865910ae22cc2458fc705d20484953807f08f624140cd84f482a7258c9e485d502a503b656a8a3901da2b4a0a8c15102b72afc56a41538102081432c86730be6054c161912d23c64a9c8f581f50242221c93541538ed603940a88aff15fa2b5418a881c82a303942328447005103be9e38fe4805303bc017867d005214b410e414b842e0df410240f581ea49aa014c52d0cf2197c33e823b05fa14fc18b8869058606ba00fc01f0051051e00f85c88287007c2e1412f803e326a096c01f2071047600f8e5a819f007c43a406f803e4cca00ac01f217d002e74f80308013175c2ba95e10bae15d403795a900163dd400480cf2792169c0a38e4b002a10cc08e83750ad251b47bd95070e8a1aa40968097128624a474684d9167904b62eb806f1eea169c004801508664f2408e946d1ef6541c3a085bb06f20dac2ba95a9028e392c0e886590ce61ff40a18856802b15d42eb806f2b52051c7ba81d100120f3400a83c880df00242e3839908e9002606785d70aea19cc2e5936100de08cc004839d25c100261c993c9281e22341cf83a3001104762ba92e0801315d42eb85cb0cb20f3c1bc8b6900121ff408e956b029600c2067c0cf1ece04b2067c0cf0aea04ec2eb81d12b523dd40978f8125c200562eb81471c960ec42cd8f7f002a3dec21c8c62802b03ac21185d700da169ca83873d0e82415435685bb02a20b0c0ad8ca701323d5c7b680151e0505462eb85750cb219cc8f581430ffa025c20b8e8c82870b64084811d024255ac7718f031d6e06dc0af8142825f175c00580b8819f175c005812d0bee4f241cb83930b8e033c0008f7f0172160416c8f81073e0eb47b98e4b07ca01040758f7b186a0d041f7867d06ca1f4c39b87390d32406c3548e8f0c3504b62ba85d726c202e47c0839f25c1033e1d280ce81c3540442640cf81723e02062c35f041a07dc31e863f0b124f4424e407da376518c13a81d6808b595c0678254802300440228cdf00e300440228071018a176466a894f166e2a8c406831717de01f4296944105a62e44047950880fb2cdc551880d062e2fbc070853d0a7e01f4483950881c3322459b94170f261d9c1068cab288229c433282d120b903162f78011008a01c4a55895719aa403440680e10c6618bc23585f703c62cdc55194170f161e5c3a58317018a2e42070c29900fa203459b8aa3041a505c3ca8703048e0c5c61280c59cee2fba03ec95705565422038c0bf11ce176c80685eb00e2579c4068aa305f601f45c840af8c1a0aa431740718bb6054a022c071008a02bc05fc5eb0bb60acc832923712ce0c4c88e815111c102be92e80af251a18d401940af824e0bfc5978a1d100232947d6894f190901c602280af024e334c3b58071015e049c669945b040a081c5c7866312a2332c47b8c8709c219ec3e987010be608545508a09046a0a649358cd6815f01c459a866f011e0b0c6658cdb28e62a8450f800709ce0b7c6694071966a0c5c5f64045808a4fc49f7404582ae01148f182c30cde40349189562808b4fa459a4011808a0044057876b00e2055c00381d680e301c400893f0815f) (q (ReplayFast.packedGroup 6 0x1cc034820d07c202cc63d83de80cb003c32d8065000600c203bc6810cb6098cad0406580ee0192040c6810cb648241aa40779a1a35e4340865b0cfe01dc0b481c306aa0882032cd790d0219fc686807702d2019411040198cb60062024c65b0006012404481db010101fe6b882ff0d02196c03f80aa8103012401886810cb636146ee808105fe35ac03fc1c3029a532a024c0c9009201fc06d82b501960cdc75782fe81970cc46ee40c9855a589a060c0ab02d201946a140ab8cb2196c0b481631a7e07bc6ac407780ee357a052c03100e641d401440818d0219fc0b1815d1a363f745d1400f801e40ec15382ad1a3d003e040865b001e000c5fd400f810201245e4867f1262022417d800f0c86374429a845b20da1f846bc965312a637640da962b098634b4033800100760a1416d8399014a357c6eb84bf031902260248bca8103190c3248081051a558a040c0490202003c9dc895326be169c257865b07320c0cb118d291af237646ea84231cc616cc1c68dd31abe1cf40a786ad2ada4634b17400f8cb201242ee800e80ff190c8a1400f8a7e589c024800f0c8651bc18340779a1a058c6bc4023804606f202cc65b0005003e324809b013a032c06694971b7a38143098e130bbe003a022c1b50029010e64b8003800600b2003d4db0101000e02c801d043a000c2f78f0900b20074a4283031016001c091853d0a7e0ac405381cb0945001e001801d0606202c00385ef1e12016404a84f514d6376c8c780450086403436940439bb617bcab880770111001e02c801d000e176c43e4003803a000c021807f16bd010e02c80290f9a00743ea87870fa61a643c680ab008601f424783190a8e1d3458a8445159e40141608afc815700a43e68003262e4a9c0ba8775242e0042001c01d00062b9401487d30d322b5c34780c1159a0d6c055820712d202c60ad83190a9902ae01487cd0f1a2b3c9289082800702ac02c801d290a516c10281870606085c09b8ad715ca26a40018151025603ca055c059003a521401487cd0ec202aca2d814515ae2b944d48003002249240a840ab803a00a43e6876115ae1a3c4d480c1002211cc0bd943f02b5016602c80c9005a0384055867f0c921474296853120ca0254344946f004e3c3c149903d280a0552055c0c9005a038428e852d0a62419404a8a290a5e0324294802d0a6202ac058801d01b64a3414a953881c314c4294906d0a5e02ac40c40c98a3a498a02cc02d1e1214c429791bb0a3a128c9a7925d0092077406d8059014e180a055c01d0261025606480250a52046c04a866f005a19ac40680f9012619b4a20864f006202ac0958cc119720e3c1a88c5e815700b40188871062e1d943af87a5285e04fc5d48b6501ce524a04ac0950cde00b4335880d01f200945688b470e9a02ac0de84670bde25ec15785f70c12293a055c66f005a1d3407c8b470cd620340128529166e17e41a880fc812b19bc01680f9004a14a433694410cd62034064865d0c86038430a8095168e2cdc3a680ab10f203f68db81731619025601693e7005a2034049852901fa0ae480e835f10f2025463a40e1804a190c7d3866f005a19ac012811f037a119c40685ef05f6038408b411f804a19bc016852901f219b4a20865d023633e46798ba9146e0ae4197411b804a190c9a740fd805a2f8a07cc76b004902562b682b90f7e1e9404a927a819300943b580250a5219bc335866d01922034a208b1d1702325c1698a90819319bc016c01d02ad00963378025005a055a05fc05f067102de02f8336812b0c6453040938aca15b46784025812619bc04a8b1d004a06f405b80fd168d02de2f78a4f0cde19ac40680e10cda2cac56885650e8e2c3422f8ae100020bec157897b0e9a17dc3044025812a1d34527866b101a19bc5688025023e2bea04ac66b101a19bc3368095016e02fc6598b9928b631b418b811519d624cc2fc856d2732333205fc095017e02dc04980c9096e328c336938f00221114a35831701f1032605f80b70cd62034049866f0cda19743278933288203246608c7519ba1114a4a91aa819317e42b680c905721ea43e087a30f3249eca6c88ac81932e2c5c88db916f502fea2d8094816f025405f80b7194102fe04a866b101a19bc336865d0c9e02fc5d48cc3057211c42e68cf90ada1ea43d1830b1266516c1248cdf248631da05fc095016f19bc07e4095812a02dc9aa8aaf0cde2e7c335880d18e202fc67980c912660042064cb2319e102fe9aa8f3527cd02de05f80c9152219b454d82b9012602dc335880d0aca197432040c98cd6203433682d3288224cc335880d05a6032423893f4819319b49c740bf8cd620342b280930cde19b43218b8117161d1c43c8b7a816f2a1404ac64310f1024e336814880bf017ca45866d08b605c202fc05f016e4a3202fc0b700be1a2200ec0c9012a024c00e80bf0cde4a3400481ab004d03260499390812b14b40164093803a00b42a99064805b00b45048093054e0254344946f003a00b405f88970c25024e04a802d01262b8c9c84095812a00b600e80bf01260324004802c8193001c00e402d96e2261200ec01d03b6048200ec0c9005a00740938093027a046c22084310a8200d47f48152827b0324220801d024e00b43dd8093023619f43e687d50f0e151c662817b00850326016801d024e) (ReplayFast.packedGroup 6 0xb946f381bb1acd0206007867f00ee09cc136840901023664700803f1ede0122040c0811b3e381c01f8049010b43548614081a58e09f430b8055048a365c6c7869505ca36440dd8d5880f3169c00c800f0cfe37346e48d0b0b7e16e40758dc51b9e02040428d2b04da4b1c6df82e51b82357414481bb028e1a5403c8dc2810b003c6e68dc901d6020433f809f04e50206007865900ee43bc1078dc30072087c69540798812371a03bc06121dd01960fd80912b85012612282dc8033012400c83bd1a35006602480890b4e003c322864300320e941de85cf1bfa50e46e68295048a03a48ae869f0d4e1cec38a95071c0a02743f380a51b0900660248019077a3672024c0890b4e0064007865b009201946c68d051b3a36546cd83b3009a364c19f80770d3e1ceca83936b0712365c25784b1085635646cf85b91b12090c0408a7505b211743464077801e363407485af214636240b38d8f05fe0b946ac40658112003c32180651a16346c03b823f01be341a03bc0651a360ecc68880890092344c0078d0b0182169c322864300ee174c68396130dfa1d14a83936b1a2a12c4249809d19fe11a406540778c86037a032c0490112169c007803f00ca37146fe8de3048a03a4041869f0d4e40d438a96131b5616e46ff80791b76026c14887e7211635f2032c03f011201242d3800f0c8a190c03b83b31b9a37ac2e79439048a03a403282950106040c34f873b0456541c7024077807e019c04480490182169c00783cb00ee37846e1824501d2020c34f873b206a584c6d485b91bee10ac35d812f092615646bd4077807e169c007833f019e370403b82411b7e368c2dc8dcf08560e243a286a90efa35dc04280a1033a351c2ac8722810b0a24215800f028e45b40dd816d1aba351c08890f280ef00fc2d3800f010a1a7c39d9035071201dc2158da30b72373a042c00f01061df404280a11aee05b40ce8d46819f0cfc01f85a70c86091407480830d3e1cec81a9507071612c4249846900ee033c06fc5b90d11033e32286430ba636b46ad809d0197071c74d40c18b4e003c7078d191b9637ec1d9803f048a03a46f98083067e1a7c39d9035071210ac70885b91b6201de0f6929a8093022400c83a71a3636747078399009236742ac803f001e37341228deb00ee3612055cd111a263414a858d068143003c07480df1a5502263218179086200640078089009a02846fa8d1b1b9a36746f580e9048a09ec05581030ab211b41f680830d3e1a84351873b0e5a1ab439891cf1a76235c702834106c6030426983a51bfa30cc1cd9507169a06ec0dc866528b10306340867f1c1e125c0ce8ba28157003c0508dcd1a3600646ce824501d237ac044804d1b0a020c3538715211502960078dcd211637aa050c6590bb901de0b79092809b01dc688804d1a0902261ce83b30032003c68d8dcd1b3a37ac6fe80e9048a00fc03287e70ab23b0c04183ed081e1a8469d86ad239d019668d803f001e3734122827b1b0a06d403284271c0a1024aee8d3a80cb346c0078dcd01d2033a00cc089001e1a0432c865b0cfe00641d383a52c1a346c6e68e0f008203a40328ba322fe36cc12182790b5e1a9c38a91fd022235ac14f81670231019600c83a7074a383c09484af1a3605b405c80308033019400786810cfe029405583cb1b9a37d46fe8041067e02845d180191ad603246d980c10d4216ba064c00f0cb219fc0f982e5258e3af2060c00f1b9a03a46fe86810cb636cc12182871c2603046de9109254a0b6408490fb1062532a060c65b02b2000c6c28169006102860078dcd01d2196432d917f1b6647f42d781090d424a943568dbd0142097469d4019801e3734074815f1e421a7c365855501820b644ac84af0031030606080c926ea36ca064c15f001e37340748f210d3e1b2c08591611bd503063228643287220ac2e740ab80ca003c32c869d0bba02ac09c82ff06060ce432186491c821f9a055c6590cb607bc32c80650bba169c0558d4d1a7e010417f800f1a8e0b6417280811a8902ae32c80650bba1a741de800f0c8a190c17f830301560b9419c85d3020606fc74d40ab8cb6191c35e8d691ac2125c0b680b91415029632c8d131a360ef49bc8d19014a33fc0558cfd025212bcb2240ab8cb2196c0f740a58cb2196c258812903de33f2032c0651ba60226030800f0cb2196c33f889f22e60e0420780d680cb003c32c86450c86196c44f8dbf1a1a01046ee85dd074e0ef42d38dd51bb6019400085d3048616bc817869f084e1cec6eb936b095e29d422e8e6480cb003c6df80e90d0219fc63080651bbe0884215816d22d9020612182792c9a16ba03fca9106be2a1203bc041007e364a007d03b001d019602e90ee80af343c8b68de08093196432d81a314ea124c1068ec51971003e321845b0d02196c00790270359003e03b800f0532190c324806506060bfc19580491ae234146c881b500ae02948af821b007a0be40408d4280af35c403f80c08093012403b806505fe0c0c007865b00ae016404480ab0192032c0cf4089809201dc032830300b2003c02b8089001e0c0c17f80c90cb6032c58e8b2b161a1f243a340cb8cb608345488a9b150a04ac238838f156d032632c8b47062e07fc5ff40ab8cb6134c0c881fc81130f848f08d831a3202040b18d6880af196432d803100ae)))) (q (q (ReplayFast.packedGroup 6 0x3184918826c8073003c00689ff0c2a02040028039010a003430a800f1b92361c6e34039801a18540078072800b04a400786590072001402086031b8637c46d48def1ac235340ce842104f2059c0378d7a807f003430a800f00e6003c4ff800d0c2a00fc042c8291b5a361c6d74081801e27fc0268081010a01dc041869f206a35946cb8dad2cde3792040c00f009a003430a80739b8620a46d44023801e00343ee83a1075617644ff867f0c6201e432c865b0046438421a889f009a01dc04186a90eba020453a800f13fe013403b80830d521d74040800d0c2a150c0398085011637c2042c00f13fe01dc04186a90eba003430a803f1b0e20a46d740739aca059c0394081801a18546f98e091b0e380a03cc00d001e19fc0e384cd00f21f7431882f7004501e626681c7001a1a04321867f0c8e11ac23383a7015d0166121812c80ab003c6d382431b8100fe0068615001e3724685817f1b8d008e21e91168043003c58b4019801e27fc0788d0a801b008c00c800f00b2169c006803f0042342c6db8da313fe1bcc81a869f001e196432d915d0106363401c803d26f204dc6a34021807e003402c85a70046006400786590cfe01e49bc8ebd004207ac04089ff00aa36bc13c961120ce40d4389869f053e0cac0424055801e27fc33f86591d7a07ac010937900aa169c340865b01120cac04f8083007a04dc6a28ba3032606942db8d4e813f1a7c35390350e2a584414f82771b41022633f800f0cb23af40f5802126f2169c042869f206a58441818000810b196c041803d026e58ba040c00d0cfe003c32c8ebd03d609bc01f805500b2169c01180191a2e341c30b96111a36347437e85b70e8a021201fc00d00b2008c00c800f0cfe01dc137803f0102345c6838d0d1a12346c13c80f10b4e588c17f832b05b2317437e90670e8a1c4c15186171a3a16dc04240818cfe003c32c8ebd03d609bc44f93790cb6090c6d78da1010207bc6a2816d02be36c484f8d5a810309dc6d985a70cb2196c0408da92bf21a7c35487050e761d7412685bd1b5616dc1cc83ab1b6a36c430b932d02c202e46508cf311d2330a040c6590cb601aa01fc00d0cfe003c32c802300ee3af40f5826f113e016400c865b1b92342c6db8da31b7e27fc6e6803f1b8601ae0598a48807f169c0078041007e37142de87432036101a01fc27f0b4e003c2db83ab1b9e372c212803f21461a7c382903500d6421462e83211b8100fe00786590cb605b40f78d46801b0064007803f03ea09748b9803900c201740068dc91a1634ac6e18d4713fe446c1fa8dcd1012362c6e2816d0756372a006c00d007e07d48b9805d00c200e412e80590046006400780a30102090c6d78d271b5235146d9911b07ea1ad44048d8b0eba36ac0b6932d0b6e0eac7084081801e006401f825d014607d48b980610072016468b8cfb1a22446c1fa8d1b0d6a20243ae8d13265a16dc68e400d807e097400c81f522e6018402e803900b2008c0078055001a028c0408d1719f6344430b911b07ea346c68e88090b6e344a040c08101a634da040c5a70c2e02046fa8da91bee06942db8dec8103169c116869f0d421cec35685bd223634ec69e85b71a6500360078dc91a1634ac0068dc2807f003c03c8dcd001e01e46c680231b4607b4685803f003227fc6e4807700aa01642d3865b22ba08a4109869f0d421cec81a86ef044e4a8c108961501a20ae42db8a911b8a48042de87c50cd211c41a2901c80f3008c03b805500b2169c00c800f0cfe01e40408d171a0e185cb098d1b1a3a1bf42db874504e6021668995070b7a4282040c059004601dc02a80790b4e0064007867f13fe02046d786171b6636d42db82731b56457434f873b218616f46d684091b51020602c802300ee015403c803f0b4e24d4b0940798b4e008c00c8d051b1236640d286171b2a36742db8d9e80ef01dc03c8d050486362203cc245072901de0078d0b1b1a09046d140598046006400786590bba346c6e68e0b1b6627fc13c824300aa185c709805922f6381403b8d9d02fa457416c86a72c3e1c54195829e80ef097469d8b19211a105a02cc6590bba003c6e6824313fe1a0432d867f1b7a07c402b805900ee0b64884803d03de2e8a03bca4f001e3734b0f832b062e1c1a02bc00f0cfe09b2011c00f0cfe008c918804984da003c32c867f03e63af2011c02300f2006432c85bf0b8e346c7058e1300ce185c02a82451bba367403b820f019237d469d8deb00ae35aa011c0790b4e006400786590cfe191c0248d1b1a2e16e468e8617037a34340408077076e34141368d1900464b1c67982e50d7a02e2040cd170c2e09f468980f11a2216f43a1871506320a8a024c0790032196403380491bf237f42dc8dff0c2e01541228dd51b2a01dc10780c91bda34cc6f18d6300af0fd40dd811c809301e42d38019001e19fc02b85b91c160f2403b82731b3a102401f8049010a381202bc0790b4e006432c80810112015c6fb80410b7a1cf43a286ad0d52446c0248d3d041e367a02bc00f003227fc03c85a70cb2185c02a824500ae363c6e9820f022634b202bc2ff0c2e196417280571ab2358410781131a41015e13e84230cb2027c6c880571bc2083c5c68d2e813f09f403381bb023a050c0a3869507da0cf4a578dee8113003c4ff8e0d1be209f40a38dd905fe) (q (ReplayFast.packedGroup 6 0xbe001802f00c20c0c2d5800300ce04cc410805d005e02e403080290faa1e1c02d806b22c605ac4a7806da34206f2035c20d14a9019e02e800300c200a43e6878d2b9e0d6c802806594ee1d3202ec0290f9a1e342c5835b00ba000a030c0290f9a1e34001805700d2081c2c5835b00bb573c5678125064900163a6908306320014626405b803a01740ab80290f9a1e8405a805700b5017602b80b080b7320c607405980d2015e3dd800280a300ec00840138ed6147400990271fe645bc77580510b69004e0f28339054e0ab492781e50a3a007c13381a9002602443cd4013855a0a9c28e81e5003e099c0d4852722de3fcc132801509e213cc5b3801305fe023c0bb4013a2de3fcc0f2882100d202340098d75040e01a400791b7041a01fa007cb4727ce25d49ab800f00a714d429d805f00a60ce2007d357001e339c02b897519e233cc008801503fe31c402f8b9f088a0ce415682a7155e2c8c406866b0d12347c2fb81410eea2e4a02bc2af017e4d5a02ad00d0d1220342fb8a86801f14a404780c3001e00445cf880d18e2017c4688cf319e22c8c5574053860e0414a37404d888a4a9c0ba91ab262e0042021c7bb008501260068593225a27ac006404786320116617820102ad0016002884880830014500403f800a144201ec005138900ee002918e80730014ad84037800a5532019c005225d008e0028936804313eca2f8548803f00143424015800a21e2007c0051f4d003600282c30cde478c1058656800b001433f800d00a645cc0fa8b60801b19fc0078273204e0016002801f0072192400680f70041003600780051b8200e46d382791a1e03a402a800d0c2a196432d832b054a1c4c35185af22ba00f46c881ef1a9500163248015061a00340078005066a006601982fe800b007c29a800d004645943108019095e005401c8005001e192407b962b05f627fc6ec8dbf1ada00046ea8dd7084209ec0dc805880470034007867f0c6611ac00f8659098a1a74437401f802a003400286450c8600e4869800f0d02192432d867f0c8e007c235846708be2c9c18680030d12008c40689810bee188430681e30a1e1c3409d8071067200dc18d8a8718b100de006801f0c861a243108dea8047003400f8467164e117c23586430d122c94a5d401f806e008c007800d067200e430a8d232c460c0c0338dd91b7e37440008d790842090c00f40378d02191c00a80230a1e0034007867f0c6210fc0028fc10aae18341e38af703b9008e006800f0cfe18c421f80150072001432d809d0032183429d852901b6037401187eb029213d47048d191b62372c6fd8de91a7235bc1218279084606e45b74023801e003433f8631013a10fc00c853b0c1a036c29480050cb6041c2048c4280330034007867f0c6210fc00a86590c920fac186889f279609b200ac0150032102428581c501320034321867f122602a4a5d4019802a142c21b800d001e1a0432c867f04e6035c44f937907c6220ca8140158072003c00c8023006e01dc026801513fe020c354875d007d005600680150082190c01d4037801a00540208023038a190c01b803b8c421a2201bc25d001a003c33f8631101e041c32c9379000a0f1c84f800d001e19fc318868104ba106c0fa86450c8600e486986492abe0be402f80368047005402083b30d02196432d867f0076008a020c099001a003c33f86330c5e11ac1498090804700e403b835b002a0924006800f0cb619fc1d986310bee000c0114019802a00e4124800d001e1a0432c865b0cfe346c00c835b076618c42fb8003004601dc01dc89f04ba106452440238cb22adc9fd8aae8033003400280391a363454340865b0cfe344400c80770156347431084131a2e000c1f78a84803300340028d13001e342c32c825d19f6180c071804722e20fcc02e86af101233f43998d17064e0ef468c4015801a001401c8615001e19fc02480151a16344c6838d151a1e01b413c84271a36015c31080231a2e09bc6888019032a0fbc0228d02802b005400680570047003c32c865b00c2227c0358602802b019c006800500721854007803b008227fc1e3805b004636ac6d48daf1b4e36b4211827b07de00540dd86011ab5016e00283c7001a00e430a800f1b9237146e18dc11b6e371c6d1842304fe0fbc00a81bb0c023572020c1c5001a012404c846b03c500ee01e8041007635340cc8d30809302640068039001e19fc318846b052e024201cc6430d120034039846b0c920a5401c809b00c900e6007867f00910016006800f0cfe00e42ec83a70c6201bc0028039075634641d38d17001e1a04324865b00b6340c2b0854506723c4cb1580f7268d016e0e0800d001e19fc01c83a70c621764321864900b60be426682f72c71016e002800f141258aa01ccd1b000b0014b06800f000a0e9c6e68005074e00e4006800f0cfe0e9c3178295073a0e945bf846b0876060477940399b660104011c00d0c2a20a2010c2fb1ba100160068615001e1f741d583a100460e440028df31c12010402d802102fe00e4701405b801e372c00687dd0bb2185433f8225105236c2002c00500460e4401cc5351f99001601184af001a003c3ee83a1075601e40398129001e27fc32c865b00721d6c35180052146020c02d81ef00ed00160068005009901ce007800d0fba176433f863100df) (ReplayFast.packedGroup 6 0x193c32a830f007e060c0428001000a016c00782fb12c24d7c0808039226e002a02dc00f01b20a3c17d933527fa01dc2ee936725e6397202ac12b0061014e71e8080809f13f402a40018be6007c000803c805701f401a8044800300ac000404787ae01cc03891450ef201bc3a987ae8057522c4208234800300ac2f9800122a602fc02f8095291651bc0278307207a014c726400180120014015805b000217cc06680d9018e011c93580768003001402d945b03d217cc004802b0002025c05680a7006e49ac03b804701aa094499a8837072220e2000c05b28b607a42f980370012001401583030001016ea2d800900ab0c6402b400187ae168c2f98b891d86488c236926b046e3d7c07f80011c8a090c04040479a3e011c2fc831900b5011e2b68db9008d014e0e295b90671013e04a86888023143c008404b8a760042021c539002100fe0c48010807b145c0084027801e009a019c08700f50086a4b85fc80130054004401b89ba00c2004c0330542003c0de80590042039422280050012000c2b38063007a54cc3d387550f0e1ebc1ad806b006a01746dc801100a6411402584d312ee006a01ec00f037a016401080e5088a00141e883d70022481c98b853508de010c02e810f006100ce00781bd00b200840728445000a0024001856700ee17e405d8ac1128201ac00883d124810086004800300b2001400781bd0a52004401080770bf2059415f87a700821dec01a804e80430164002852900220f5c004800300c64e0c2fb86112a661e8c3b1852d09560174269807928260102004c00900ee0a842f98021006e0392010c00900ee19ac02c800f037a018c222802100be41b419c946f055a0c1c0a08d1f0a761dd40274021801e06f402c84450a86002403b85f3000a019430e87b50ea21d840108011278e0fda010c535261601740198040801301640048021012a003c0de80050bf215b42f9803d00862c8c3628011007e039201ec5a7001e2a02010c00f037a00142fc856d006a01746dc80208067068c07740258be603d444b4019888a0162007c01906560094019894f0bb600f40018011000a01c4862800e803300644a7807d012a00cc02b803d002200142398054804b021c01285ef011a18b4319860b0e7e14ec041808d004a17bc316860b0c661cfc29f81d7056217dc84a802b201a253c03f82b702960c3c002824900cd01fea8d81e2804b4034012853f0056546c01e894f03060adc32782c3061e1a2412485f7000a019e03b800300fe073c0339396804b020c04780d92a3219b401294470a81023ea458ec6811b00ac92e408b8a6a0042044c31700b1021e00c8074810b0b2c31c40838bde00da00cc8d1017a017c00c400f86320162001c003001d015600180548103000c53d407f8006024a005c003001500c6001803080f7000c2e6404f8006013a03cc00300f501de001880c80eb000c5de407380062292038c003116101be00188c880d7000c8db406980061352033c003288101960018f9880c7000c445406180062f9a02ec0031655016e0018c5280b3000c586405780063042026c00318ed012e0018afa8093000c573404380062b42020c003163900ee0018b74805f000c5e6402d8006301a014c00317b5008e00188da803b000c534400d80062a12004c003149d001e17f80b6800b000c3a693a3000e002428e80230ed60012004c003000e1d344c48009001a001447b8095063231442fe83390d12194c16582a72316175c459400d80061d3479a93de8013000c3a6805f27bd001e001851703121d3401d93df00be34040d440058006003c0028c8300263142002c00319f233ac00284370862018c63a84450022031c4c480d91a3e330423b81d7174e043c0184005800600443a68989002a31d418c8c5100be0ce4191830722a614fc55b8c9f00960432001c003000a00b400e8035010e00ba002c005005a000c00382c3225a0c340c2837f0019001e00e876b0289001601680290fa61a64001801d000a00243dd8007040a010418a831901da2b92004c0051f8a000a003c003006a0074016800500121eec1028041000e2b92020d12d0091001e01680290fa61a6400e8bb9000e0c5c574905715e9001e5db9057175500160018035017200b400e80050082001c5798043062e2ed2021cc49006a309c248804d00863032003c003006a02e4016801d000a1a3c18c8fc9000e01343dd8b048083253c001402f803a001434740218b2a0042002c7d700521f343c68003000a11fc241852100ba00bc5678325024a008412f826923c601d2017c057040e01a400180050a4201648aa84a1040e21bc14c80970fae44b432a805d0bde193402b847f008211f405c80290fa61a643e6878d00b600bc80288610c3e2b9202cc0050caa000c103805d0bde193402b847f00821f5c01487cd0f421dd4008846f00b6160402c802f0ace0f5c7d1924302ea0c0c12483111ef60dcc2ee860f0e4d00be3a687d7005e50dc841405da2a6000a017c05b0fae00a4001800508fe00443e687a10f9611f4237802f0ace0192017d2430e9a0c6416780450cc21a4a010c005000611f405c85210fae00a43ea87870f9a1dd43c6847f002211bc928858b159e0d6c1928319024a12b402c8021188100163eb806100521f343c6800300ce04d4099802f253a0d6c80292f10009))) (q (ReplayFast.packedGroup 4 0x124011801d004a000c02a80c480230014000802f001e00b408a8445009201840088003003a4eec3c6801b15190046030811520ca23dc01e806928ed003634c857100ed002e335807680130d7c001400781ca00640de4001802a001c953803f02ea19bc16180210002000c0028567001e4cfc34487a10bee1ed427e8057009a400c0064007800e522c0008003000a0024007800b04a2004412d8259006e00540138017003e00fa00bc00b0022096c01b948b04a2096400a8027001e000400180050012007c01e8016804f00140048001000600d4290802b007e005e02180168023005400280090002000c0088027007200fca50830c8073000c015c567063200ec02b804505720f5c3348e88804f003c01a852d0116007e18c805700fa0d7c0234011801609240008003000a159c00485f70bc61e9c3bd801102ea00fc18c803b00ae4e6401c40118002000c002800b0bee0944a458009061a19543278027005600f4008804b003e4734a078e9b04c2097c91f8b9501f60f2418085b900a500ae2b382490bc61e9c3bd83190076015c9cc8f53005500e6a4d802a8017000400180050ace0024187830b02ea00fc327800b24f200e2005c30b0c9e0c3c01f81750002000c00285670012002c2fa80398d1217dc027400b859241e401b830b0ca6) (q (ReplayFast.packedGroup 3 0x52418b8059000e0104001805128ee0012001c5f30006280c002400980020044000801300020c5c0058041001e00342a1800700c601640458473000a3d4c73a877900ee1d4c012800907ed002e00080350016004e18b805c80170004044800b001a00c426e8001001e0c5c036400b8f0a1a640068001001e0c5c0de80050652003c00581bc80230c14019400b8bee17e40058688801b0004006830500e90036006801301c9003618b8001800201d40098001009200bc007802d000a0454222801100ee00343b287850062005c014803500c213748d040178256138c92482f1007a41940014011800200bc00880350052) (ReplayFast.packedGroup 0 0x540068009095e002c2a18001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36234 : (runProg 6 (evenMask 217) (s36234,get4 s36234 0) p36234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h78 h84 h86 h90 h95 h100 h111 h117 h124 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4018 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z4861 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R Z5577 u117 117),Z1952,Z1952⟩,⟨Z2848,Z6654,Z2848,Z2848⟩⟩,⟨⟨(R Z163 u36 36),(R (R Z4300 u90 90) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1143 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z5758,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z6961 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4515,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5365 u90 90),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2321 u47 47) u61 61),Z5966,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3512,(R Z7358 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z626 78),(R Z4704 u124 124),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1763,(R Z5471 u124 124),Z1763,Z1763⟩,⟨Z2560,Z6330,Z2560,Z2560⟩,⟨Z3759,(R (R Z7764 u28 28) u52 52),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4138 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z4881 u76 76) u124 124),Z922,Z922⟩,⟨(R u7 Z1981 7),(R Z5615 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2910,Z6750,Z2910,Z2910⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4342,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),(R Z5169 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2166,(R Z5786 u124 124),Z2166,Z2166⟩,⟨Z3352,Z7078,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R Z4575 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1565,(R Z5383 u90 90),Z1565,Z1565⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6034,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3579,(R Z7512 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z693 78),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1847 100),(R Z5499 u117 117),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2610,Z6402,Z2610,Z2610⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4178 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R (R Z5079 u84 84) u90 90),Z973,Z973⟩,⟨Z2030,(R Z5634 u117 117),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6840 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4386,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),(R Z5317 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,(R (R Z5812 u117 117) u124 124),Z2224,Z2224⟩,⟨Z3390,(R Z7186 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z503,(R Z4614 u124 124),Z503,Z503⟩,⟨(R u1 Z1666 1),(R (R Z5401 u90 90) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u111 Z2449 111),Z6110,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3647,(R (R Z7588 u28 28) u95 95),Z3647,Z3647⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4800 u76 76),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1863 100),Z5534,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2652,(R Z6498 u95 95),Z2652,Z2652⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4277 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1112 86),(R Z5109 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u100 Z2069 100),Z5726,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z3021 57),Z6890,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4434,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5335 u90 90),Z1369,Z1369⟩,⟨Z2254,Z5838,Z2254,Z2254⟩,⟨Z3446,(R Z7253 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z550,Z4655,Z550,Z550⟩,⟨(R Z1733 u36 36),(R Z5427 u117 117),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2506 u128 128),Z6202,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3708,(R (R Z7695 u28 28) u52 52),Z3708,Z3708⟩⟩,⟨⟨(R u78 Z798 78),(R Z4827 u76 76),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1899,Z5553,Z1899,Z1899⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6570 u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4034 u76 76) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,(R Z4865 u76 76),Z868,Z868⟩,⟨Z1957,Z5598,Z1957,Z1957⟩,⟨Z2858,Z6674,Z2858,Z2858⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4307 u90 90) u124 124),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u7 Z1149 7),(R Z5149 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z5766 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R Z6995 u28 28),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩⟩,⟨⟨Z387,Z4535,Z387,Z387⟩,⟨Z1461,(R (R Z5369 u90 90) u117 117),Z1461,Z1461⟩,⟨(R u111 Z2334 111),Z5982,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3522,(R Z7409 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4716 u117 117) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1788 u36 36),Z5478,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6350,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3763,(R Z7825 u52 52),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4150 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R Z4886 u76 76),Z941,Z941⟩,⟨(R u7 Z1993 7),Z5620,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,(R Z6762 u52 52),Z2920,Z2920⟩⟩,⟨⟨(R u78 Z288 78),(R Z4354 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u86 Z1212 86),(R (R Z5176 u84 84) u124 124),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2185,Z5793,Z2185,Z2185⟩,⟨Z3359,(R Z7108 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z454,(R Z4584 u124 124),Z454,Z454⟩,⟨(R Z1578 u63 63),(R Z5387 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z6054,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3611,(R (R Z7529 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4785 u76 76) u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u100 Z1851 100),(R Z5506 u124 124),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2625,Z6418,Z2625,Z2625⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4254 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5083 u84 84) u90 90),Z1023,Z1023⟩,⟨(R Z2052 u36 36),Z5640,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2953 121),(R Z6844 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4394,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),(R Z5321 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z5819 u117 117),Z2230,Z2230⟩,⟨Z3417,(R Z7205 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z518,Z4627,Z518,Z518⟩,⟨(R u65 Z1692 65),(R (R Z5408 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6130 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3663,(R Z7592 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z758,(R (R Z4811 u76 76) u124 124),Z758,Z758⟩,⟨(R u100 Z1867 100),(R Z5538 u117 117),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2660,Z6514,Z2660,Z2660⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1121 86),(R (R Z5113 u84 84) u124 124),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u100 Z2074 100),(R Z5730 u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z3034 57),Z6894,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4442,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R Z5341 u90 90),Z1377,Z1377⟩,⟨(R Z2264 u36 36),(R Z5845 u124 124),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3471,(R (R Z7263 u52 52) u95 95),Z3471,Z3471⟩⟩,⟨⟨Z557,(R Z4666 u124 124),Z557,Z557⟩,⟨(R u100 Z1740 100),Z5434,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u57 Z2515 57),Z6218,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3716,(R (R Z7734 u28 28) u95 95),Z3716,Z3716⟩⟩,⟨⟨(R Z809 u76 76),(R Z4832 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1922 u117 117),Z5560,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2745 u61 61),(R Z6586 u95 95),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4040 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z885 u22 22),(R Z4870 u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1966,(R Z5606 u124 124),Z1966,Z1966⟩,⟨(R u127 Z2869 127),Z6698,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4320,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5155 u84 84) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2136,Z5771,Z2136,Z2136⟩,⟨Z3321,(R Z7020 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z415 65),Z4544,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5374 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2377 126),Z5998,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,(R Z7424 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z651,(R (R Z4755 u76 76) u84 84),Z651,Z651⟩,⟨(R u100 Z1793 100),(R Z5486 u124 124),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2593,(R Z6366 u95 95),Z2593,Z2593⟩,⟨Z3780,(R Z7838 u52 52),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4159 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R (R Z4896 u76 76) u124 124),Z958,Z958⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5625,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R Z2928 u128 128),(R Z6796 u28 28),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4362 u124 124),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u86 Z1224 86),(R (R Z5183 u84 84) u117 117),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2198,(R Z5798 u117 117),Z2198,Z2198⟩,⟨Z3376,(R Z7131 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z462 u14 14),Z4596,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1649,(R Z5392 u90 90),Z1649,Z1649⟩,⟨(R u127 (R u111 Z2437 111) 127),Z6070,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,⟨Z3633,(R Z7555 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4790 u76 76) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1855 100),Z5513,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2642,Z6434,Z2642,Z2642⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4262 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u86 Z1051 86),(R Z5089 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u100 Z2057 100),(R (R Z5648 u117 117) u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2961 121),(R Z6879 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4403,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1294 30),(R (R Z5325 u90 90) u124 124),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2239,(R Z5824 u117 117),Z2239,Z2239⟩,⟨Z3427,Z7220,Z3427,Z3427⟩⟩,⟨⟨Z538,Z4640,Z538,Z538⟩,⟨(R u65 Z1700 65),(R (R Z5415 u90 90) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2482 111),Z6150,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3672,(R Z7628 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R Z779 u14 14),(R Z4817 u76 76),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1871,Z5543,Z1871,Z1871⟩,⟨Z2664,(R (R Z6534 u28 28) u95 95),Z2664,Z2664⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4287 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u86 Z1127 86) u94 94),(R Z5119 u84 84),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u57 Z2086 57),(R Z5741 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R Z6899 u52 52),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4450,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1389 u95 95),(R Z5345 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u100 Z2273 100),(R (R Z5858 u117 117) u124 124),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3495,(R Z7281 u52 52),Z3495,Z3495⟩⟩,⟨⟨(R Z569 u28 28),(R Z4679 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u100 Z1750 100),(R Z5439 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2522 57),Z6294,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3732,(R Z7743 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4836 u76 76) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z5566,Z1928,Z1928⟩,⟨(R u126 Z2815 126),Z6610,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4126 u84 84) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4874 u76 76) u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1974,Z5611,Z1974,Z1974⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6726,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4332,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5162 u84 84),Z1182,Z1182⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5779 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,(R Z7043 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z424 65),Z4562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5378 u90 90) u117 117),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2386 126),Z6014,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3568,(R Z7472 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4760 u76 76) u84 84),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1799 100),(R Z5492 u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2602,Z6382,Z2602,Z2602⟩,Z3786⟩⟩,⟨⟨⟨Z35,(R Z4170 u84 84),Z35,Z35⟩,⟨(R Z967 u84 84),(R (R Z5074 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2019 71),Z5629,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z6816 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4380,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R (R Z5190 u84 84) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2216 111),(R Z5805 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3384,(R Z7156 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z493,(R Z4607 u117 117),Z493,Z493⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5397 u90 90),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u127 (R u111 Z2441 111) 127),Z6086,(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3641,(R Z7566 u52 52),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4794 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1859 100),(R Z5517 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2646,(R Z6454 u28 28),Z2646,Z2646⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4271 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1105 86),(R Z5105 u84 84),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u100 Z2062 100),Z5717,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6886,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4415 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5331 u90 90),Z1341,Z1341⟩,⟨Z2246,(R Z5830 u124 124),Z2246,Z2246⟩,⟨Z3437,(R Z7249 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z544 u76 76),Z4650,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1706,Z5423,Z1706,Z1706⟩,⟨(R u111 Z2489 111),Z6178,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3690,(R Z7671 u52 52),Z3690,Z3690⟩⟩,⟨⟨(R Z784 u14 14),(R Z4821 u76 76),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1893,Z5548,Z1893,Z1893⟩,⟨(R u100 Z2698 100),(R Z6550 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3866⟩⟩,⟨⟨⟨Z153,(R Z4294 u90 90),Z153,Z153⟩,⟨(R u7 Z1135 7),(R Z5124 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2097 57),Z5754,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6938,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4459,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1393 u95 95),(R Z5349 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5869 u117 117) u124 124),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3503,(R Z7322 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z620 u14 14),(R Z4696 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u100 Z1754 100),(R Z5460 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2542 121),(R Z6310 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3738,(R Z7755 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z847 65),(R Z4854 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5570 u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2826,Z6634,Z2826,Z2826⟩,(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4024 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z4862 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1953,(R Z5579 u124 124),Z1953,Z1953⟩,⟨(R Z2850 u63 63),Z6658,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z164 u36 36),(R Z4302 u90 90),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1145 7),(R Z5145 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5759 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R Z6972 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4524,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R Z5366 u90 90),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u111 Z2323 111),Z5970,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3515,(R (R Z7360 u28 28) u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u78 Z628 78),(R Z4711 u117 117),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1765,Z5474,Z1765,Z1765⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6334,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3760,(R (R Z7768 u28 28) u52 52),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4139 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z4883 u76 76),Z926,Z926⟩,⟨(R u7 Z1984 7),Z5617,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2911,(R Z6754 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R Z269 u14 14),Z4346,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1206 u22 22),(R (R Z5170 u84 84) u124 124),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z2171,Z5789,Z2171,Z2171⟩,⟨Z3353,(R Z7080 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z436,Z4579,Z436,Z436⟩,⟨Z1574,(R Z5384 u90 90),Z1574,Z1574⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6042,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3606,(R Z7520 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4765 u76 76) u84 84),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1848 100),(R Z5501 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2611,Z6406,Z2611,Z2611⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4180 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R (R Z5080 u84 84) u90 90),Z976,Z976⟩,⟨Z2033,(R Z5636 u124 124),Z2033,Z2033⟩,⟨(R u121 Z2949 121),(R Z6841 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4388,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1274 121),(R Z5318 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2225,(R Z5814 u124 124),Z2225,Z2225⟩,⟨Z3412,(R Z7192 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z514,(R Z4616 u124 124),Z514,Z514⟩,⟨(R u1 Z1672 1),(R (R Z5404 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2454,Z6114,Z2454,Z2454⟩,⟨Z3649,(R Z7589 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z742 71),(R Z4806 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1864 100),Z5535,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2655,Z6502,Z2655,Z2655⟩,Z3837⟩⟩,⟨⟨⟨Z87,(R Z4278 u90 90),Z87,Z87⟩,⟨(R u86 Z1114 86),(R Z5110 u84 84),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2071,Z5727,Z2071,Z2071⟩,⟨(R u57 Z3022 57),(R Z6891 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4435,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5336 u90 90) u117 117),Z1370,Z1370⟩,⟨Z2255,(R Z5839 u117 117),Z2255,Z2255⟩,⟨Z3447,(R (R Z7255 u28 28) u52 52),Z3447,Z3447⟩⟩,⟨⟨Z551,(R Z4658 u117 117),Z551,Z551⟩,⟨(R Z1734 u36 36),Z5428,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2507,Z6206,Z2507,Z2507⟩,⟨Z3710,(R Z7716 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u78 Z799 78),(R Z4828 u76 76),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1919,(R Z5555 u117 117),Z1919,Z1919⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6574 u95 95),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4035 u76 76) u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,(R (R Z4866 u76 76) u124 124),Z873,Z873⟩,⟨Z1959,Z5600,Z1959,Z1959⟩,⟨(R u127 Z2859 127),(R Z6682 u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4308 u90 90) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5150 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5768,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z6996 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),Z4536,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5370 u90 90),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R u111 Z2336 111),Z5986,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z637,(R Z4723 u124 124),Z637,Z637⟩,⟨(R Z1789 u36 36),(R Z5479 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6354,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3775,(R Z7828 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4151 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R (R Z4887 u76 76) u124 124),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5621 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2923,(R Z6783 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u86 Z289 86),(R Z4355 u117 117),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1217,(R (R Z5179 u84 84) u117 117),Z1217,Z1217⟩,⟨Z2187,(R Z5794 u124 124),Z2187,Z2187⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z456,Z4590,Z456,Z456⟩,⟨Z1606,(R (R Z5388 u90 90) u124 124),Z1606,Z1606⟩,⟨(R u111 Z2431 111),Z6058,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3613,(R Z7530 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4786 u76 76) u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u100 Z1852 100),Z5510,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2632,Z6422,Z2632,Z2632⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4255 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2053 u36 36),(R Z5641 u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),(R (R Z6846 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4396,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),(R Z5322 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2232 111),Z5820,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3422,Z7211,Z3422,Z3422⟩⟩,⟨⟨Z519,Z4631,Z519,Z519⟩,⟨(R u65 Z1694 65),(R (R Z5410 u90 90) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6134 u95 95),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3668,(R Z7593 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z765,(R Z4813 u76 76),Z765,Z765⟩,⟨(R u100 Z1868 100),Z5539,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2661,Z6518,Z2661,Z2661⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z5116 u84 84),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u100 Z2075 100),Z5732,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6895,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4443,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,(R Z5342 u90 90),Z1381,Z1381⟩,⟨(R Z2266 u36 36),(R (R Z5848 u117 117) u124 124),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3472,(R Z7276 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z559,(R Z4667 u124 124),Z559,Z559⟩,⟨(R u100 Z1741 100),Z5436,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u57 Z2516 57),(R Z6226 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3719,(R (R Z7737 u28 28) u95 95),Z3719,Z3719⟩⟩,⟨⟨Z811,(R Z4833 u76 76),Z811,Z811⟩,⟨(R Z1923 u117 117),(R Z5562 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2809 126),(R (R Z6594 u52 52) u95 95),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4042 u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z887 u22 22),(R Z4871 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1971,Z5608,Z1971,Z1971⟩,⟨(R Z2874 u117 117),(R Z6710 u52 52),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4326,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5157 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2140,(R Z5772 u124 124),Z2140,Z2140⟩,⟨Z3323,Z7023,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z4546 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5375 u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u126 Z2380 126),Z6002,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,(R Z7445 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4757 u76 76) u84 84),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u100 Z1794 100),Z5488,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2596,Z6370,Z2596,Z2596⟩,⟨Z3782,(R Z7844 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4162 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R (R Z4899 u76 76) u117 117) u124 124),Z961,Z961⟩,⟨(R u71 Z2013 71),Z5626,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2930 u128 128),Z6802,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z4370,(R u86 (R u78 Z293 78) 86),(R u86 (R u78 Z293 78) 86)⟩,⟨Z1228,(R Z5184 u84 84),Z1228,Z1228⟩,⟨Z2204,(R Z5800 u124 124),Z2204,Z2204⟩,⟨Z3378,(R Z7132 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z473 78),Z4598,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R Z5393 u90 90) u117 117),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u111 Z2438 111),Z6074,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3635,Z7557,Z3635,Z3635⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4791 u76 76) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1856 100),Z5514,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2643,(R Z6442 u52 52),Z2643,Z2643⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4263 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1054 86),(R Z5099 u84 84),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z2058,(R Z5650 u124 124),Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z6883 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4407 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1296,(R Z5327 u90 90),Z1296,Z1296⟩,⟨Z2242,Z5825,Z2242,Z2242⟩,⟨Z3428,(R Z7236 u52 52),Z3428,Z3428⟩⟩,⟨⟨(R Z540 u76 76),(R Z4642 u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1701 65),Z5420,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u111 Z2484 111),Z6154,(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3675,(R Z7632 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R Z780 u14 14),(R Z4818 u76 76),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1873,Z5544,Z1873,Z1873⟩,⟨Z2665,(R Z6538 u28 28),Z2665,Z2665⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4288 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u86 Z1128 86) u94 94),(R Z5120 u84 84),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u57 Z2089 57),(R Z5745 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6900,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4454 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1390 u95 95),(R Z5346 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u100 Z2279 100),(R Z5860 u124 124),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3498,Z7283,Z3498,Z3498⟩⟩,⟨⟨(R Z570 u28 28),Z4683,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u100 Z1751 100),Z5440,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2524 57),Z6298,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3733,(R (R Z7746 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),(R Z4850 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1931,Z5567,Z1931,Z1931⟩,⟨(R u126 (R u86 Z2816 86) 126),Z6614,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩,(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z4876 u76 76),Z917,Z917⟩,⟨Z1975,Z5612,Z1975,Z1975⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6738 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4335,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1189,(R (R Z5163 u84 84) u124 124),Z1189,Z1189⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5781 u124 124),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,Z7049,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z427 65),Z4564,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R Z5379 u90 90),Z1554,Z1554⟩,⟨(R u126 Z2388 126),(R Z6022 u52 52),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3569,(R Z7484 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4761 u76 76) u84 84),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1817,(R Z5495 u117 117),Z1817,Z1817⟩,⟨Z2605,Z6386,Z2605,Z2605⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4172 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R (R Z5075 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5630 u124 124),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2945 57),(R Z6819 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4382,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1244 57),(R Z5313 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2219,Z5808,Z2219,Z2219⟩,⟨Z3385,Z7158,Z3385,Z3385⟩⟩,⟨⟨Z496,Z4610,Z496,Z496⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5398 u90 90),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z6094 u52 52),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,⟨Z3642,(R Z7568 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1860 100),Z5518,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2647,Z6466,Z2647,Z2647⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4272 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1106 86),(R Z5106 u84 84),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z2064,Z5719,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6887,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4416 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,(R Z5332 u90 90),Z1358,Z1358⟩,⟨Z2248,(R Z5832 u117 117),Z2248,Z2248⟩,⟨Z3441,(R Z7250 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z545,Z4651,Z545,Z545⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨Z2493,Z6182,Z2493,Z2493⟩,⟨Z3691,(R Z7680 u52 52),Z3691,Z3691⟩⟩,⟨⟨(R u78 Z787 78),(R (R Z4822 u76 76) u117 117),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1894,(R Z5549 u124 124),Z1894,Z1894⟩,⟨(R u100 Z2704 100),(R Z6554 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3868⟩⟩,⟨⟨⟨Z155,(R Z4295 u90 90),Z155,Z155⟩,⟨(R u7 Z1137 7),(R (R Z5125 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2099 57),Z5755,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6951,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4462 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5350 u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z5954,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3505,(R Z7333 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z621 u14 14),Z4699,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1755,(R Z5462 u124 124),Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6318,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3739,(R (R Z7757 u28 28) u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4855 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5573 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2828,Z6638,Z2828,Z2828⟩,(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4027 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R Z4863 u76 76),Z859,Z859⟩,⟨Z1954,(R (R Z5582 u117 117) u124 124),Z1954,Z1954⟩,⟨(R Z2851 u63 63),(R Z6666 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4303 u90 90),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u7 Z1146 7),(R (R Z5146 u84 84) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z5762,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6987,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4526,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z5367 u90 90),Z1447,Z1447⟩,⟨(R u111 Z2325 111),Z5974,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3517,(R Z7393 u52 52),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z631 78),(R Z4712 u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1779,Z5476,Z1779,Z1779⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6342 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3761,(R (R Z7780 u52 52) u95 95),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4146 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z4884 u76 76),Z938,Z938⟩,⟨(R u7 Z1987 7),Z5618,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2914,(R Z6755 u95 95),Z2914,Z2914⟩⟩,⟨⟨(R Z270 u22 22),Z4348,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1207,(R (R Z5174 u84 84) u117 117),Z1207,Z1207⟩,⟨Z2177,Z5790,Z2177,Z2177⟩,⟨Z3355,(R Z7093 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z440,(R Z4582 u124 124),Z440,Z440⟩,⟨(R Z1575 u63 63),(R Z5385 u90 90),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u111 Z2428 111),Z6046,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3609,(R Z7524 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z4766 u76 76) u84 84) u124 124),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u100 Z1849 100),(R Z5503 u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2612,(R Z6410 u28 28),Z2612,Z2612⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4182 u84 84) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R (R Z5081 u84 84) u90 90),Z982,Z982⟩,⟨Z2044,Z5638,Z2044,Z2044⟩,⟨(R u121 Z2951 121),(R Z6842 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4390,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1276 121),(R Z5319 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2226 111),Z5817,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3413,Z7198,Z3413,Z3413⟩⟩,⟨⟨Z515,Z4622,Z515,Z515⟩,⟨(R u1 Z1675 1),(R Z5405 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2472,Z6118,Z2472,Z2472⟩,⟨Z3651,(R Z7590 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4809 u76 76) u117 117),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u100 Z1865 100),Z5536,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2657,Z6506,Z2657,Z2657⟩,Z3839⟩⟩,⟨⟨⟨Z88,(R Z4279 u90 90),Z88,Z88⟩,⟨(R u86 Z1115 86),(R (R Z5111 u84 84) u117 117),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2072,(R Z5728 u117 117),Z2072,Z2072⟩,⟨(R u57 Z3032 57),(R Z6892 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4439,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5337 u90 90),Z1375,Z1375⟩,⟨Z2258,Z5840,Z2258,Z2258⟩,⟨Z3469,(R Z7256 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z553,(R Z4659 u117 117),Z553,Z553⟩,⟨(R Z1735 u36 36),(R Z5429 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u57 Z2509 57),Z6210,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3712,(R Z7725 u52 52),Z3712,Z3712⟩⟩,⟨⟨(R u78 Z800 78),(R Z4829 u76 76),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1920 u117 117),Z5556,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6578 u95 95),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4038 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z879,(R Z4868 u76 76),Z879,Z879⟩,⟨Z1962,Z5602,Z1962,Z1962⟩,⟨(R u127 Z2860 127),Z6686,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z194,Z4314,Z194,Z194⟩,⟨(R u71 Z1161 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5769,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,(R (R Z6999 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z392 1),(R Z4539 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z5371 u90 90) u124 124),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2339,(R Z5990 u28 28),Z2339,Z2339⟩,⟨Z3525,Z7418,Z3525,Z3525⟩⟩,⟨⟨Z641,(R (R (R Z4752 u76 76) u84 84) u90 90),Z641,Z641⟩,⟨(R Z1790 u36 36),(R Z5484 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2589,Z6358,Z2589,Z2589⟩,⟨Z3776,(R Z7832 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4154 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z4891 u76 76),Z943,Z943⟩,⟨(R u71 Z2007 71),Z5622,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2925 u128 128),Z6789,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4356 u117 117),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R u86 Z1222 86),(R Z5180 u84 84),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨Z2188,Z5796,Z2188,Z2188⟩,⟨Z3373,(R Z7129 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z460,Z4592,Z460,Z460⟩,⟨Z1614,(R Z5390 u90 90),Z1614,Z1614⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z6062 u28 28),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3620,(R (R Z7537 u52 52) u95 95),Z3620,Z3620⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4788 u76 76) u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u100 Z1853 100),Z5511,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2635 u52 52),Z6426,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4258 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),(R (R Z5085 u84 84) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2055 u36 36),(R Z5643 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2956 121),(R Z6867 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4398,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1282 u90 90),(R (R Z5323 u90 90) u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u111 Z2233 111),(R Z5821 u124 124),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3424,(R Z7213 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z531,(R Z4635 u117 117),Z531,Z531⟩,⟨(R u65 Z1695 65),(R (R Z5412 u90 90) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6138,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3670,(R (R Z7595 u28 28) u52 52),Z3670,Z3670⟩⟩,⟨⟨Z776,(R Z4815 u76 76),Z776,Z776⟩,⟨(R u100 Z1869 100),(R Z5540 u124 124),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2662,(R Z6526 u52 52),Z2662,Z2662⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z5117 u84 84),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨Z2080,(R Z5736 u124 124),Z2080,Z2080⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6896,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4446,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1387,(R Z5343 u90 90),Z1387,Z1387⟩,⟨Z2269,(R Z5855 u124 124),Z2269,Z2269⟩,⟨Z3475,Z7278,Z3475,Z3475⟩⟩,⟨⟨Z561,(R Z4668 u124 124),Z561,Z561⟩,⟨Z1746,Z5437,Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z6254 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3727,(R (R (R Z7739 u28 28) u52 52) u95 95),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4834 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z5563,Z1924,Z1924⟩,⟨(R u126 Z2812 126),Z6602,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4043 u76 76) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u86 Z897 86),(R (R Z4872 u76 76) u117 117),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1972,Z5609,Z1972,Z1972⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4328,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5158 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z5776,Z2145,Z2145⟩,⟨Z3326,(R Z7029 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4554,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2382 126),Z6006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,(R Z7446 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4758 u76 76) u84 84),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u100 Z1796 100),Z5489,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2598,Z6374,Z2598,Z2598⟩,⟨Z3783,(R Z7848 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4163 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R (R Z4901 u76 76) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2016 71),Z5627,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6804 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4371,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1233 u84 84),(R (R Z5187 u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2210 u47 47),Z5802,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3380,(R Z7133 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z484 78),Z4602,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5394 u90 90),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u127 (R u111 Z2439 111) 127),Z6078,(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3637,(R Z7559 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4792 u76 76) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1857 100),Z5515,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2644,Z6446,Z2644,Z2644⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4264 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u117 117),(R Z5102 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2059,Z5711,Z2059,Z2059⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4408 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1305 30),(R Z5329 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2243,(R Z5826 u124 124),Z2243,Z2243⟩,⟨Z3430,(R Z7246 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R Z541 u76 76),(R Z4643 u124 124),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u65 Z1703 65),Z5421,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2485 111),(R Z6162 u52 52),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3677,(R Z7648 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z782 u14 14),(R Z4819 u76 76),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1876,Z5546,Z1876,Z1876⟩,⟨Z2693,(R Z6542 u28 28),Z2693,Z2693⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4290 u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R Z5121 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2091 57),(R (R Z5748 u117 117) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3060 121),Z6913,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4455 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R Z5347 u90 90),Z1391,Z1391⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z5864 u117 117) u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3500,(R Z7285 u52 52),Z3500,Z3500⟩⟩,⟨⟨Z599,(R Z4688 u124 124),Z599,Z599⟩,⟨(R u100 Z1752 100),(R Z5441 u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2535 121),Z6302,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3735,(R (R Z7752 u28 28) u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),(R Z4852 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z5568 u117 117),Z1937,Z1937⟩,⟨(R u126 (R u86 Z2818 86) 126),(R Z6622 u52 52),(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩,(R Z3997 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4131 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z919,(R Z4877 u76 76),Z919,Z919⟩,⟨Z1976,(R Z5613 u117 117),Z1976,Z1976⟩,⟨(R (R Z2902 u54 54) u64 64),Z6744,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4339,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1200,(R Z5165 u84 84),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5783 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3339,(R Z7051 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z428 65),Z4567,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1556,(R (R Z5380 u90 90) u124 124),Z1556,Z1556⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6026,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4762 u76 76) u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u100 Z1845 100),Z5496,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2607,(R Z6394 u52 52),Z2607,Z2607⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4174 u84 84) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R (R Z5077 u84 84) u90 90),Z969,Z969⟩,⟨(R u71 Z2022 71),Z5632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R Z6829 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4383,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5314 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2220 111),(R Z5809 u124 124),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3386,(R Z7165 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z499,Z4611,Z499,Z499⟩,⟨Z1659,(R (R Z5399 u90 90) u117 117),Z1659,Z1659⟩,⟨(R u127 (R u111 Z2444 111) 127),Z6098,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3644,(R Z7578 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4796 u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1861 100),(R Z5519 u124 124),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2648,(R Z6486 u52 52),Z2648,Z2648⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1108 86),(R Z5107 u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u100 Z2067 100),Z5722,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3018,Z6888,Z3018,Z3018⟩⟩,⟨⟨Z334,Z4431,Z334,Z334⟩,⟨(R Z1364 u28 28),(R Z5333 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2249,(R (R Z5833 u117 117) u124 124),Z2249,Z2249⟩,⟨Z3443,(R Z7251 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z547,Z4652,Z547,Z547⟩,⟨Z1718,Z5425,Z1718,Z1718⟩,⟨Z2495,Z6190,Z2495,Z2495⟩,⟨Z3696,(R Z7683 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u78 Z788 78),(R Z4823 u76 76),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1897,Z5551,Z1897,Z1897⟩,⟨(R (R Z2714 u84 84) u124 124),(R (R Z6562 u28 28) u52 52),(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3875⟩⟩,⟨⟨⟨Z158,(R (R Z4298 u90 90) u117 117),Z158,Z158⟩,⟨(R u7 Z1139 7),(R Z5138 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),Z5756,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6953,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4463 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z5363 u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z5958,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩,⟨⟨(R Z623 u14 14),(R Z4702 u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1757,Z5466,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6322,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3756,(R Z7759 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4857 u76 76) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5574,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2829,(R Z6646 u52 52),Z2829,Z2829⟩,(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4028 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z4864 u76 76) u117 117),Z864,Z864⟩,⟨Z1955,(R Z5584 u124 124),Z1955,Z1955⟩,⟨(R u127 Z2856 127),Z6670,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R Z166 u36 36),(R (R Z4306 u90 90) u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1148 7),(R Z5148 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),Z5765,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u111 Z3254 111) 127),(R Z6993 u28 28),(R u127 (R u111 Z3254 111) 127),(R u127 (R u111 Z3254 111) 127)⟩⟩,⟨⟨Z386,Z4531,Z386,Z386⟩,⟨(R u30 Z1453 30),(R Z5368 u90 90),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u111 Z2332 111),Z5978,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3519,(R Z7401 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4715 u117 117) u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1787 u36 36),(R Z5477 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6346,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3762,(R (R Z7792 u52 52) u95 95),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4147 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z4885 u76 76) u117 117),Z940,Z940⟩,⟨(R u7 Z1990 7),Z5619,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2917,Z6760,Z2917,Z2917⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),(R Z4353 u117 117),(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u86 Z1210 86),(R Z5175 u84 84),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2183,Z5791,Z2183,Z2183⟩,⟨Z3357,(R Z7097 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z443,(R Z4583 u124 124),Z443,Z443⟩,⟨(R Z1577 u63 63),(R (R Z5386 u90 90) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u111 Z2429 111),Z6050,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3610,(R Z7527 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4784 u76 76) u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u100 Z1850 100),(R (R Z5504 u117 117) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2613,(R Z6414 u95 95),Z2613,Z2613⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4184 u84 84) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5082 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2046,(R Z5639 u117 117),Z2046,Z2046⟩,⟨(R u121 Z2952 121),(R Z6843 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4391,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z5320 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u111 Z2228 111),Z5818,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3415,(R Z7200 u52 52),Z3415,Z3415⟩⟩,⟨⟨Z517,Z4624,Z517,Z517⟩,⟨(R u65 Z1689 65),(R (R Z5406 u90 90) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6126,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3661,(R Z7591 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4810 u76 76),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u100 Z1866 100),Z5537,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2658,Z6510,Z2658,Z2658⟩,Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4280 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1118 86),(R Z5112 u84 84),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u100 Z2073 100),Z5729,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3033 57),Z6893,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4440,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R (R Z5338 u90 90) u124 124),Z1376,Z1376⟩,⟨Z2261,(R Z5841 u124 124),Z2261,Z2261⟩,⟨Z3470,(R Z7258 u95 95),Z3470,Z3470⟩⟩,⟨⟨Z555,Z4662,Z555,Z555⟩,⟨(R Z1736 u36 36),Z5433,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u57 Z2512 57),Z6214,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3713,(R Z7728 u52 52),Z3713,Z3713⟩⟩,⟨⟨Z804,(R Z4831 u76 76),Z804,Z804⟩,⟨(R Z1921 u117 117),(R Z5557 u124 124),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6582 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4039 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,(R Z4869 u76 76),Z884,Z884⟩,⟨Z1963,(R Z5604 u117 117),Z1963,Z1963⟩,⟨(R u127 Z2868 127),(R Z6694 u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4318,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5154 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2131,(R Z5770 u117 117),Z2131,Z2131⟩,⟨Z3319,Z7017,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z398 1),Z4543,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5373 u90 90),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R Z2346 u125 125),(R Z5994 u95 95),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3545,(R Z7421 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z644,(R (R Z4754 u76 76) u84 84),Z644,Z644⟩,⟨(R u100 Z1792 100),Z5485,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2590,(R Z6362 u28 28),Z2590,Z2590⟩,⟨Z3778,(R Z7835 u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4158 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z954,(R (R Z4892 u76 76) u124 124),Z954,Z954⟩,⟨(R u71 Z2010 71),(R Z5623 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2926 u128 128),(R Z6791 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u78 Z291 78),Z4358,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u86 Z1223 86),(R (R Z5181 u84 84) u124 124),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨Z3375,(R Z7130 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z461 u14 14),Z4594,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u30 Z1620 30),(R Z5391 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z6066 u95 95),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3632,Z7548,Z3632,Z3632⟩⟩,⟨⟨Z705,(R (R Z4789 u76 76) u90 90),Z705,Z705⟩,⟨(R u100 Z1854 100),Z5512,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2640,Z6430,Z2640,Z2640⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4260 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,(R (R (R Z5086 u84 84) u90 90) u124 124),Z1049,Z1049⟩,⟨(R Z2056 u36 36),(R Z5645 u124 124),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2957 121),Z6869,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4399,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1293 30),(R Z5324 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u111 Z2234 111),Z5823,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z535,Z4639,Z535,Z535⟩,⟨(R u65 Z1698 65),(R (R (R Z5413 u90 90) u117 117) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2481 111),Z6142,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3671,(R Z7596 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z777,(R Z4816 u76 76),Z777,Z777⟩,⟨(R u100 Z1870 100),Z5542,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2663,Z6530,Z2663,Z2663⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4286 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z5118 u84 84),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6897,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4447,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1388 u95 95),(R Z5344 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u100 Z2270 100),(R Z5857 u117 117),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3489,Z7279,Z3489,Z3489⟩⟩,⟨⟨Z564,Z4675,Z564,Z564⟩,⟨(R u100 Z1749 100),Z5438,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2521 57),Z6278,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3729,(R Z7742 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R Z4835 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1925,(R Z5564 u124 124),Z1925,Z1925⟩,⟨(R u126 (R u86 Z2813 86) 126),Z6606,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4044 u76 76) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 Z909 86),(R Z4873 u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1973,Z5610,Z1973,Z1973⟩,⟨Z2888,Z6723,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4330,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1177 u95 95),(R (R Z5161 u84 84) u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2151,(R Z5777 u124 124),Z2151,Z2151⟩,⟨Z3328,(R Z7032 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z422 65),Z4556,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5377 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6010,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3564,(R Z7449 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4759 u76 76) u84 84),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u100 Z1797 100),(R Z5490 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2599,Z6378,Z2599,Z2599⟩,⟨Z3784,(R Z7851 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4166 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5073 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5628 u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2940 57),(R Z6808 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4372,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1235,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1235,Z1235⟩,⟨(R Z2212 u47 47),Z5804,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3382,(R (R Z7135 u28 28) u52 52),Z3382,Z3382⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4603,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5395 u90 90) u124 124),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u111 Z2440 111),Z6082,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3639,(R Z7562 u52 52),Z3639,Z3639⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4793 u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1858 100),Z5516,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2645,Z6450,Z2645,Z2645⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4270 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1103 86),(R Z5104 u84 84),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u100 Z2061 100),Z5714,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6885,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4414 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5330 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2245,Z5829,Z2245,Z2245⟩,⟨Z3434,(R (R Z7248 u28 28) u95 95),Z3434,Z3434⟩⟩,⟨⟨(R Z543 u76 76),(R Z4644 u124 124),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u65 Z1704 65),Z5422,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2487 111),Z6166,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3689,(R (R Z7650 u28 28) u52 52),Z3689,Z3689⟩⟩,⟨⟨Z783,(R Z4820 u76 76),Z783,Z783⟩,⟨Z1879,(R Z5547 u117 117),Z1879,Z1879⟩,⟨(R u100 Z2695 100),(R Z6546 u28 28),(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3864⟩⟩,⟨⟨⟨Z141,(R Z4291 u90 90),Z141,Z141⟩,⟨(R u7 Z1132 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z5750 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6915 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4458,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1392 u95 95),(R (R Z5348 u90 90) u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2295,(R Z5866 u124 124),Z2295,Z2295⟩,⟨Z3501,(R Z7288 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z615,(R Z4695 u117 117),Z615,Z615⟩,⟨(R u100 Z1753 100),Z5458,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2541 121),Z6306,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3737,(R Z7754 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5569,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2825,Z6626,Z2825,Z2825⟩,(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4134 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4880 u76 76),Z921,Z921⟩,⟨Z1977,Z5614,Z1977,Z1977⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6746 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,Z4340,Z247,Z247⟩,⟨(R Z1203 u22 22),(R Z5167 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5784 u117 117) u124 124),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3351,(R Z7072 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z430 65),Z4571,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R Z5382 u90 90),Z1564,Z1564⟩,⟨(R u126 Z2391 126),Z6030,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3572,(R Z7499 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4763 u76 76) u84 84),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u100 Z1846 100),(R Z5497 u124 124),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2608,Z6398,Z2608,Z2608⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4176 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R (R Z5078 u84 84) u90 90),Z971,Z971⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5633,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u57 Z2947 57),(R Z6837 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4384,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),(R Z5316 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2222 111),(R Z5811 u117 117),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3388,(R Z7168 u52 52),Z3388,Z3388⟩⟩,⟨⟨Z500,Z4612,Z500,Z500⟩,⟨(R u1 Z1663 1),(R Z5400 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 (R u111 Z2446 111) 127),Z6102,(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,⟨Z3645,(R Z7586 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4797 u76 76) u90 90) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1862 100),Z5532,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2649,(R Z6494 u28 28),Z2649,Z2649⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4275 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1109 86),(R Z5108 u84 84),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u100 Z2068 100),(R Z5723 u124 124),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4432,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1365 u28 28),(R Z5334 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2252,(R Z5835 u124 124),Z2252,Z2252⟩,⟨Z3445,(R Z7252 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z548,Z4654,Z548,Z548⟩,⟨Z1729,Z5426,Z1729,Z1729⟩,⟨Z2498,(R Z6194 u28 28),Z2498,Z2498⟩,⟨Z3707,(R Z7691 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z794,(R (R Z4824 u76 76) u124 124),Z794,Z794⟩,⟨Z1898,Z5552,Z1898,Z1898⟩,⟨Z2735,(R Z6566 u28 28),Z2735,Z2735⟩,Z3881⟩⟩,⟨⟨⟨Z162,(R (R Z4299 u90 90) u117 117),Z162,Z162⟩,⟨(R u7 Z1141 7),(R Z5143 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5757 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),(R Z6957 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4513,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5364 u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5962,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3509,Z7338,Z3509,Z3509⟩⟩,⟨⟨Z625,(R Z4703 u124 124),Z625,Z625⟩,⟨Z1758,(R Z5469 u117 117),Z1758,Z1758⟩,⟨(R Z2556 u117 117),Z6326,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3758,(R (R Z7761 u28 28) u52 52),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z853 65),(R Z4859 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R Z5575 u124 124),Z1951,Z1951⟩,⟨Z2832,Z6650,Z2832,Z2832⟩,(R Z4014 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36234 ok36234)
