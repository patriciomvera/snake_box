import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s32060 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 6778298403) (lf 1026926274868150296) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768159698950) (lf 13690830906) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 891789696731086860) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 3539313) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 7527091322972686172188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793800333) (lf 8634031099575349706824) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 855768595756695572) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1053936880133685292) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 7084369473998944649260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748167) (lf 1026938369496318038) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 8781397861293667696666) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682637) (lf 1106016) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744825) (lf 126455380754476) (lf 141300197744825) (lf 141300197744825)) (node (lf 1810525) (lf 972852292208459784) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 855785096081817648) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 1026932871938015256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512069) (lf 15301640250) (lf 13490512069) (lf 13490512069)) (node (lf 16175128777) (lf 7010456379322219577356) (lf 16175128777) (lf 16175128777))) (node (node (lf 6346382602072256233604) (lf 3416479) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 7379562406379015110684) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 7896161338824648720460) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317913796814) (lf 972868784883023892) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84022336846697872777953286) (lf 1053942377691824182) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 1053936877918699564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191327264458147414166) (lf 15435874400) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 8191120068630932701216) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375858207) (lf 16107266160) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 9150485880549023481910) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393488019486) (lf 6051252706886319079432) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293467) (lf 999903583229689918) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 14362001432) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270217) (lf 8486421113790339317824) (lf 14564270217) (lf 14564270217)) (node (lf 131407546245347) (lf 7010501415318493364236) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695889) (lf 126453166161944) (lf 1695889) (lf 1695889)) (node (lf 7583834161) (lf 7822338307344378200092) (lf 7583834161) (lf 7583834161)) (node (lf 1728595) (lf 125358016593996) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 828750302432985110) (lf 16175194289) (lf 16175194289))) (node (node (lf 48930482233367) (lf 12885426187) (lf 48930482233367) (lf 48930482233367)) (node (lf 94905178115550791936065562) (lf 7822320301741961707564) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287332425) (lf 131957099724906) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105581) (lf 828759099465662500) (lf 2105581) (lf 2105581))) (node (node (lf 53328528777233) (lf 1080949679992307736) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 8486466144289054965814) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504023779) (lf 7010510420318724866056) (lf 15504023779) (lf 15504023779)) (lf 3162411))) (node (node (node (lf 1677795333) (lf 3539303) (lf 1677795333) (lf 1677795333)) (node (lf 90673421238059478307651620) (lf 6715389547731715719196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 1116998268757999680) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194661) (lf 882806691430170636) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473609) (lf 10469212167) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 117658213859356) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 1080980466318442580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 7969849206241004863510) (lf 811091) (lf 811091))) (node (node (lf 10671595675) (lf 963886877818667092) (lf 10671595675) (lf 10671595675)) (node (lf 106115691372719) (lf 8855392013067104190508) (lf 106115691372719) (lf 106115691372719)) (node (lf 1117012018962530504) (lf 5682227753418909384712) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3514795) (lf 972878685722574886) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 900819985864507416) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 900825483422728250) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382180388) (lf 8191210127429340741640) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3359035)))) (node (node (node (node (lf 286731) (lf 3162439) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 12885426200) (lf 15369281699) (lf 15369281699)) (node (lf 127008023109831) (lf 1053958868151468090) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407143526599) (lf 1071933684510261260) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 100066027552796) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8634040106774604464200) (lf 6375989323) (lf 6375989323)) (node (lf 62129856897103) (lf 738678302235164692) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 11543830572) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 7896026213243641315372) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610110881943) (lf 14362083414) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130791) (lf 8781442897289941483546) (lf 16712130791) (lf 16712130791))) (node (node (lf 120956816408716) (lf 15301640199) (lf 120956816408716) (lf 120956816408716)) (node (lf 141300197695665) (lf 131952938975276) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 6124994647185017716744) (lf 6241820749) (lf 6241820749)) (node (lf 3227925) (lf 7231979457584931782704) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 963886874261880856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270279) (lf 16643981370) (lf 14564270279) (lf 14564270279)) (node (lf 16711983305) (lf 7969687071156861091852) (lf 16711983305) (lf 16711983305))) (node (node (lf 7527046286980775231620) (lf 3539325) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226795) (lf 864776896805077020) (lf 12819226795) (lf 12819226795)) (node (lf 16174932173) (lf 116561923440716) (lf 16174932173) (lf 16174932173)) (node (lf 1080995317645164718) (lf 882802288551657492) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517546408279781031942) (lf 12214255627) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798001593970114710) (lf 16107044960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 882806692772347936) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14966595743) (lf 16644137080) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 918834385984782390) (lf 14161584323) (lf 14161584323)) (node (lf 14967038111) (lf 7010483398720960593928) (lf 14967038111) (lf 14967038111)) (node (lf 3178785) (lf 1071975470918910040) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 131948912312344) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829174317131) (lf 7896161332227578953792) (lf 58829174317131) (lf 58829174317131)) (node (lf 131407411765419) (lf 7969741114352389636108) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302663) (lf 1138712) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 8633995046589074866204) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 9150639015030982262860) (lf 14295916739) (lf 14295916739)) (node (lf 2105585) (lf 828753600967917590) (lf 2105585) (lf 2105585))) (node (node (lf 48929945329673) (lf 109960491696200) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094124061) (lf 8855337969871575646252) (lf 4094124061) (lf 4094124061)) (node (lf 48933972287513) (lf 76973665845260) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018097) (lf 972878685588357156) (lf 17249018097) (lf 17249018097))) (node (node (lf 53330676293657) (lf 94561892663320) (lf 53330676293657) (lf 53330676293657)) (node (lf 112713432342723) (lf 1035927976699232310) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772475619) (lf 7969759126551875895304) (lf 15772475619) (lf 15772475619)) (lf 3309867))) (node (node (node (lf 79791760533807327459983364) (lf 3457387) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 7527046286976412385308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285601103884) (lf 8855473088855513284672) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315693613) (lf 693636807732150292) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 819749693805658123) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 1080949679992864796) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217476) (lf 8634103163766457532500) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023651) (lf 6272613645666841002010) (lf 2023651) (lf 2023651))) (node (node (lf 1286173) (lf 1117009264881107028) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 117659287601196) (lf 105565935550622) (lf 105565935550622)) (node (lf 136354006221000) (lf 6493884492663606050824) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211529) (lf 7305766428382346068006) (lf 3211529) (lf 3211529))) (node (node (lf 6644097059) (lf 116553870163992) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 1026926274868150330) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 7969903241739952013320) (lf 15906676901) (lf 15906676901)) (lf 3522875)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 15369281669) (lf 109957605818392) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489772093574) (lf 117654187327546) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805726941351) (lf 6272568601973985820684) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 954848888547131420) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 13422559304) (lf 7449862223) (lf 7449862223)) (node (lf 13503521126143666798638) (lf 101165807435796) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10182728842672787832836) (lf 900819990360948790) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105015777091735) (lf 8633895976193365557292) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631495) (lf 128657222615126) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781943) (lf 6493992592248802672672) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 15435874315) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231119024) (lf 100062001053750) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810637) (lf 7231799291609604079624) (lf 1810637) (lf 1810637)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 1053958868151468056) (lf 3288637449) (lf 3288637449)) (node (lf 13490512009) (lf 900825485033406528) (lf 13490512009) (lf 13490512009)) (node (lf 131956832239816) (lf 6125039685380314759180) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 647185) (lf 85771235328024) (lf 647185) (lf 647185)) (node (lf 16040583343) (lf 105563585773596) (lf 16040583343) (lf 16040583343)) (node (lf 16174915729) (lf 1035940071327137868) (lf 16174915729) (lf 16174915729)) (node (lf 1657386792662171696) (lf 972885277557686292) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 963857191810515078) (lf 131948912001035) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136902151184567) (lf 864785692898099244) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426882133) (lf 9150639028225121796196) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 7969849211738563002400) (lf 1007675) (lf 1007675))) (node (node (lf 12819095703) (lf 864776894657298456) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8412670160794827784246) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457348696) (lf 8781370829800298774536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211559) (lf 7969885257028256448574) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 1053937981793255562) (lf 15301640216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13758980291) (lf 8855392024062220468288) (lf 13758980291) (lf 13758980291)) (node (lf 1071986469458493610) (lf 7231889365801174908940) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695903) (lf 864776899690758172) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 954848889352650780) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134419) (lf 963886874932985940) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 7453250300183650320406) (lf 958563) (lf 958563))) (node (node (lf 10330573015638421454856) (lf 13422362635) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1564735) (lf 8412634126500250615852) (lf 1564735) (lf 1564735)) (node (lf 66526963769369) (lf 792710508485935116) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 106113677910173) (lf 954857684640038936) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907840311491) (lf 12214599734) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 855785093397463048) (lf 15772442787) (lf 15772442787)) (lf 3457325))) (node (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 95119232770189) (lf 8412490002516081475612) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849541) (lf 131954281152576) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906726093) (lf 101165136265236) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187977) (lf 900814492534374444) (lf 1187977) (lf 1187977)) (node (lf 1507506) (lf 8855464061865049227292) (lf 1507506) (lf 1507506)) (node (lf 120960776315076) (lf 8634112170965712289876) (lf 120960776315076) (lf 120960776315076)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763))) (node (node (lf 18143888187405) (lf 117657073090646) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 1080958476085887020) (lf 1581121) (lf 1581121)) (node (lf 14967005387) (lf 693629111150739464) (lf 14967005387) (lf 14967005387)) (node (lf 3178765) (lf 7969885243834116915238) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 128649974464536) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1116998268757737530) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 720652908340871180) (lf 61029808136231) (lf 61029808136231)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 13422362648) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 128649974775866) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175128805) (lf 6125012663782550487052) (lf 16175128805) (lf 16175128805))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 1053928081825677340) (lf 4228243495) (lf 4228243495)) (node (lf 1958095) (lf 8855491107652069310536) (lf 1958095) (lf 1958095)) (node (lf 132507192090831) (lf 909815090625380372) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1237015) (lf 963870384875814966) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 918828887084318764) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 1117018059967332448) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583256) (lf 7969741125347505913888) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4228112411) (lf 15704342539) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 8855301946572114755638) (lf 1597507) (lf 1597507)) (node (lf 14832738461) (lf 8781325793804024987656) (lf 14832738461) (lf 14832738461)) (node (lf 3162395) (lf 882809992917844030) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 4630585349) (lf 4630585349)) (node (lf 162730942431240) (lf 117654187327512) (lf 162730942431240) (lf 162730942431240)) (node (lf 14564270277) (lf 109964048269376) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 7231844329804901122060) (lf 1925227) (lf 1925227))) (node (node (lf 1187979) (lf 109960223064088) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 900805693824106524) (lf 4362477613) (lf 4362477613)) (node (lf 1080977173958426768) (lf 8486529206778466173004) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1974511) (lf 6272586621870053474326) (lf 1974511) (lf 1974511))) (node (node (lf 18143619768341) (lf 900825487650652224) (lf 18143619768341) (lf 18143619768341)) (node (lf 32439015923739) (lf 8855301941074556616748) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287348761) (lf 8855491124144743727206) (lf 53332287348761) (lf 53332287348761)) (node (lf 893021) (lf 828753601907441700) (lf 893021) (lf 893021))) (node (node (lf 35736342749209) (lf 963856087935844376) (lf 35736342749209) (lf 35736342749209)) (node (lf 55530505150531) (lf 9150539923744552026166) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 7969732104954111623176) (lf 1859683) (lf 1859683)) (lf 3408169))) (node (node (node (lf 1237127) (lf 3539301) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1080992560946429976) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246211) (lf 117660629778496) (lf 15772246211) (lf 15772246211)) (node (lf 7584194667) (lf 8191120057635816423436) (lf 7584194667) (lf 7584194667))) (node (node (lf 1140957193) (lf 85771235885084) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 9150539909450900865052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51132995625029) (lf 117661971955796) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 855785094336987158) (lf 974931) (lf 974931))) (node (node (lf 32437539397651) (lf 1026932874555457612) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576148511) (lf 112161729380396) (lf 34638576148511) (lf 34638576148511)) (node (lf 119311441764553) (lf 101166210834470) (lf 119311441764553) (lf 119311441764553)) (node (lf 3285391) (lf 855785095410728998) (lf 3285391) (lf 3285391))) (node (node (lf 105563922088092) (lf 1053936877918584856) (lf 105563922088092) (lf 105563922088092)) (node (lf 112713432342661) (lf 126456051843126) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134604257418382426180) (lf 1071957875511640072) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3359031))) (node (node (node (lf 106507) (lf 3408241) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 9150359765465805717532) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906480325) (lf 8486421118188385828936) (lf 15906480325) (lf 15906480325)) (node (lf 16175177901) (lf 738675003700232212) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 954857688331354156) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 128653330300956) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 9150639019429028773972) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 8781388854094412939290) (lf 958565) (lf 958565))) (node (node (lf 85837127663781805736280076) (lf 14362001419) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047604256) (lf 8855464070661142249516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122060556353690) (lf 101164196724744) (lf 122060556353690) (lf 122060556353690)) (node (lf 3162383) (lf 909828291207708714) (lf 3162383) (lf 3162383))) (node (node (lf 12013887651) (lf 918839882200645656) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 954875276826345530) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007367) (lf 792710503452540940) (lf 15504007367) (lf 15504007367)) (lf 3440961))))) (node (node (node (node (node (lf 155655) (lf 3178821) (lf 155655) (lf 155655)) (node (lf 6778363941) (lf 1035933474257109016) (lf 6778363941) (lf 6778363941)) (node (lf 118210990497987) (lf 116554675683386) (lf 118210990497987) (lf 118210990497987)) (node (lf 16577781959) (lf 909804095509004300) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 7896026204447548293148) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854107422429315212) (lf 9150539933640156676168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929895) (lf 882790193923571732) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 1080958477897957420) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 7379517379178834346028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748119) (lf 1053959967663194198) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 6494019610548032061466) (lf 8121147447) (lf 8121147447))) (node (node (lf 87971467575436) (lf 786443) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691323553) (lf 8855491092258906521644) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 1071931485487005704) (lf 6510321749) (lf 6510321749)) (node (lf 3326223) (lf 882806693846089776) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3391821) (lf 1597575) (lf 1597575)) (node (lf 1035923583015338118) (lf 1080976068271767576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 15435874362) (lf 119310502125765) (lf 119310502125765)) (node (lf 16711999689) (lf 7231817308207136849932) (lf 16711999689) (lf 16711999689))) (node (node (lf 7526974222789667537028) (lf 3441021) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819243183) (lf 7527136358968959959068) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 954875277631717452) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913796782) (lf 101166478606356) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84023517438318590189256710) (lf 1080963973643681803) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 1080958476085575724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571222) (lf 1080992560946430048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 7010555469509138186272) (lf 16712130745) (lf 16712130745))) (node (node (lf 10805829787) (lf 16643981319) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 109963377180726) (lf 6644359235) (lf 6644359235)) (node (lf 1576312652513787934) (lf 6125039683181291503624) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3375389) (lf 1071961177267748926) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074084997) (lf 3342687) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 125351037239320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646729) (lf 8633995066380284166208) (lf 1646729) (lf 1646729)) (node (lf 130307900137643) (lf 7969732107153134878732) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302667) (lf 128652189450264) (lf 1302667) (lf 1302667)) (node (lf 7583703057) (lf 918820092333621276) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 8634112166567665778764) (lf 5839167571) (lf 5839167571)) (node (lf 1974509) (lf 7010483406417541988374) (lf 1974509) (lf 1974509))) (node (node (lf 48929945346057) (lf 12886040640) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178124557991190806554) (lf 900814489917128748) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769429) (lf 136355146301546) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105565) (lf 7010555471708161441828) (lf 2105565) (lf 2105565))) (node (node (lf 53330676293661) (lf 1116978477548142616) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128261) (lf 9150548930943806783542) (lf 46734412128261) (lf 46734412128261)) (node (lf 15772459235) (lf 7969741112153366380552) (lf 15772459235) (lf 15772459235)) (lf 3195179))) (node (node (node (lf 1677860873) (lf 3359083) (lf 1677860873) (lf 1677860873)) (node (lf 90673421184014633310388236) (lf 774704901707366428) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124504285601153092) (lf 12885688384) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584194637) (lf 7453340366678639755276) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 10470088732) (lf 3288604689) (lf 3288604689)) (node (lf 1499315) (lf 1026906483659112476) (lf 1499315) (lf 1499315)) (node (lf 102762974726248130400518164) (lf 1117009263874277460) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059))) (node (node (lf 10537361555) (lf 116557561462868) (lf 10537361555) (lf 10537361555)) (node (lf 106115691372703) (lf 9150539918246993887276) (lf 106115691372703) (lf 106115691372703)) (node (lf 119311374647496) (lf 5903588682303826657288) (lf 119311374647496) (lf 119311374647496)) (node (lf 3547567) (lf 999900283486847014) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 1026920777309929496) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 918839882200645690) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 8781505937789120135176) (lf 15369789637) (lf 15369789637)) (lf 3391803)))) (node (node (node (node (lf 548875) (lf 3211591) (lf 548875) (lf 548875)) (node (lf 11611185285) (lf 918844280247222296) (lf 11611185285) (lf 11611185285)) (node (lf 7896134315035445444742) (lf 1080980466318344250) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526567) (lf 5682272791614206427148) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 24740957921293) (lf 3375481) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719403) (lf 864776894657544220) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 9150548940839411433544) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897071) (lf 747685501624123412) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 11543085067) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 819749696624312364) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415303) (lf 9150611998930776129622) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 999900282681540634) (lf 16712130775) (lf 16712130775))) (node (node (lf 120957017759884) (lf 15301640203) (lf 120957017759884) (lf 120957017759884)) (node (lf 141300197695649) (lf 136350985551916) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820701) (lf 6493929528659879837704) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 7305766433879904206896) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 116554675683352) (lf 3288653861) (lf 3288653861)) (node (lf 1646791) (lf 7527172407557188288576) (lf 1646791) (lf 1646791)) (node (lf 16712081609) (lf 8191048000041778364428) (lf 16712081609) (lf 16712081609))) (node (node (lf 139275) (lf 3383707) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 8412580074508629049372) (lf 16040452267) (lf 16040452267)) (node (lf 16174932169) (lf 963882476886474828) (lf 16174932169) (lf 16174932169)) (node (lf 1076488969238724782) (lf 104465953177620) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 100615985488019) (lf 12214951990) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 16643981408) (lf 1777753) (lf 1777753)) (node (lf 16711884985) (lf 891813892027105312) (lf 16711884985) (lf 16711884985))) (node (node (lf 10671579287) (lf 774704900767711256) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 8412634131997808754742) (lf 15235326147) (lf 15235326147)) (node (lf 122609909481630) (lf 7231844327605877866504) (lf 122609909481630) (lf 122609909481630)) (node (lf 3211553) (lf 1071978769453793374) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 136347495694360) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175202411205714526218) (lf 954868680561950784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 129207851638955) (lf 6494019602851450667020) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433735) (lf 774704907143184412) (lf 1433735) (lf 1433735)) (node (lf 132504104607919) (lf 8855355975473992138780) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 128656551526476) (lf 14295916691) (lf 14295916691)) (node (lf 17248952497) (lf 7010510428015306260502) (lf 17248952497) (lf 17248952497))) (node (node (lf 48930482233353) (lf 1053952273296474184) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362575917) (lf 109962706092076) (lf 4362575917) (lf 4362575917)) (node (lf 66526426865689) (lf 76974068498444) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 7969849213937586257956) (lf 17249018049) (lf 17249018049))) (node (node (lf 87045020344130017658339344) (lf 864785690750451736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853827) (lf 1053942375477149750) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 828759097586614280) (lf 15504007363) (lf 15504007363)) (lf 3326251))) (node (node (node (lf 79174032212100) (lf 3506539) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292645) (lf 7822194192156302082076) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 126456722931776) (lf 13758980293) (lf 13758980293)) (node (lf 7315497005) (lf 720658405899026452) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187981) (lf 819749699509993516) (lf 1187981) (lf 1187981)) (node (lf 12282388627) (lf 1116978477548699676) (lf 12282388627) (lf 12282388627)) (node (lf 120960776315090) (lf 8855464092651374805076) (lf 120960776315090) (lf 120960776315090)) (node (lf 2023635) (lf 828750302701420570) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236565) (lf 14228185172) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 1026915279752134700) (lf 105565935485086) (lf 105565935485086)) (node (lf 136354006204616) (lf 7453115184498247565320) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227913) (lf 7969849215037097885734) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 6442926104) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 1035933474257109050) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 8781623031379431981064) (lf 15369543845) (lf 15369543845)) (lf 3162431)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 1026930672914726936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486466157489704943750) (lf 14362001466) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 828744804203675660) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 85768349892636) (lf 3154468903) (lf 3154468903)) (node (lf 1695947) (lf 8634103157169387765832) (lf 1695947) (lf 1695947)) (node (lf 13503521126143398363182) (lf 855771894291628052) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 83418980732527781374738436) (lf 918834384642424843) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 135802505339063) (lf 8855256905078282829868) (lf 135802505339063) (lf 135802505339063)) (node (lf 122609976631447) (lf 136353804124246) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577650871) (lf 828752502127362080) (lf 16577650871) (lf 16577650871))) (node (node (lf 4228128799) (lf 1080992562758418538) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620231119008) (lf 12214288438) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1810589) (lf 7305586267904576503816) (lf 1810589) (lf 1810589)) (node (lf 3293463) (lf 7969876242132420296752) (lf 3293463) (lf 3293463)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 162730942447652) (lf 1080980466318344216) (lf 162730942447652) (lf 162730942447652)) (node (lf 14564270277) (lf 8486403099391829803072) (lf 14564270277) (lf 14564270277)) (node (lf 136354878750920) (lf 6272613637970259607564) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 253963) (lf 94567328481304) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 7527172387765978988572) (lf 1450033) (lf 1450033)) (node (lf 16174882961) (lf 1053954470105055308) (lf 16174882961) (lf 16174882961)) (node (lf 202317723697200) (lf 972886377069330452) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 963870385950048390) (lf 131950724382778) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16711688377) (lf 8412580083304722071596) (lf 16711688377) (lf 16711688377)) (node (lf 48934106603545) (lf 128658162139236) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007725) (lf 7969876233336327274528) (lf 1007725) (lf 1007725))) (node (node (lf 14966579351) (lf 900805692213133336) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8486457137089800208438) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517664) (lf 6272631650169745866760) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3227943) (lf 7969903271426765963326) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1080990361923141656) (lf 1417261) (lf 1417261)) (node (lf 129206375243971) (lf 9150539929242110165056) (lf 129206375243971) (lf 129206375243971)) (node (lf 1062978719843958954) (lf 7305676342096147333132) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695919) (lf 918820095219302428) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 8486457122796149047324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 8412679184486756958292) (lf 1728707) (lf 1728707)) (node (lf 958515) (lf 8191120063133374562326) (lf 958515) (lf 958515))) (node (node (lf 10330573015638421438472) (lf 13422911560) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356244535) (lf 8486421102795223040044) (lf 35738356244535) (lf 35738356244535)) (node (lf 66526426767385) (lf 765696606900404250) (lf 66526426767385) (lf 66526426767385)) (node (lf 3219847) (lf 8781415882289246978086) (lf 3219847) (lf 3219847))) (node (node (lf 106113677893777) (lf 963864884028997656) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377182403) (lf 8634103147273783115830) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 882806691161735176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522861))) (node (node (node (lf 109960827576454) (lf 3309935) (lf 109960827576454) (lf 109960827576454)) (node (lf 130303739125925) (lf 8486276978811053899804) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 136352327729216) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726061) (lf 855766396733407252) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879587985) (lf 900814492802809900) (lf 11879587985) (lf 11879587985)) (node (lf 1458340) (lf 125354795368476) (lf 1458340) (lf 1458340)) (node (lf 1761367) (lf 8855473099850629562452) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7969714100451206758426) (lf 1728691) (lf 1728691))) (node (node (lf 51129505521685) (lf 1035945571099918422) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738356162593) (lf 1116987273641721900) (lf 35738356162593) (lf 35738356162593)) (node (lf 14966939803) (lf 720650709317615624) (lf 14966939803) (lf 14966939803)) (node (lf 3195149) (lf 828759099868315690) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 136347495383064) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 12885426234) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 738667307118788620) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 954875276826345496) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964745) (lf 131948912312378) (lf 48933166964745) (lf 48933166964745)) (node (lf 16711999717) (lf 6272586616372495335436) (lf 16711999717) (lf 16711999717))) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 1080949679992553500) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 128656283091016) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 972865486348091412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238247673875) (lf 100064887046198) (lf 30238247673875) (lf 30238247673875)) (node (lf 100617327796375) (lf 954857684640153644) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068439) (lf 15301640288) (lf 135804653068439) (lf 135804653068439)) (node (lf 206716307161204) (lf 7010528447911373914144) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6375596059) (lf 15704612970) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 105565330604086) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 5903651732698609958920) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3162463) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1026938369496236056) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 7822338327135587500096) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076604459) (lf 7305631306099873546252) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 116557561364504) (lf 1187975) (lf 1187975)) (node (lf 3288702993) (lf 8486403079600620503068) (lf 3288702993) (lf 3288702993)) (node (lf 131955221430416) (lf 8634103159368411021388) (lf 131955221430416) (lf 131955221430416)) (node (lf 16175194289) (lf 828747003898052630) (lf 16175194289) (lf 16175194289))) (node (node (lf 13745439023113) (lf 900825487919087680) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665770) (lf 9150449846254446313516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 128658296356966) (lf 66526426882121) (lf 66526426882121)) (node (lf 892989) (lf 7969741127546529169444) (lf 892989) (lf 892989))) (node (node (lf 53328528793625) (lf 85768349646872) (lf 53328528793625) (lf 53328528793625)) (node (lf 46734412161093) (lf 116560447045686) (lf 46734412161093) (lf 46734412161093)) (node (lf 6913040483) (lf 6272640657369000624136) (lf 6913040483) (lf 6913040483)) (lf 3424553))) (node (node (node (lf 1368199) (lf 3359079) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 15704342552) (lf 33538393350181) (lf 33538393350181)) (node (lf 8634004080183119200394) (lf 1026926274868412480) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742821) (lf 7010555458514021908492) (lf 7315742821) (lf 7315742821))) (node (node (lf 2214731789) (lf 1026906486276390940) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880016) (lf 116558702215196) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 46734814781461) (lf 1026937269984690260) (lf 46734814781461) (lf 46734814781461)) (node (lf 974899) (lf 891813891356016662) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 1053954472319729740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 954857685445673004) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 136903762043093) (lf 104465953628222) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163))) (node (node (lf 864779649745649808) (lf 1080958476085461016) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377215173) (lf 128655075131446) (lf 125908377215173) (lf 125908377215173)) (node (lf 13134604257418382426148) (lf 7231979435594699227144) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3408183))) (node (node (node (lf 221195) (lf 3441009) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 94568469331996) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758931085) (lf 112163608428616) (lf 13758931085) (lf 13758931085)) (node (lf 15906676941) (lf 747682203089190932) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 963864887586111532) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 131951865233436) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 128657088397396) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 6272640667264605274138) (lf 958549) (lf 958549))) (node (node (lf 85837127663780156267462668) (lf 14362435670) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913386528) (lf 125355869110316) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122060556288154) (lf 855758700151996424) (lf 122060556288154) (lf 122060556288154)) (node (lf 3211535) (lf 7453340383171314171946) (lf 3211535) (lf 3211535))) (node (node (lf 15235113123) (lf 954868679756480536) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 112156629106746) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 101164465160204) (lf 15504007335) (lf 15504007335)) (lf 3473729))))) (node (node (node (node (node (lf 548871) (lf 3195205) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 1080969471201902616) (lf 11611185315) (lf 11611185315)) (node (lf 127008023060679) (lf 1026937269984591930) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 972854491231715340) (lf 16577781927) (lf 16577781927))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 819740900531290140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 116561655005256) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 891797393312530452) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 1116987274648551468) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 7527091331768779194412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 1080981565830070358) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 828755800259641370) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017759898) (lf 1053967666459263076) (lf 120957017759898) (lf 120957017759898)) (node (lf 141300197744801) (lf 128654404042796) (lf 141300197744801) (lf 141300197744801)) (node (lf 6510321741) (lf 5682272789415183171592) (lf 6510321741) (lf 6510321741)) (node (lf 3178773) (lf 891813893100847152) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3457357) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 1117004865827602456) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512069) (lf 15704342586) (lf 13490512069) (lf 13490512069)) (node (lf 16712081637) (lf 7305604284502109274124) (lf 16712081637) (lf 16712081637))) (node (node (lf 7527046280383705464964) (lf 3473789) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040468655) (lf 7822284264148849655836) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 8486457149184428113996) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 909820588183601172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84023517546404981246148614) (lf 1080963975456096310) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 1116987273641410604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076770979996205891734) (lf 1117021358502264928) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249018073) (lf 7969786161343779700768) (lf 17249018073) (lf 17249018073))) (node (node (lf 10805829783) (lf 16644104312) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 7822338321638029361206) (lf 13356277955) (lf 13356277955)) (node (lf 1576312102153994270) (lf 6493974564656153624584) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3391773) (lf 972886383511928902) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 129204361732267) (lf 126450683084824) (lf 129204361732267) (lf 129204361732267)) (node (lf 14564270217) (lf 8855355995265201438784) (lf 14564270217) (lf 14564270217)) (node (lf 131407411962059) (lf 828753600296828940) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433739) (lf 1105944) (lf 1433739) (lf 1433739)) (node (lf 62126769446929) (lf 8412634117704157593628) (lf 62126769446929) (lf 62126769446929)) (node (lf 14430150867) (lf 126457528238156) (lf 14430150867) (lf 14430150867)) (node (lf 16175177905) (lf 7969714098252183502870) (lf 16175177905) (lf 16175177905))) (node (node (lf 18143619751945) (lf 954873077803057159) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362575931) (lf 8412616112101741101100) (lf 4362575931) (lf 4362575931)) (node (lf 53332287332377) (lf 136355548954736) (lf 53332287332377) (lf 53332287332377)) (node (lf 1941725) (lf 7969786163542802956324) (lf 1941725) (lf 1941725))) (node (node (lf 35736342700049) (lf 10469212184) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505150469) (lf 117659958689846) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789635) (lf 6494019600652427411464) (lf 15369789635) (lf 15369789635)) (lf 3244331))) (node (node (node (lf 4899086345) (lf 3391851) (lf 4899086345) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 7084324429206577840156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 8486529200181396406336) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194605) (lf 7453376395475658784780) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731940489) (lf 10469212171) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 1035913683048071196) (lf 1466531) (lf 1466531)) (node (lf 119311307530437) (lf 14227865684) (lf 119311307530437) (lf 119311307530437)) (node (lf 679987) (lf 6051252716781923729434) (lf 679987) (lf 679987))) (node (node (lf 10671579283) (lf 1026937272601968724) (lf 10671579283) (lf 10671579283)) (node (lf 864796144030826654) (lf 116559775957036) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136354006221012) (lf 6051162634893771505672) (lf 136354006221012) (lf 136354006221012)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))) (node (node (lf 2885984291) (lf 12214255640) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 954868679756480570) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789605) (lf 7969876220142187741192) (lf 15369789605) (lf 15369789605)) (lf 3440955)))) (node (node (node (node (lf 286739) (lf 3227975) (lf 286739) (lf 286739)) (node (lf 15369347237) (lf 954873077803057176) (lf 15369347237) (lf 15369347237)) (node (lf 8486430125394151096454) (lf 1117009263874179130) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 127008828350631) (lf 5903633720499123699724) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 900805692213379100) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 117661166649416) (lf 6375989319) (lf 6375989319)) (node (lf 61030076833839) (lf 765699900402040852) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 945853788618670227) (lf 11543863340) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107957911) (lf 8412535047308448284716) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 125358687682646) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 7453340374375221149722) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302559) (lf 15301959780) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 864791188308705334) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241755165) (lf 828744803935240200) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 7969849220534656024624) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 2617548809) (lf 1026937269984591896) (lf 2617548809) (lf 2617548809)) (node (lf 13490512009) (lf 7822320312737077985344) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122824) (lf 8781343810401557757964) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 253969) (lf 85771235328007) (lf 253969) (lf 253969)) (node (lf 12819226791) (lf 8486367050803601473564) (lf 12819226791) (lf 12819226791)) (node (lf 16174915785) (lf 117661435084876) (lf 16174915785) (lf 16174915785)) (node (lf 1974385) (lf 118759604551700) (lf 1974385) (lf 1974385))) (node (node (lf 118209782145171) (lf 125353654517818) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 126459138850916) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315055288) (lf 972878685319921696) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819095707) (lf 819740897712504856) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 112162400469046) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051105) (lf 7305631303900850290696) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244321) (lf 7305793463174249873470) (lf 3244321) (lf 3244321)))) (node (node (node (lf 882795696314450053) (lf 3539297) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1053937981860438154) (lf 786456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 99740291179273090748661770) (lf 8486457142587358347328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071986469458690250) (lf 828755799320117260) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695879) (lf 819740903416971292) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 112160655638556) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761491) (lf 131955086458956) (lf 1761491) (lf 1761491)) (node (lf 1974449) (lf 7969741119849947774998) (lf 1974449) (lf 1974449))) (node (node (lf 10330573015638421454868) (lf 1117002667811340360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 4362575901) (lf 7822338316140471222316) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769417) (lf 747674512212148236) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248952513) (lf 8781505953182282924068) (lf 17248952513) (lf 17248952513))) (node (node (lf 87046200935750735069642768) (lf 900814488306286616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571876035) (lf 1080963973644025910) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 7010555456314998652936) (lf 15504007331) (lf 15504007331)) (lf 3391789))) (node (node (node (lf 900799099506311300) (lf 3162479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 7895981168451274506268) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832738507) (lf 128655746220096) (lf 14832738507) (lf 14832738507)) (node (lf 16175177963) (lf 747680004065902612) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715081) (lf 94561892663307) (lf 10805715081) (lf 10805715081)) (node (lf 12416606373) (lf 10469769244) (lf 12416606373) (lf 12416606373)) (node (lf 118761551708356) (lf 9150611997831264501844) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 14227767307) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 1035922479141093420) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967087259) (lf 7969624018563054534664) (lf 14967087259) (lf 14967087259)) (node (lf 3260681) (lf 8781505954281794551846) (lf 3260681) (lf 3260681))) (node (node (lf 11476967587) (lf 125351036928024) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1053947873035026490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1062975421309026468) (lf 675616911396077580) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3244351)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 3691372583) (lf 1053952271081603096) (lf 3691372583) (lf 3691372583)) (node (lf 1646665) (lf 125351037239354) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 5903651734897633214476) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 1026906483658801180) (lf 4228243499) (lf 4228243499)) (node (lf 1695943) (lf 125357748158536) (lf 1695943) (lf 1695943)) (node (lf 13503516619794991923246) (lf 882793492458504212) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182981044251920580612) (lf 918834388870463542) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 100067101294636) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 1053967664244621408) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117028512710705334) (lf 6494001599448057430048) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6375612447) (lf 1117021359777448042) (lf 6375612447) (lf 6375612447)) (node (lf 1153027620231053472) (lf 7379562420672666271798) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832804045) (lf 7969669054559328321544) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 7969885249331675054128) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 162730271342600) (lf 1117009263874179096) (lf 162730271342600) (lf 162730271342600)) (node (lf 1646789) (lf 8633977051981774651456) (lf 1646789) (lf 1646789)) (node (lf 136355549855944) (lf 828750301761896460) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 647199) (lf 100064886702104) (lf 647199) (lf 647199)) (node (lf 4362477615) (lf 7822320292945868685340) (lf 4362477615) (lf 4362477615)) (node (lf 131955221430472) (lf 1080976068271931468) (lf 131955221430472) (lf 131955221430472)) (node (lf 16175194349) (lf 5903651740395191353366) (lf 16175194349) (lf 16175194349))) (node (node (lf 963870386419851398) (lf 475147) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 136352328261814) (lf 8486367059599694495788) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 131956697071716) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007709) (lf 7969885240535582031904) (lf 1007709) (lf 1007709))) (node (node (lf 14966841503) (lf 918820090991050776) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 8634031089679745056822) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457348640) (lf 6493992579054663139336) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3260711) (lf 8781623061066245931070) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 26941055131685) (lf 1117019159478976536) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 116561118134336) (lf 15772262603) (lf 15772262603)) (node (lf 1071985919098699946) (lf 7453250294686092181516) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 7600842271574581133446) (lf 954848892238331932) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 8634031075386093895708) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1728659) (lf 8634040113371674230868) (lf 1728659) (lf 1728659)) (node (lf 1007735) (lf 828759098526138390) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 954875280517398604) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 8633995055385167888428) (lf 35738356211759) (lf 35738356211759)) (node (lf 103971162662587912732344344) (lf 972865488697360416) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745649808) (lf 94564442800152) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747322053) (lf 8855464076158700388406) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 891813890416492552) (lf 1876069) (lf 1876069)) (lf 3178801))) (node (node (node (lf 109960827576452) (lf 3342703) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739125901) (lf 8633850931400998748188) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 7822338331533634011208) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177957) (lf 972859988789870612) (lf 16175177957) (lf 16175177957))) (node (node (lf 1319057) (lf 918828887084204043) (lf 1319057) (lf 1319057)) (node (lf 1507492) (lf 126454307012636) (lf 1507492) (lf 1507492)) (node (lf 52232775721031) (lf 126458065109076) (lf 52232775721031) (lf 52232775721031)) (node (lf 135255098540210) (lf 6272631660065350516762) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 51129505521677) (lf 1035945571368353878) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441187619047702576) (lf 11543511084) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14161633435) (lf 747672307484491784) (lf 14161633435) (lf 14161633435)) (node (lf 3244301) (lf 7453277332776530870314) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 475160) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 109957605818426) (lf 1630279) (lf 1630279)) (node (lf 13208400238163494748198) (lf 747674506507747340) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 963882476215304216) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166948361) (lf 136347495694394) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504023753) (lf 6493947545257412608012) (lf 15504023753) (lf 15504023753))) (node (node (lf 112711552835717) (lf 3375485) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449600047) (lf 1116978477548388380) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 131954818023496) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 101166210138132) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238650343447) (lf 1026920779927552054) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322663) (lf 1026915279751823404) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 1053968763756265568) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693419988264583256) (lf 7453250305681208459296) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 4228112407) (lf 16107233392) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 7896107283534492270646) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 6272586614173472079880) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 909831590682116158) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3211615) (lf 2483200005) (lf 2483200005)) (node (lf 58827831877675) (lf 1080981565829988376) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490495625) (lf 918839883542921280) (lf 13490495625) (lf 13490495625)) (node (lf 109412288176133265261609002) (lf 7453205258689818394636) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302673) (lf 117656804573208) (lf 1302673) (lf 1302673)) (node (lf 7583703085) (lf 9150485866255372320796) (lf 7583703085) (lf 7583703085)) (node (lf 131955221397648) (lf 8855464088253328293964) (lf 131955221397648) (lf 131955221397648)) (node (lf 17248952559) (lf 6125039690877872898070) (lf 17248952559) (lf 17248952559))) (node (node (lf 48929945346069) (lf 1080969471201902603) (lf 48929945346069) (lf 48929945346069)) (node (lf 94905178124558541550665754) (lf 105564659515436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106505241) (lf 131956831289446) (lf 48934106505241) (lf 48934106505241)) (node (lf 761917) (lf 6494019616045590200356) (lf 761917) (lf 761917))) (node (node (lf 35736342732825) (lf 1026906483658555416) (lf 35736342732825) (lf 35736342732825)) (node (lf 55530505183301) (lf 963870382258569270) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181475939) (lf 6494001586253917896712) (lf 7181475939) (lf 7181475939)) (lf 3457321))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 16107044888) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1035933474257371200) (lf 1679437) (lf 1679437)) (node (lf 7315742797) (lf 7453277316283856453644) (lf 7315742797) (lf 7315742797))) (node (node (lf 3288473613) (lf 1053928084040663068) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564863632) (lf 963856088607408156) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48933972254741) (lf 1035944469373648980) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007715) (lf 972878684648833046) (lf 1007715) (lf 1007715))) (node (node (lf 10404098780955983101962) (lf 13690830859) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11732417495893667069982) (lf 8486457131592242069548) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 136903762043081) (lf 630578715964833800) (lf 136903762043081) (lf 136903762043081)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 105563922088080) (lf 1116987273641295896) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111478853765) (lf 131953610063926) (lf 117111478853765) (lf 117111478853765)) (node (lf 13134604253569890156580) (lf 7305766411889671651336) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473719))) (node (node (node (lf 352267) (lf 3457393) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 819740897981153308) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738445) (lf 7896161336625625464904) (lf 14832738445) (lf 14832738445)) (node (lf 15906676909) (lf 765696601867108372) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812111379) (lf 94567328907308) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 136349911810076) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511432038939215151126) (lf 131955623329876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 828753601236353050) (lf 2023543) (lf 2023543))) (node (node (lf 88521223397517) (lf 125353654517856) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389105) (lf 8634112148975479734316) (lf 106115691389105) (lf 106115691389105)) (node (lf 120960373571738) (lf 882780298318872584) (lf 120960373571738) (lf 120960373571738)) (node (lf 3244303) (lf 7969849217236121141290) (lf 3244303) (lf 3244303))) (node (node (lf 8338730055520019054755) (lf 963875879145439256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1026932871938015290) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 855760899175251980) (lf 16577847527) (lf 16577847527)) (lf 3506497))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 1116998268757737496) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 1035944469373550650) (lf 127008023044291) (lf 127008023044291)) (node (lf 15503777959) (lf 999876089398591500) (lf 15503777959) (lf 15503777959))) (node (node (lf 1663115) (lf 3506547) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 8855256896282189807644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 963880277863219272) (lf 5302214727) (lf 5302214727)) (node (lf 62129856929839) (lf 972862187813158932) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 11543085063) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503480342) (lf 7822239236948668891180) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653084887) (lf 1117010363385905238) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 7010528444612839030810) (lf 7986667575) (lf 7986667575))) (node (node (lf 990879889489084556) (lf 1117018061242564708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115288670369) (lf 9150666019036560490540) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321693) (lf 5903633718300100444168) (lf 6510321693) (lf 6510321693)) (node (lf 3195157) (lf 972878686393663536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652230) (lf 13690830872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 110514274869385) (lf 16107044922) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175112393) (lf 7453178237092054122508) (lf 16175112393) (lf 16175112393))) (node (node (lf 7527046286980976582794) (lf 3506557) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 7896071240443822080028) (lf 11745452199) (lf 11745452199)) (node (lf 13893214409) (lf 8855392030659290234956) (lf 13893214409) (lf 13893214409)) (node (lf 1080995317913600174) (lf 101166881308692) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 84023517546408279848181766) (lf 12214919222) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076626847213796245654) (lf 11543199788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061472918) (lf 15704342624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018041) (lf 855785095008075808) (lf 17249018041) (lf 17249018041))) (node (node (lf 12819112095) (lf 16643981323) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 7896125297933001785398) (lf 13624713411) (lf 13624713411)) (node (lf 14967038159) (lf 828750301493461000) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 999907981276201030) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 129204227498147) (lf 128649974775832) (lf 129204227498147) (lf 129204227498147)) (node (lf 1663051) (lf 112163071557696) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 7453232280287582666764) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695883) (lf 196619) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 8486421093999130017820) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1745107) (lf 8855491109851092566092) (lf 1745107) (lf 1745107)) (node (lf 16175177905) (lf 828752501456273430) (lf 16175177905) (lf 16175177905))) (node (node (lf 48930482233365) (lf 109960223260744) (lf 48930482233365) (lf 48930482233365)) (node (lf 4094124077) (lf 8633977040986658373676) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 972852294557827080) (lf 66526426865737) (lf 66526426865737)) (node (lf 17181802716) (lf 855785095276511268) (lf 17181802716) (lf 17181802716))) (node (node (lf 53328528744465) (lf 819749693805658136) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926090784102505085681668) (lf 1026920777310273590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789603) (lf 7453250292487068925960) (lf 15369789603) (lf 15369789603)) (lf 3260715))) (node (node (node (lf 4899151881) (lf 3441003) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 7379472334386467536924) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 125357211287616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693645) (lf 8781559983183671934988) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 10470121500) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 1053928081825988636) (lf 1466515) (lf 1466515)) (node (lf 121510599237829) (lf 8486529211176512684116) (lf 121510599237829) (lf 121510599237829)) (node (lf 111830139851395718072385586) (lf 6125039693076896153626) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 711654513434574986) (lf 1053958870366240852) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550638) (lf 963864884700430380) (lf 105565935550638) (lf 105565935550638)) (node (lf 1117012018962530504) (lf 6272523563778688778248) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3178761) (lf 7231979452087373643814) (lf 3178761) (lf 3178761))) (node (node (lf 2886000675) (lf 109955995090968) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 105559559241786) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 7969885227341442498568) (lf 125909316706469) (lf 125909316706469)) (lf 3473723)))) (node (node (node (node (lf 548883) (lf 3260743) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 963880277192015896) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486466154191170060422) (lf 14227767354) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 135805726941383) (lf 6051207673089068548108) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 918820090991296540) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 1117002666804510792) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 792721498568917012) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 100064886734902) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015777091751) (lf 8486322023603420708908) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 126458199326806) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 6125057710773940551712) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 954863182198292534) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1810645) (lf 7010438362724686807048) (lf 1810645) (lf 1810645)) (node (lf 3227927) (lf 8781505959779352690736) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 3288653833) (lf 1035944469373550616) (lf 3288653833) (lf 3288653833)) (node (lf 14564270279) (lf 7896107289032050409536) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855972) (lf 6051252709085342334988) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 385041) (lf 85763786211335) (lf 385041) (lf 385041)) (node (lf 16040452263) (lf 8855301932278463594524) (lf 16040452263) (lf 16040452263)) (node (lf 13758963857) (lf 1026932871938179148) (lf 13758963857) (lf 13758963857)) (node (lf 202317723713644) (lf 972881979022753812) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 819742003734659206) (lf 128652189450298) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 7896071249239915102252) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 8855491123045232099428) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007723) (lf 1071957877122252832) (lf 1007723) (lf 1007723))) (node (node (lf 14966579355) (lf 85765799510040) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 954863183003811894) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 7969714090555602108424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277089) (lf 7969876249829001691198) (lf 3277089) (lf 3277089)))) (node (node (node (lf 73735) (lf 3375461) (lf 73735) (lf 73735)) (node (lf 1053936882281627786) (lf 1117018059967332376) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12175328513094792527882) (lf 8634031095177303195712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1071986469458690218) (lf 7010528436916257636364) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433759) (lf 85771235573788) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 7896161312436369653788) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 136353133035596) (lf 14430134467) (lf 14430134467)) (node (lf 17248952497) (lf 828755799991205910) (lf 17248952497) (lf 17248952497))) (node (node (lf 10330573011789929414664) (lf 13422878792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094009373) (lf 918828888426643500) (lf 4094009373) (lf 4094009373)) (node (lf 53332287234073) (lf 765688910319009804) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303889133760) (lf 6494019617145101828134) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 87046201075363972919787536) (lf 918828887084204056) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289283) (lf 1116992771199860790) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 7969786148149640167432) (lf 15772442819) (lf 15772442819)) (lf 3440941))) (node (node (node (lf 900799099506311300) (lf 3260783) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577771) (lf 774704904257503260) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980237) (lf 9150666030031676768320) (lf 13758980237) (lf 13758980237)) (node (lf 15906726117) (lf 792716001010696212) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456905) (lf 94567328596012) (lf 11879456905) (lf 11879456905)) (node (lf 12349489316) (lf 8634103132980131954716) (lf 12349489316) (lf 12349489316)) (node (lf 120960574963908) (lf 125358553464916) (lf 120960574963908) (lf 120960574963908)) (node (lf 1859795) (lf 7231844337501482516506) (lf 1859795) (lf 1859795))) (node (node (lf 15944730714125) (lf 14228217940) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015575691422) (lf 1053936877919010860) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832722075) (lf 675614712372822024) (lf 14832722075) (lf 14832722075)) (node (lf 3326217) (lf 7969876236634862157862) (lf 3326217) (lf 3326217))) (node (node (lf 12013838499) (lf 126450682773528) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 1080969471201902650) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 693631310173995020) (lf 1892455) (lf 1892455)) (lf 3277119)))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 1117002666804314136) (lf 6912663591) (lf 6912663591)) (node (lf 48933166964805) (lf 126450683084858) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 6051225687487578062860) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 1035913683047759900) (lf 7449468971) (lf 7449468971)) (node (lf 1827023) (lf 126457259802696) (lf 1827023) (lf 1827023)) (node (lf 132507192090855) (lf 891800691847462932) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182981046451145187332) (lf 954863185889493046) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802102669479) (lf 864785690750566444) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1080989262411497568) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 828753601639006240) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 15704580202) (lf 2080595991) (lf 2080595991)) (node (lf 1153027619828400288) (lf 7822284278442500816950) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832803997) (lf 8191029983444245594120) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 8781623053369664536624) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 2483101701) (lf 2483101701)) (node (lf 162730942447624) (lf 14227767320) (lf 162730942447624) (lf 162730942447624)) (node (lf 13490495625) (lf 9150485886046581620800) (lf 13490495625) (lf 13490495625)) (node (lf 136355549839560) (lf 7010483400919983849484) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 81605370723245044590002182) (lf 9328607256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7583703087) (lf 7896107269240841109532) (lf 7583703087) (lf 7583703087)) (node (lf 113263389507728) (lf 13690994764) (lf 113263389507728) (lf 113263389507728)) (node (lf 17248952559) (lf 6125012669280108625942) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 1138746) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638576050203) (lf 8633941012189639344172) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 136354743648356) (lf 66526963769431) (lf 66526963769431)) (node (lf 958557) (lf 6272640672762163413028) (lf 958557) (lf 958557))) (node (node (lf 1318945) (lf 954848888546885656) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8855392018564662329398) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098144) (lf 828752500516749320) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3309863))) (node (node (node (lf 1122439) (lf 3506533) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 15435874328) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 963875879816708160) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 7969759128750899150860) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 963856091493089308) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 8855392004271011168284) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 974947) (lf 7010555464011580047382) (lf 974947) (lf 974947))) (node (node (lf 32437673631771) (lf 112159514951756) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576148527) (lf 8855355984270085161004) (lf 34638576148527) (lf 34638576148527)) (node (lf 103972048106303450790821912) (lf 101166210785318) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260675) (lf 7969786164642314584102) (lf 3260675) (lf 3260675))) (node (node (lf 88521290514576) (lf 1026915279751708696) (lf 88521290514576) (lf 88521290514576)) (node (lf 125907840344261) (lf 125356540198966) (lf 125907840344261) (lf 125907840344261)) (node (lf 59930162520133) (lf 972878683709308936) (lf 59930162520133) (lf 59930162520133)) (lf 3309873))) (node (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 8855211860285916020764) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738501) (lf 918844281589432392) (lf 14832738501) (lf 14832738501)) (node (lf 16175177933) (lf 720660604922314772) (lf 16175177933) (lf 16175177933))) (node (node (lf 1450129) (lf 918828891312324652) (lf 1450129) (lf 1450129)) (node (lf 1499191) (lf 8855491083462813499420) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 8855491114249139077204) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 6493992588950267789338) (lf 991349) (lf 991349))) (node (node (lf 33537050976269) (lf 1053959969877868630) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441187619047702560) (lf 8634103141776224976940) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 122060556353738) (lf 792708304429285384) (lf 122060556353738) (lf 122060556353738)) (node (lf 3293453) (lf 7969786166841337839658) (lf 3293453) (lf 3293453))) (node (node (lf 15235080355) (lf 900825483422728216) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 13422362682) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911075) (lf 765688905285664780) (lf 16040911075) (lf 16040911075)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 112156629106712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061188665412) (lf 786490) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16712081639) (lf 828747003226963980) (lf 16712081639) (lf 16712081639))) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702699) (lf 10469457948) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 136352864600136) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 855775192826560532) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 47832447000599) (lf 1035927979182309430) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 1035922479140782124) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571270) (lf 1080990361923141728) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716307144792) (lf 7969759139746015428640) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 6375596055) (lf 16107044875) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 900819987475267638) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 7969687068957837836296) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277083) (lf 972881985465417790) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1117010363385823256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1777865) (lf 8412634137495366893632) (lf 1777865) (lf 1777865)) (node (lf 109412288167125515646877738) (lf 7969714092754625363980) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433745) (lf 117657073008664) (lf 1433745) (lf 1433745)) (node (lf 62126769446957) (lf 109961632350236) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955087179920) (lf 9150611993433217990732) (lf 131955087179920) (lf 131955087179920)) (node (lf 141303419363505) (lf 6493974572352735019030) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 18143619768329) (lf 12886007872) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178124558541550600218) (lf 7527172396562072010796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882073) (lf 136354877866086) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020074998952721350716) (lf 7969759141945038684196) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 53328528777241) (lf 1035913683047514136) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042054213) (lf 8412679167994082541622) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 828753600028393480) (lf 7181492323) (lf 7181492323)) (lf 3522857))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 16643981336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 1080969471202164800) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742765) (lf 7969786150348663422988) (lf 7315742765) (lf 7315742765))) (node (node (lf 2214731785) (lf 1080949681804935196) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 9150548916650155622428) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 1053958868151566420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007699) (lf 1071957876451164182) (lf 1007699) (lf 1007699))) (node (node (lf 10404224882845061103626) (lf 13691347020) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11732412989545260630046) (lf 8634031084182186917932) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136903762026697) (lf 5534653800828964536328) (lf 136903762026697) (lf 136903762026697)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 105563922071696) (lf 11543085080) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907571875973) (lf 136351656640566) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 7969849198544423469064) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522871))) (node (node (node (lf 614411) (lf 3482023) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 7379517370382741323804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15906480269) (lf 954873078608461896) (lf 15906480269) (lf 15906480269)) (node (lf 15906480301) (lf 101165404733460) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 1026915282369413164) (lf 5570207763) (lf 5570207763)) (node (lf 11437260579116744491030) (lf 819749694074175532) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511405016791359471638) (lf 136353669906516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 7305658335394219212826) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 128652189450336) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389089) (lf 8855473077860397006892) (lf 106115691389089) (lf 106115691389089)) (node (lf 122059885199514) (lf 891787497707831304) (lf 122059885199514) (lf 122059885199514)) (node (lf 3260687) (lf 7969903260431649685546) (lf 3260687) (lf 3260687))) (node (node (lf 1351717) (lf 105559559241752) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1053954470104891450) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 882782497342128140) (lf 16040911047) (lf 16040911047)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p32060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec1094e9980b206940974e3d9c7a05b40b58e029c7b38f40b78e98a177066402982fb2175444635c84bc88270174209510f8ce60a0a3f8c8410fe1207e3f9881ea21b0a8c1be836b017a42aa3ccc8990f31442e04181af21b144260d280d4a20f07ac1095105880a14923e1c7c304853f5e0428fd6a207015c021806e8eff039c0ee40b78efe02da841c04100ae420a880c0431ff943fe0d48184a1fb03dc24a80d4a1b303dc3c7c49701a901d602280748efb013c05b804f0efa22243c790d9024143ee1b981caa1f301f483f50f78eb21d9a440c88121eb20043ff837aa1bb016c21590dca1e71254878c42b097943be1cf90daa1d303dc87450ed882a1fb2875c80b1033226c40c50e9810a0a7c06a5061816e418409150e780b60a8406a50e1833201ec87050e586e20d72871c0f701a9438608082fb20fd437e06082daa1bb181c20847838f0602da86dc63b089d436617b8220a1af0f442f650d5857231c2857c13f215d1de63bc80b68fdb1b3425e47b38f6622243f6835c910b228444286e6a1a70d4c4fa487d819e032443e47ef90e21fba868c6cd05ad433e831879c8ea7004c05b87530ea11f2642087c89013021440450cd81a612f2865c0590366142409850c9834a0772863c6cd1fdd201e4448806a18b1aec7f7435f866e0d7a408c7f310211dee3bd80b6a1870e1c0ee50c1806a013c06f816b00d21e1c08850bfa1520dea82fc1eb20bd42f63b58774a1770404090423f866e08fa84ec05b213942e60d690b785460daa85ac23321671ef444950b186960ae41bd47e391421f8a857c04f01be06440e5812120c61eb2856c7c910821dda855c6cd05b542a644787f8a14f03cc0ee50a583fe0bca851c2a10441428638d909f8e7e2234450889e8f7b21fc3de47618ec220ba84ec2a110f9426e21584b8a1330b041ba47f5839216da3f0c7e111561fd2447c891111d1e063c080b690572284415476586ea1d943f05097835a0dba84ac21305e51e1e3c3889b0ed1424e021806aa123126406a507381ca41ca035c05700d5414602c81b120a11f0e05b87530f851f0644c87c0a033010c80c508f80ae03c42218072a11b079c2f88218a11722243d9406b81e201aa844c7ad0ed722243b5508782d6072a842c0bf03b9420e072806aa10304fc0e5507f80a202dc8308128a0fb22ac3f0507b81ea077283cc0d106dd1dce44d87729fb31b9c39f8fd9110541de44d87c2a0eb063c0b680b701221de444c8770a0e7020402080a0a0e31df405b506f816e0ff43be880d91122032836c39f09f61002835c0431ff541a6043906789260352832d061016d1f5e3eb80b6a0c722243c750618f1e22243be47d78efe403c090475b8eb61f5a3c5c8990f15412605b90490ecd417e156805b061e08823cfc8710f3d41760cb81208f37226c3cd505b85060a1c04282a9101307b41284759913220223a9c89b0ef500160ae879b0f3e1d4c3ac877b103a02dc002844aa0b31ea40e6505781c6072c05b90490f511ed605e82d28f231e4443887b4a0ab072c08887ab20a7226c3c3504d810a41323dbc75b0f6d21964508864a0a30c44097504f8f6e02dc3ad8780a09b0aa4126504b86fe0d9a21dc43b00e1412644c8778a08f02fc1b74fe780b60ab443ec1eb044101c602b80708ebf1d7c43e4369808a3f9a1b3c369019e0d9a822c0d106d5410e1ea87df8b2a13a23b1c7630fbd41060fa81f70de91d863b088948feb1fd41bb503f8dfe1c62813d0270fc11d76447875d0ff20dd281ec2e305e140b639f85b5205a227a81dc70d065e1cb2198c70d0e960cc4396503983de00c23b2c7650fe940de0f68047042540d6262855b09d540ce26290318b2e13aa817c7f50fb322ac3ec502d91422112815c5910e8d40a608f8302905b224441650279156222a812c0f305a5408e4148833915620ca165c2d105960352810c6b50e8d211e3838539023e13f2162c2a90491071616281c506f512fe38c85b1111e224442344b5896a030425f501f803200b41f5501d810a07b4154824aa0371464288810ca033015c2228070a02f1d0c0ec81d7034e0e423f5c8990fd5405606080d103ad404e02e840d0e1e102a808c80f201f21c43c8500d80ba126c805c40d201317e430186f4a00f031c0668030a00b1be42f081f18e7e214c44888a283df07bc0f886f48a431c3c290805d09361032801c05d0936102a036c05701ea11040365001894a03527ffc0ed034a075a7fec0ed1ff520ee0768057087601b20efc899107507660ef80bd03b13fee02b844300dd3fe633f87469fef125c25e4ff5819e076a7f9c6370c621c2437a4ff180ae03bc0374fe580ae3f927f7c0f3070e0b6a7f6c2a50d51149e29386eb0a413fae24a8fe980ba10841d2840c9fcf015c0788fe5886e01b27f1c495085a102a7f0c4cf09a21bcc7ee82ee9fbf1cfc1ba889f11421fda7eec211041200c238ec7030aa21c727edc5990e8d3f66455889c9faf0aac1264fd583e609227e9c6f70e36176c7e8c88d10a322844284fcf84c21cfc3e8887f11493f3637982f09f971bdc380853f0e393f2637b854d0e3d3f1e37b87030e393f161a6834f16713f0e557834b14ed3f0626484cb00613efe33282bf0d653ef639882e106a60d1419d4fbb8cc616142314fb9857e19941304fb7842e08ca38cc6f70e31) (ReplayFast.packedGroup 6 0x47be26384eea3db083417951eb8e2614a28f4c7130649479e1ed91e5898a13b28f1c3db09e1478644388690c7d477e26284eaa3bb0f842f651db8b8619328ecc59108aa15da416c82d09c1475e154836aa3ab1d343a351d3911e138436c8718a3a3198c23251cf87c213ba8e6c5c70b8a00c28dfc587237d472e2a1818b036e16da8e4c4c70aed42a6854837684cb0afc13251c78b021d1a8e2d09f0e31470e0f6824aa38301fc03c8464a37b01fc03e91bca37f01ec03c834d02f3070c0bc51bd8b7a18fa84bc2a9212d46ee03f848b0ef146e62c8857c88470e94211840aa36f012405151b5835203d43c751b380a213ec4449011025146c63c58770a35f05c40474f958b9219321adc28f06e61e043f8835a9f2300e420c83fd21ee01a2733ce671f2a10747c84e678832106c7c94e659cce17c473251ad8082028a2d3c5a7099a15da8d5c1ab0206059a8d4c67f0905469e08481669fcb03bc0228fe4a34b06ac09751a384260b941785149874a14648a4514f8cde453a8d0c167021615da8cfc44100e544560da85aa8c1f174488a46098c12183c37a519d8ba61bd28cdc0cf03b946662cb8746a32f420c0c151958b3202928c9c3b1075e1bd23e1c07d052a0cdc3e1518f8302463c8c8c38d0e8d463e0c087470d9e0b6c16e80d3013e12ea8c6c495081943be13d90eea3170e243a3518985c60bba8c3c0ef230b110c03950ab81ee42aa8c1c4a10825460602c81b101a942f685e8090a2ff117425b517d836604ba8bdc6710ca545e68178374a2ef194c46e5175854a0b4a8b9c2a50d760b5a884c05922111b1e36786c70e8d45c606984b6a2df19dc3a3516d8b2a1d1a121c337052a1e643e0815b001a090a0adc3370332056a8b5c2d305b619e4142516984f2194c37882f0a2cf0a8c0da90d8a2cb19dc7ed5163836a40028b0c5c90ca5457e2ac84c5208545761cd83faa2b71a6406a51598ce60a1288cc1b100b244628abc131005a102a8aac1cd01221dcc3d55153a0160fba8a8c5890e7d0c7e18f83190de940061589000a29f170c329514d8f121dd28a5c66d0ca54526250840aa28f1e640ae5145834e41ea896d12d022141763b5878920c64174034506d81c605c401d906ca28703f408851418b2a13aa836c25720d944fe3958334a27b125420540138246403c009513b892a12da89cc6c90d861d1a89bc0bf017a0daa13ec27d0e8d44d683e889ca2670cb41b75131805e0fb2897c1ef042544b63c58784a25713ec09450598ef24162894c4dd0225449e15886a8a19f048c867815ca24b21043485123874a104a890c4a3074a103287ed08d025d43be23f80a4a1c31ffc39f50db834e0752860c2b106d542b61d2842507dd423608282f0a0eb03ac23d80a4a0db023c8568240a0bb044c2978122a02f03d40eb500d8e7e1ffc1bb500b87560ea437a4fc581ea12da7e1c82711453ee628688ab885e1042454c13f20b90ca6395863486430c8437683288efb016c3be400580fe0012453c0db20e9017602e900a8a43148429148a5875a403211fc07d047d228603f90da913f01fc877489b8922169244cc29921c1224602a908c91131224836487f81fa430243ac599202d21ce02e90fc80d3013c034463f8e5e18fa31ec72f0c79177637c85dc8bbf1be42ef415b80f6056a120c07d0481057603d815c82bf01ec0af43fd80aa0ff2047c079011d113603f844c87f701541fd440180aa10021ffc05507fd0866029821882530144094412380a2048a092c0510249049e028812682430144090444b80fe112a048c0790121138e37d84e289c31bec270424380fa090a227c07f089d1c6e37b871a86771cc419d43438e620d0a1a0c73106810cfe398833e867b1cc419e471f8dee1c7a26fc6fb09bd21c67e28fc290db0d2c7dc45e18df217822ecc6f90bb1176e37c85da90bb224442e47bb91221eea429c89110a5212e450889e9047228441147cd91421f323d2c8a10f491d564448754906f222441b478991121e223bcc8990ef1205e44c886c9003226440b47ff90021ffa3f4c8010fd11f4e40087d28f7f20043df47a790021e9a3cbc8010f2d21264258848905f212c41748279096209a434c87f10d1217e43f885e904b21fc412481590fe205242ac87f10a91d5e455875690c722ac431485b9156216a3f9c7f310e9210e3f9884290832104439483f90e220fa41cc87110711ebe43887ae8ea3226c3a848059136201239fc8a90e7d228e453873e913f227c39f489d913a1cfa443c8a50e7d220e451873e8dcf221c373475791061b9a009c75700251d563aa80128ea31d44009511f866e066414a835aa0bb0404028905ca1bb125486e50a380b6428a88ec59720690b1604282c49fc701747f1511b81ea3fda054c0810151029604080a48443016c110445b810e116a114c05b0451089602d82248447016c111422780b6089a128c08504a10926042824884970214125424d810a09327eac0851fa9093e042824e881b0174206412f80b204ba09ac059026904de02c813680e7015c03940a38102028a050c0810141029e04080a682670164099413180b204c2037c05700dd059e0418166881f0174207441180ba1042205c05d0815400e1d690029fe3010c7f8483b808a20ea88cc2b12121445e0a581cca22b173c01847d190fe1f42889c38b0e8e)) (q (ReplayFast.packedGroup 6 0x237c062802704420e1c1be82b3124a39dc46d86570e06230a46dc703010e0204042828503fe1c6c4468851125a236c33085db251a16e48bb49258102021433e927491bf03140138221070e0df449789250102020c0c188df125b38cc71083371b7523760408085050609fc32b87450cfe19cc33e81ff0e621bdc94b88dd0dae1c0c48a891d119a176c1a4858d03e12376398871b111a214446e928d12b224b446d48dd8e6223744ad892d86920e22477c3331352243c38188ef111a1c6a477c33911de49f419989a9121e39dc4678703018a0204042802701062144110871b11261ef43af893303fe24b414182b306fa0e1c1198e211b760bec734816b02de3832497c081010a0b3c94a492d8cae19cc33e892f251a24b2499ce77119e021c040808504fe0a14159837d070e0b3c32b86731c6636ec499892f1c7a18ec3584eb9837e15442db4e7781020214041818303120e1c72dc74505050ce619c89369c83020404185970311387638791049c1721043c0437f9d1205b46f94339a5320ce406180b903ae39da19cc3390e8a0ccc4d482530172021c042823d06fe36748b986509b7702040418e0b1c410dfe19c874325320314061837f1d1936762c083470e621bdc49087030b1e1644941895b0cd647121bfc0c30172075a19cc33313524a641a3873104a6021c00b8085004e0ce41c38ffd06fe367411e8e1d1d723bd26cec0c5004e088404280831df63c0c1178d9c86ff005c7fe8387253203140138221010a0dfc7208e5b1dd236ec1188f4e9dd308b41158dc49cb703140138221010a3cdc79e822f1b6539061c58747002e009c12985e904250dfe1bf8387068e1cc412980870102005c0428027047a0cdc72d8e411d73084c8a7892111ba1c0c75c4e5b84b2095472d4eb987161d1c32b8087002e021401382132226453c4ad83898b1a428219cd27d066626a494c8389067239de71988e691871c6c8fe88928673094c11e83370672230c73b4eb58e9a482273ec0c70186021c04192890b5615ea73bc087010615f44c2c6f305e5230e0438017010a009c109914f118625fc490855125123bb408f89768713094c05c8087002e021401380831cfa08f41c48e1d1dea084c8a78ffb118623744bf81bf1d6a39dc09d8d9a8713094c06280b90102005c013808307120b5c3a386770cda19d44ad88dd04264a6c4c24e7d810a020c75c808501063ba47198e7d027222c270ec0810106096412a8e1c9c83390412b8f42a1431bdc8504e8d86de0e52719c085251e38cc0b6816f1d1938ce9478081010a37dc0b58e32a53702341018e16a3a7160c8e952998b264a5a8e9c6f70a86228c441882f23a5427e37b88bb122e258c84f871c9c6f021c042865f0cd238da814c0870106163c94c4e699cd237b40b68e6aa0471c1c8144ef7898614cc27044fd8b161c1c08f8533021e13f481184e09deb020404280831c2e3bd412b8ef6a533131c2be52978102020c0c44e0ba52e0bec7348eb502e2382a2fbc5f70de94a5e04080831dce39ec0b88e18a26b221c3af86ae9aa71cc404280830682354c89a52958cf20a0a949c8690fcd4a4644388550bb14a3e04080850106386c77481711cf9250e4a1892aa5170a0c062928aa51b16f42ed528b81720b6a93ac20d050949ae398834724d538de4ad914f12b1264e37882f29207240c4c986651201240e32c865f1205388604080831c6e3882776c703251538de93a8e9302de38da4a1c353128538867108eeca5170c0c38c87638ec6225a942c087010a197c334928512414a260438083250f13342be5285a29e2472941c9670a8625fa48dc9170a86246a940c76109c149fe385872ca4fb0094061812ea4f71d7c443482d905a220a93cd1f509bd49de37b8719111a3a06428884b0dba176a710ce8102e2388293ac16b02da37f271fc16f1c7d49ce15381f3044549c61509266a4df0124052526d89420172935c65f047a227483e833a83f307e40fd86f4a4d301f41458780a4cf07ac11152658b5602f425d526381ee12ea930c48b073e17c4200525f8be20ffa92ec10120c1496e22d8591241d496603f84890ef1495e06e80e31ac54956074826d0149494e0d68166a4a303cc0d380d4a49f06a406a524d89461042925c6cd092a12e2924c29f04d6491e0f68248a48b198490a52438bc249067e8871aa47f16f42ef523d8096454a91dc6f71f8e0d2c84f52398d6248de3af8892a46b38140a18dec860f08bc6fa42ff85fe1b6c18352338c761132918c849114544a601f9128a45f021415480d4a45b19c4327522b855a0882914c4dd0aa91e1e20e84dd0f0e01a2913c0fb020237ba3c3c787022541860289060a44b012c01852238b961c4437a47b3852a079c17d87b30431488614581e504aa090290fc1ab020604da90ec50509421042902c49b240941960c89065024d0b7607480a485ab0b7405f82d4a437166490cc09f0315485e151836ea42b16ec2ed5213898614b427052118e961d1a907c4cd0af148362639042a417131c27452098cda1d1a903c0eb097548161d6840ca407214c4335201834641ea1f9c7490e8d0fa61f4801d07e547fe44391fd8ebe1aca8fdc0eb014947e60248473074e0faa8fbc6f10bd947d641788a2a3e7163c26384eaa37b196c8de51f1905621442ec86e109bd119e2c483c108cd) (ReplayFast.packedGroup 6 0x16c02c82e3064d25ee7fd801b044125de817837683fb1bbc37981fc92eb164c0c549718736105c1fd468f80821a3a21dc0450875008e00e8023005200bc7e084ec92df401c20649678946103232ac5c90ca92596303926692c7034406081dc92c30a4406e907092b341041104957852608624aac19d025124de0cb810102d604e4867468f81ca01ba15dc07f0c76079c15d82410f9641dc3f9877b05861a3a15dc2bd0576382c347492b83922486854871e923f127c32283b308b5247602c8131004a035248dc05b0446009c06a4917911a21442ec4915898a244638986f49203199c480490d877e240e2de85d892030ef42ec48ff834e48ba47ec6610b0615041df91f089b71b8426d85de91f7115424148f988c6209c42b48f7910e209423448e78e26147a46ec2e705e523662c28fc31f75235e33f809f050523561e683df0061234e334834b04060ae413448c1809202a2451c087010a4582390c3390116234c46a874b0e42247c460891d114616ec3308081010a49142ec81ff050a19fc17789150dda0ef41e0872d1222157c48b48a38116234c46a872111822474330891f11461d2c428887906720314061836f07220acc35848c1924a022a390c08b124a234c3a5808b125e0ce439088c90c611c8693e83390e4223040628937018602140418975023e3b3c75d833706de3b62390c08b124a1c82430cdbf1eb610647ae4721842e0ce404588d310c2235c045892f018e03143528339126e234c46a8027044249f40618029010a1c2c209836f0e4223744cd88d90d063d4a46ececb1eda3da47b5868309f225da46cc083066e3d844bd8eb709f23bfa46bc92f0e961cb421f863090c3085c382808701020214339865305060a1432885b9056607fc34085f310c21efc11948d5925e2682469c08b125e249431748bf9ea23d7c31d8f649177214c43d48a3810e02143408683124219cc328408b811624da373c58b021e3bda045c6e7011626a2373c339018e02e43a588bb20521b9c93f88c9114612da459c2030bc11b9e3a586e7116622ec814873111f625c44b0834711aa234c2a288be91ab195c7ed890291a7160c37d8081010623fc47348bb8dce1d2c19c80c7018602e445d88d71192075c25e88cb8d9a0e5a45dc8bb125649f406280c30172075c1b7892c91670ce406380b9010e020c2cd857b1196164445948c98aba49fa373c6e71192166c465c0870106164c2bd48c9919224aa451c59911452326279833924fa031c06280c306de16ac04280831e163e8419b88c9023e3b4a45dc0c5004e0882373c4f3067240a448686e70e961cb445180c7017222ce45984b6914710fc06380b9010e0204014801711460fbc24186c30979228e06380b90c4a12f2373c3390e9613cc486872d0a5640a4495870705c21cc40408029002e02143a285810b2222cc1f588a3129223f446c896312ae0eec04686fb09861b9c728823d12fd22ce3a580c5018602e431581d705ae0e5a451c5910b0240a449587311176232c47c88f706921bec46e88a3105e484c08788b291770ce43a584f3121a1cb4295870705c2234c7e688ba91a7164448183470b021d148148731010e02144aa86fb0986228c7ec882f0b72484c32988d29177020c043857f0b36164448183470b020ce43a5872d20521cc404080851202235404688bb0df2353c4b2823d229e259a45dc52b11ce06fc45d490186721d2c396852b0df62402486c0c70186021c04186eb0b5615fa480c5810b22240c4518849010e020c17886f30afe237e2cd85b091a71cc41a385810df6164448188a31092234c4ad823d11be354a473d2310b65022e4959029121a0ce494c88e7011625bc11e865f05c20d1c04080850b16354c726816f1d45022e486808b06724a6448d88e7018e0314043808512fe24044ab86710ca2194c3a385c90e9a1aa2480c963010e02144bf914f12fa0204014801708ba0234480491b921a022c94c8591067223644ab808d12c6021c0408029002e0214726823d1b3a453c4be890187e20f0473046e7810e02148a7865312fa16e41e086e711df20bc26f48478cea1d1a045c90d011640a448086f7010e020c47388ef0b02160c45d871d251215ec2be888b12c2166c2608833108d23be1a38731123625642a188ee92b3021c042909f0cbe19a44b3914f12c923be0db88ef126721242db491b8102020c0c149038cd638da480c3470dee1cc494288cd1c82246c48b858311462124040808306b223fe0db818286b3160c2db408b91fe022c8148916811749f419c890d11fe161c04586f7121a0d1c39886691096223438e88c881171c0c2c383470dee1cc4043808100ee021404189011146212c424888d0e3a1c6429b808b1206453c814896481170b842c3823d24d63c147678e4d1ef20d641ab808b02da497424485b4920740a49414901810e020404286570cd6197c71b898d229e259c2ca83e1090523fe2c3890d068e1bdc398854311fe24043818719111a212c334898c92034a148e9810f116923fe2a185871256021c042914f068e1bdc3988fc7111a212c32b865f12061d346ce874691df0d1c37b8731112a228c7e3928491bf021c041816b05e216cc379859b0afd236e7488e7f02da37ea19cd27d066626a419c88ef11b6243246ec087010a199c32e88ff229e240246dc92b11ba))) (q (q (ReplayFast.packedGroup 6 0x173437a51c58dee47129aec3b709dd4d6e2749359876e49029abcfd10e314d563819284a6a71c3c37a534f8cb6197c5384ac5a69e16142c38ac4a6a34d4461e858d15514d462c2858715454d3e657858d15c54d369a68cb70b1a2bb29a6c5850b0e2b329a5cd1b0b0a33029a4c58f098e4d1e02584eea483196c9208902a68b19a44255343920623be4778856a68315041df84dea67f214c3fc533d80960fba99dc3c123e14ce61018fd2a63f4c7c42b53378b12221a99ac85b11154cce2dd86ff1fa54cc63ff90b0a4f31bec93c532f90621e5c0a9414d823e20c43cb814ca65b1bfc38d532b8a863402561c65b158532ee429923e95a32b44334866716a92b465bb866b19752b0e32f865d16a12b06561932b15821614568532b8b0e16346514ac38b12160c2c58ac2a653011c051532783864032992c2b305014c8e32e865b195d32fe32e865b197d4c8607580a2a63f20bc271531d8766174a98dc1c3217d47d6249845a9a3347d42714d0b9a3214b46855319875a126c22d531783e2176a509c53b14254c560e181bd14854c4e3878616a5c34b8455553118a9a1544509530f81a20db21f1c59507c613ba986c35325dd4c2e14f8250a6130aa40d6836aa60f198498151cb8a86472c38f44af895e035285fd0bf0e31472e2cc88951092472a982c0f509794c0e4259301911a1c7a97fc8790d5d4bf607b82da98fb14dc2a68c7ca5f7134437a51eb89a204b48f552f9a3e2223297bc2cd050d4bd63418cf4a5e7185c311840aa5e30f5c2f652efa1523f1a107c3e5041e17b2976c1a301a941960289064a5d710ac21f8526a5d3198439f52e7858247fa972c29f05b520264048286a5c7223438c52e1837e28028f0c6f923c14b7e0f982a704a14b7621586170c5d4b6e2a085430a5a322a96cc5371451076e0d181da95e3196432d8af0a3c31cbc32d91e0a5af0bec7b251e18b7a478296ac2ab0d4d24ae2a8892a8f8706643e1517781c645da84fc0db213d258603c8960a22f037c88b47b3833a1eca932c49724c946ce0cf91b286bf0a541af506d851641b291fc65b247d47f638091fca00302048004fc380a63f0a3a8c0530ea14b4e0cd815e921b196c48648fb8b2223ea92fc48f24bd492e07b924aa4a30a8c92844fd898613f2968c1a90b554b0e07b90d0a35f00ec8d751c18cc6470211fc295047d228624588a0913f121c44f489b8342226a448c2971121222602a888890ff051443f41f583ea4b0a882c03b2209431615290c49cef1d3473b52cf834a04c292bc0e124ad469608191a4a1df03ac877471d8dee1c728edc66f23b53f561538fd488eb190c23a8275259e029400d801d0496034c22d52cf817e0304125802f08b54b3625282ab01a9108e250850508454b2e0f58220a593156427452c7840619a490a52c58542089a3dcc8510f714b0e1858224a58307ac11252bf8dca137a91bc6b3246e1c7a95ec387214d4aee07580a6a573127c15586490d49255e0f38956a47f0f0491f51fd8a62130c27f4ef3936e26cc2a389c29c7f47f471f8ef2a48b1c4c388840e9987198492285db0b7a330a95bcc970d06326a95ac0ef05b54ace64b83bd19894ac633085e111761ac2800c05701ca4002957c4410d1d46b607291aca55b07b410952ab898e15e2954c5cd00614a9e1d2913ca54b17fc4b342738bd6012c109863704e61c943a392a388ee12d2950c0ed233d4a7e33885cf08a6193294ec2d30cf20b6a351c1b106d91a8635080d30d454a6e1508222a53314cc29c853f19c54a5e077919ea52b199c2ec528f8dfe16ec48b871aa50b199c7e95195817600548ca80a0a50716640c5517782e245da93fc2e305e549d62ca84eea4d705f4051411582461e348298114a13f00ec84f475d8eba1c7a918d2310b6d49760c880e320c1484e1be836ca3fb05c40b58e28a3ef19ec7ed51d3833e13ec09151cf88d60fae8f983ea9e1711dc785517784ba023a8b0c2bf06960dea8a6c415128d444e23e9138a20b05c4882475180fa079c3a8510581b60242867c7890f39427e0b891549d4700ec06d8ea2a05f1bbc2774ffd896e1cac2b585691fb3165426284ee9f8701e414680dd0f053eae449871e9f4f08f47de4f918ec21c7a7bcc6f30dda14a27b6c7010e313da60e185b69ea71b1c25e4f4f8cf21d1a7a1c80f101a403c838800702453cf62de865b0bb53cde31b86350b8217b2453c07b114d3c2e89c84bc9e0720643d84eff8b76176277dc59523bd3bde06480bb03b93bc623b91389d4705c47514e3b9dee3bc40b78e3a9def05c40b58e249deb13142ca91ce9dd311543264ed389e616aa767c4e50ac13b2e2cb84ee9d770e7c2254eb78b1e1d1a6b8cd611ae635740b68d709ac335846b1816f1b3535860b8816b1ac13a8e048914d02253a4608f8e7f842e3b22459c669116539de16783969c17016402b8e0a8237047408d87529cd319f43a34e618986137a4bec70d065e25f2728c2c106f538f61cd8f909c6f08ac1168dce9c6725cc10b89189c43375c0a08d8c9c1736ec7058d7900b2015c706c1391b19382e02c8dbb00ae369a6ddcdbb027e05147384dbb9d2204ec7604d9d84321e440944947819a02ec25e84b70b2244e249ccfa70be23eaa45cc9471172072449c4d538b261d1a6a7c22f045a3d024cdc67d041a25fe8fb82ee92fb) (ReplayFast.packedGroup 6 0x95c79f5487a50e50c42bd548582c606229c2c1632709520e14f824c9223133448842d381a60b4aa40c29f054a193aa3fc29f049151f60228070a76f02f49db547b835604c2a3cc2b904711ed606787b4a8ef0d1459342d381820b4aa3ac1ed049d51ce0338de4a2e302fc8b846758cea170c35d864ea8e31d3433a8d52a8df0e9c0184e759d8a3a6c6c0813f1ce951b607d812298930b3c14342cb98921d34165867523310b2e624874d0cea51b4a0c820d008e1d3433a82cb0e8d46564f591338a8627a2165c74d010216648ca80a5017e02f406080e9059644cc1ca546d989219d4a31818105e61bc417285ed23f241d4a33946b8d72476a762d4691b2a05147625469827204ec6d74f939ede37941178f92a8cf1d341678281072a51961548250a8c719d48ea54618c760902a2fd3b328a151761a5825ea76751049d9537d86964df2a2dcdd71f0e08bc7b052dba5b615f2a2cc4a10819312662494578b3244e2a21cc2906a62f7a624d443008e31248fd54438cea510ca2ac9930bd94c0e37b9302a8a7164c89c545185c62442624cc490de247b2a27c593289d312633a94431891513e26a8163289e4e3c2be544f8b2650342bc845b02c6401aa26c1610af13b867708eaea8970d1c1a58bf2a89350fc17854478e2250e437a42698cd609a2a0ec0fb032241824b7c3a512dd4dc60e490b09a9f50746db8d4f1e714dbe9b8936e84bf0ae412f5445820e1bd2a21d43520e9510638992faa87f0b941738030a87b0f4ca13543985d250e283ac04920e90c3618686f4a87703442065423899a5032a0ed423283950e61758030a86f125c25b5435841a3182a19c2af044550c624b85aa85770a6c15d542f8db2137aa16c1c9285716142db50ffa1fe1dfaa14c1630af9509e46e82f305ca00c2a12c5830b0a32a2a11c231045636faa10c353068a4bbaa0fc71309a20bac37a537b9912507a630c2f505e60b8c19a4c53841a0a1a61bd37b186e314c2a08c60a6f74dec2a385431861507e64f8cff0a8234aa770cee10276377aa0ecf551a9e372aa0dc7150de950660c08746a82f2eec6078fbd18a950562c981610af9504e1a28340a8230bac191540f8b3246a2a06c5930aed502e0ee8182a8132f741a98c26a80f041429247c383ce1f0a9c2c4d50af14e0e15282da99ab198c8504c49841a17b2617c7c10f5114be6248c2f0a9214bc4fe4c49989230b429e89fa985f27dc2998c2e99134e149c14c818aa628da514c54b14b5283e6408a0f0a8e154c5144a0f990232142a58a0e990314c429d8c84946328c452d85490a663222518ccd5146214f46404cd999b2501c50c852f1481501e2a48533191933666428cd90a7a28daa02c52522fa147a478d14d11e1500e11d84470c7d500605f80bd06d94ffe1d2840ea7fb4de438c53fb823e3b72983c6f9260d4fe623f9282a7ef080c91f53bfa77e09a29fac33505dd4fce19983929f7f214443c8fbe9a03290c29f8d00a7e314dc2a88a3a85971d341658396a5531c3c37a85cb8b964aa29f7d35f00614fb629f8a4ca7d7152c52653e38e064f8a9f4c3cf09dd477e26291df09de15649f3c04b07da4f960178212a7c716f432d93389f573eac2ed53d78cb64f5a9f0c55923bd4f7e025912ea7bb1f343fb53db87824c7c91f53d990021dc27d5c8551f554a36101928d0e3d2b4637c872f15a14f5e38c928d9fa24a3251cc54b0a6228e29eac851214a4a329e9c33505e14f461e083bf18ed3ede42c87bf1f6d4f3e05b883f0b414f3604d9282a7274e4c69453cb8b324f129e4c3bf19514f1e16086b096ef2ddc32c865f0cb62de29e2c67707e54f0e39781f112054f0613393bf8fa621629dcd3b90d65220644086b282a3047c03381510b6e21363cb884ca77b4ee41ba48bb91761aca97fc0ed031523f647e92fe997716fc3828683095f085c2f944a7894e12ba568ccbb11052b0e5618ad0a777464c209534387824d0a9dcc75f0ff54ede06884b6a76b0ae47db53b3899e3f729d8c2c1246d4ebe0838132a75b03d40ee93ab81a212ea9d4c2c116514e9e43d86aea74b111c267840307694cc61a581c926621cfa9d1c2bd0d614e8626786f4a73f0af491b539da0a6202a9cdc32f20794e6661c834b16954e5e10882f2a72b0afc358487790b621da9c9c6831a414e463978d42a71f127422d538d83920dea9c5c1850312039c05253898db249e29c3d3870cba197c5a75387996619ac5b753858a86151c2a58a10a70733942a68c84a70333942a88a36a6ff0af4130537ba6f6312a9bec2b906e94dee2a68c2ca5b712742d54c878172031c25e4c7d990e4b6c63e937a990f4dfc643937ca6ff3344671853b18fd321e2988547190d4df6647852f1a0d4dee66b853519054de638186ff17b14dde2df86830c794dd62b484e8a6e70a7c07482d6a6e3154429b854d141d4dbe9b7853f0aa6321a9b7ca110a7628e29b6c1dd030d1dfe0c2877f0311092e14f824aa6d71c043818bbca6d30e9c22d5367a6ce197432f8b58a6cf2e143358cca97072e0c32f865917112d565aa865d0cbe19645ab53658cea0fca697c4c50ab613a2663c84b0fee0dea5c1cd410cca2e125aacb55198e19ac5c14ac98b0e16145644b558cc619945aa4b779a5e19943308b769a5f34bc3348b82a6c704bc294536195de19a453a535f8e22)) (q (ReplayFast.packedGroup 6 0x250c48748a38ce6228a4cac67f1fb5195604380850ca9261e3308659130e55644ca4db3811a11a2663c13b1d550dfe1bf8e788ea738bc772816f1d110dae06280c306d505662c383490e62070c663415782ae05643a94d698cf6321c1eb94929acf05bc7184d659c763a1212ccd6704b2359412a8d6884b3095c12c8db49acf359c6d9825d1b89558e266857ea3bb19e41f9502f8b2a0f8481791dcaac31cbc32e858d1095557e01684d323725576a7c8576a6af4d5c481555b95b2160c57551a9879e11448d45559810a021c8a740e9850a03a405155578e5e19648e25555869e161c42555538782240aaa8c6610d6141ce13690729fa33f442ee554f81f6067c091412581f60492921c661248555363ac8834aa971b3431b50f7a1ee5312aa4c46f01d6124c25c55478b0a286aaa2c7732209550e075847b236d55063b98090aa7f0674a36553d81e60a1a9e1c65b278554ee38190a8aa7333742a88a2eaa6f150c2a58a44aa6b150c2a58a48a97b00fca5e55338e220caaa98c23d06814c4e98984050c6d54be33985c90c9d12be38284aeaa5b1a0c3575325868a0d4c7de837504764c92a95c2c12a530d4ca93c731068a3f7aa03d407280954961018f3caa4714148014959855a2562130c34704c147c68f892e2aa431a043575131803644c2a8fc2ad061e2562a8ed0a3213a546e17282ee89d316541f084e8a883510401848bb91761782a58c2172961545e0cb818f1b0d029602080a4a6db1c0c38d4eeb8b924db271ad5171dd638d2964c4c52591546634b8f94a93f0214155949eaa2f05c471a551582e205ac70c551389f25212a88c2ab04a152a638282172951543e24a84109ddf3ef41a987649d3716542784e398df6162c4254e239c4605bc0b58e389c47388c0b88eee9d0b3a147004e7b9cf637d274bd13d1d2b00740374e879c0a3a1c0b68e9a9d073a0c0b68e949d0b3a5c0b68e849cf739ec0b68e8a9c6b38d40b58e1e9dd705bc7754037806e01a2a86c2b10d4d3886710814b027e3b72a85c22704460c5c820550980520fb2a83c033011d54160808122aa0707e412441178f12045a1d5c3ab07d9540638b8636a9ff17ec37a52a788424a9aa7ec39f090e0ff2a7dc03300d14da62499368a9eb0064a7a433d85c20cf2a7cc1af02cd39be0d981349b1739bc6c58d76a9ef01f403d8e1aa9eb00b41f654f3827237ea8cfc0f1233d2b9657289bf03922ab2864c0ed219107ce0f982a7044153c6a668227020e033c09754ef85420b6a3bfc77f29db06940c2547b820651eaa75c49b075a104aa74d4e918c628240df8ab0a9d353a457681bd149953a60e481c31389437e15290df1fd90ca621c8328a9cf12442d854bb8cde52eaa72c4910d29538e33c8280a9c311548dc54df855e089aa6ec1b102691d863b08f6ca4ef198437c92770dae1b5498b54dba34a14a21d9c6ef0af215f41d9938ea9b30c04182819d02454cbe2c983f296e74cbc2714b638de61bb429149d1a9b227542a189d093bb2d8c5b9854513b953662a8854b16b5535e33892108d33124c34c864ca9ab0d8c1c754d388b215daa68c32d2079533e1a4884aa40f0cb48c447a3859e1d341ca417985c2161c1a4817906a61e8c83e833c9a6311bc9034cc99a62199c66450678346020c07a9066a99b410411253bb83ea104c9dd802f062e0892a65c19f09ee51b2a64c48d12e1531e0788057036a1e3aa62c487073e0feaa61c4212291530607e818f02b9445e2d78195222d1e1e01a8786a97f0e143a3512b833e44aaa5ec39b082e13741e352d58c924b52737c145027e39baa5dc5c30c9d4aae2c792aa91fb198447e48d98cc62362a5cc585109552de7d185f11f3552d6223864ca96716142d854b185c20c020f8c1f1252952be7ae84fb1ec552b66df85f11ba952ae16f8756a5034a0438c54a985c20d4c18054a7911a20ac730411b82360c1235fc6790d7e0a1a309c613286545de01d917686bf06641af54858272529aa07c59329094db6336936ca70b027ca07420f8cfe083a481c65b1205477633d91dca00306d480048fb8ce223ea925c42b249546be06d91aea38316148e0520b8b264e128c7c58f241509ce21a82728237014408d505d827a41723ebc0510fad0d6e0c9835aa2d303ac8c7426b84d645a27a1c0511e85529e0c8946ca073010c81c53458df24d12740c6f91d01529616682c901a9528e1608fdea9430b9c178549f81ea4242a4ec1ff0bc142a6854871a8b67070c2c385b2a9373ab46eb813b1db9526614382850592094297bc09325ed525e06780d10d4d52563278fd50c2d3cfe04180811e7d524e040808709055246096852528b2148aa47c12d064d5106a1c944086270c4c37a540b8106020405c80c32815039637586ed0219029607280a48b4f164c2d34d8b828a04e46c554898b265222308c6110de9169ea06857d0b4e06bc06a548d892612daa1ec3e72879522e05f919aa9134a24a278030a887510c63954719eb208b46e853a18e264e82a24c21128913836171922284c308f41304dbb9b76369c7068d78a8df1cc43978c24859751c42c982cb031248040c5542587a61324277536d8d2e193a97dc70f25f53dde0db818a9e7f02e4061936c9cbf50946728589196d395e043946e9c87390c7bb8e5f04b23d12721ce4304aa097472b4e439c86) (q (ReplayFast.packedGroup 6 0x20443b7880d00aa14ac8328df901c208c40348df3246a417c18a8dfd03e6412c1498df6a0cb105c01c8fb91be200dc95e4fb981be052c034489981ee00dc8618dfa8fdf0a5ca30431b81e201ca0e7c7b712ad049e22180d1017a1fb201bc0370636357201bc0371bea049c6fe8dfb221a4102093c0371bea063406880bd019e0a640938ded035606cc0d28def1c0e37c403d80df0fde3ee46fc86cd20ca42ec3d48899039d42ee01b8df500a6063492c87791c0612442468e091c0210ac1d692a4a0cb0dc48554fb9806e0c1a44cc5af097a10fc70247ef8fde22647dc8e08a08308bc6fc4fb98d7210fc7a1c0d1017a12f2093c0d1017a049c3f788991c1210fc8884127806e37d417d818d01a202f47a190bb024e37bc0d7822f1c0e37e427b84fb0d9a3814700842909793d0e01b8df505f60a640c680cf0f261fc41178df921ca42aa777c6c1097925ee1a28eee915707e4128461381c603846f895991ab90ffe1878dfc806f02f40678613006e25ec1ff959e8c270ffc6f680bd019e184c6ae8ffb0036564c110461387fe37b406787ef1c1237ec455831525950ffe0678f4305ee0c6c6ae80370fde04fc0338e091be222ac0d181a903d6499c9138e070c2617bc700912b09f612343ca881107fd3d0e05e80cf0442006c0f58f431ff635743f788ab1c113d0e0678221003602f47fd8036863702f48c2412b891e382201bc0cf1aba00dc93382271be608c4ad08df91bda3ee485540379aba013c0c680bd019e17bc30086070c0a3824700848f006e37b40d881ab034a37f46f78df1053a01ec06f8e3d0ef61e046ff907710821a4c356812b044207cc0f08df7047e094c15e82d71bf104ae06480c3043a568418d812b244a37ca01bc6011c12181c700848f1aba41047a18e07036a06a401b50419aba02f4067822103e607ac6f982311bf245ac7dccd5d1bf608c46fc838706fa00de01b8df09e87380427d8e090bde063417b81270f2a2044832840100ca002c00787d7053a0a5cac88dfc915737cc11891591bf11fbe3f788999c0a48d40a581a51be11fbe44c87ef1be12266067813f1bda37ec44c8df5062a089cac682210c0a140c820489981a243b409f8ded1bf61cac4558e0101be063402781b11bfa0a740d58def00f641c440688991e8613cc2b48415087256541fe4f4380ce497a455c42f0a1a15a244cc5ef0be23ee470047efa1da013c06781a5034606a40d38ded1bde381c6fe87ef1bf637d47a1889901c2431c6fc4899853a01ec0c680d10f0622643f984f309f61a4c70085ef115543b624890ed1c0e06cc91a50ed891e12442458e011c0e380c21495228fdf04fc6f88119246a014403187eea0cb13ec1ff47ef834e37f414e81a91c0e12440d18def00f6063406780b70f061fbc3f98f430d2617bc113927305ee0d7e1af8df69e87034405e86ad020310fc25e40379aba037c6fe818d01a202f4067804f02020bdc96581f3044e37cc6fb86070c0208c47008e091bf2123c149876b21da00da080cd5d01be37f406880cf020237cc1188df91bf64564704829d1e863804303822324e64eec6fb84f32aee01f4703849120c9456606880bd019e1aec30091730d4a49cc8ac4f43831a0a742478f4309f6381c0d78def244e01ec3eb4f439e86419403e95af801637dc20085ef24e504066ae80df1bfa033c0f5896524ce38043008e09053a123c0808def035e381c27d88c720c90406080807b031a033c3be55ad85ee0882ad5cffb1ab9568e0da95a2ab53128c20955a781ee37e2ac8d5911bed5636110802b026549a62f782a71bee0a846fc82af1c12014414480d3017e49a41498841101a1a4c34a86ad0c76380c3038e0107fe100420a839b2b1a12e2845c33702bd36760ce805105f60024838907f2116003410c4009800e00246ce42bb89160aeaad2c16902cd43a60c9828f0ef10a4e03e829520e10a3614682931bf243a46fb55a3893216aa7f1c3ad1fc556861168dfb062a37d2912d00b2449567e6fd83151bd91a9e25286a6ab3b02fc06086a8a98f1234a638e06ab373fbc6fd559981da4612acbc3871bf556561cd8dfeab270c546fd559183e60c3e1878dfaab1f08ac1178df3212635729b4c46b26d1531e2438e03010e531aac6c46b1bfd562e1188df2a097562c6f88e99020637bc0cc904b1bf9562e0c791a51bdd56262f8839b091e10022fbc5fd0bed109621292a4ab0f024c0c5558593ae560e3358a20ab0319a43338b589c6b199c4e74cdb8a96154466d48db9c6a236aabfcc6b18460d4c5ec557d97ae319c1a98c20aaf7142c28086f4aaf32cf458a8353164d55de28885172081434e4f290d314113b067968da702863b02abacfc717ad55ce2dd85f49cd7050c0a4814b1cd5420606f908093bb27444ee55718a3a1bd2ab7c7130a4551362c9944caadb390c6e28a74aad7185c319556989221de21f8c04b07e1559e8308f432acb003c1fd55479cfa0352887c5832a8d2b3e111832a956f443c5678549156d443e29e85331569409e26e841714193b965dd8c0f06a63152744cc13178a0d4c62c4e878cd6099a546cc39069a0d145464e858e622fda0bac17511a539e607780749c7f03bc039494b91e6197c4a54e3b898a4d4a718c087010a452a717cfc7204e3ef26e2ce3f1d0d36d61ed92c892870204042910e921f) (ReplayFast.packedGroup 6 0x184c1af8df905f637f40f1d2131bf500460728df520ca07046f680e51bea00446fd82fb1bfa0e8486140118f42380424781c11bda065c1ff807b00a21e0c40887810f6e03946fa85f101f21f5c10c958f0022078c6fc83fd1be610540338ff11ab90e863d08e01091e03946fa85f1038237b40cb807b07fe03e400f8025006e0bdc1af907f09f6563c1d08e0686bf1e8470081c11bda03e400f8025006e035c06a84970926381c8d98e0281cb00ac072835f0c264a6c6fc435f82aa03941af802b0fe20a9c15682a11bee37f46fc861102b51fc6072915886bf1e8470081c10056123c70482af04520bac1adc4d50219039601580e5055a0c3c11040e583820554072802b06b6184c6fc90a30542461c85582eb064a35741c380df1be10d6e6fe8601103a1e847008e09091e07046f6819700f601441ff80f9003e009401b878120fe1fc427d8e0706be0d6c1d0d0d91bf10d6e0e08ded0bde37f43008e09103a01443d08e01091e065c1ff807b0f0221040ad8df707424b7a0adc1c11bda01ec0cb80f907fe01443c087f10ef61e6c0ad8337223e05a41ad837103b237c21afc2a706bd20763d08e011c12123c0e08ded032e01ec02883ff01f20bdc3558df90c2607cc3bd8df70f36422a3d0c1c11bda1e8440e8df51bf60bec6fe886f1aba0bdc01b88991136247e9098df8913721bc2d148998546410240ec607103921be216801900e11f0e0e08ded003e009401b87c2903b00b4322c4950c891f0e8b380f71bfa439c17d8df48f43125400c842b0f4201c46ae47a18f4237e4016842b081a08bc3038df48f4307046f680f9005a1e8415082a3053e37d46fe8df70856102c20684f30bde25543c8c79112ad1e86012803710e51aae150802b2b59184617b82248a3b1e843f887c903ce0bec11f82b9223d07060e0851d1c120abc6fa8019017e0a946fc85f7845e56aa28ec51d0382040c6f7807b020e04141ff85f71bf20a8430886ab230e35743e190091c011f0e6fa8053091e1dec06f88991be11aae30881c10bee37e41508df500a6040c6f782a31bfa0a7c6fb83370a3a01ec1ff901b0ef61aac70085f1230e357403189ee8d570704069802d0c8b10ac2064611820637bc0e085f71bf20a8c6fe829f1bee0cdc28e80f90c131e6c0af45f7ab1e37d40158105020e37ec18a82250c0a53fa28ec1c101a6040c6f7801f004a063c0cc8df11bfa566492882ad1aba0c1c6fc43a18c721a520e0c1c11bfa18446fa958f1bf20bf68868dfa838318446fa8053020637bc03d83ff01f200ac0cc81c105f20e843cf851d090a128c252849f0f0638047038e03103e4b4c1cf833705fa113a28ec1c1020e04142fb8025003e00dc06a83a10f3e070417c81031bde06643088df5020e041407c802d0056191428e8e030f8609448458df68a3b00b40e0851d0c12380417c81031bde01ec1ff81990c2237d40298105020e009400f803701aa19143c1881f073e1aac31c844e8a3b070417c81031bde01ec1ff81990c2237d4029802d020a041c012801f006e03543228783103e0e843cf80f90056381c40e8e0325a60cdc6fb82510c8e18e437a844f073e380428e95a8903b37bc3e187c788b616442bc47c380a618e432487c31bed19163e38e07091a12247008e032b521914ab847c7806e182470087c7090e380a3e3c6a90962247c37a851b0b55182628c95a8874300b408281070382040c6f7819900f60ffc3088df500a60be405b8025003e00dc24280d50742381c86c80f11bf2168e1178d5c8743123470086090856259a17cc01f004a00dc06b90908383040c6f781990c2237d41ff80f9003e009401580371c120be406b80d5092a125c2498e011c0e380c2f881c110de2074a72889f05fb18e41288df68383125c70380b10f3e20fc0ae85a302d2070480a8df085f338240818def033218446fa805300f60ffc6a48d4b0f8e406c3c080b720e21edc41f880d22d613cc44d8e010be2562492f84011bfe105400883a30742086417e82f928fa37ec3ab8d5d1116106c03387191c0a1cac52a489b89e6146444d8e06a2d7040c6f7807b07fe06643088df500a6406c3c088410f6e00b48b58e07230617c48768e00a30718446fa83ff005600dca72863904a237dc4ab82f7026945ae80d802d2306380473786111bea17c402981031bde01ec1ff81990f021edc17b8957043237dc0f1958f1be649246fc501b820a040c248848f0916381c7008e03203653aa3e3c0370f8e1c3c38881348f8f040c6f781990c2237d40838105003200ac37a85c90b8209446fb81e7066e1f1c11f8253042637cc1018c208f8f03e43e3879f02bd1846ac986108c2b183430a86f4a2b300ac1114611805608821ffd159051200ac11091590c22382414e83fe8c234564144802b0c02088a305c60b0c21456600f8df5051b0a6c704803709320a32322c49f0c8a496a888c1311bd943b6215913c8ea31d9c3ac8769082a10ac21a843f1c0237fc702839b249237dc0f3875101f243b41528e09091e17c41fe50eda49237dc8868dfd0d9a1db43d787670f8200dc85592c31fde0dc41298df1047e052c0c98def2b4a072a872d59b1be1431e15890c3806e484a85dc2a52121412e1cd848f082e17bc1fe88110ede00e47dc8df1209637d444c9065ab1e37e2825c0390736123c20b85ef07fa))))) (q (q (q (ReplayFast.packedGroup 6 0x37e436690f3061a3804114815b0d9a38240e784bd086a37fc1cd908f1aba10d46ff8039087e381420a848f07fa20443b780e4839f1b340e794ef1be9073e36682291c02423c6ae81e71c0609bc6ff84191c0208a436681e71c0609bc6ff839b02b63824247830d211e357402783fd101a0bf411f82db1bfa37c414f80df039d09be21a846b097108fe01b81dc83cf38040ad8e09091e1b34114830d073e08fc1fe880b20ee0b6c16a829f04a637dc0f387ee847f105425e42299c02034c11f90ab061a08a46fa908f1aba565c6f880df090a034c06680c7009e002401b815b21b2124c1468e091c0e380c0ca807f20e22034930888909e64442114c26f059e1d14186848501a609e411490e484f307cc84e82848453423c6ae80df045238f46ff8435254509be06990d0847f034c11f82d705a61b1418e423f890a034c8478d5d009e002401b8253066e1b1494e826f04f237dc6f9807d03ca37ec7f7837d1be2062c6fe80df03260a543c087c9047e0be219bc0d30e8e1b2c16d831da31637ea186c30d1bea0c7419b8e090be2380421586cd092a12f219bc6bb27050c76366830d1bea0c748b982d71c12034c2f890f11c0103967dc80e4863b0c346fa82c90bde00dc0ad8e090be2380424a8873085600a4206430d8bde0a849389273258a1b3485582d7050a19f4318862f087e0cc2183c8170fa90be60b38dee85274204ad28dee845304fcacf4219891e0a4430982191bee01f40948e050836417c9608dfd062a37b491a84f9033a559a10cd2730251078e2e185ec839f37dc0c98292838304c409785030a1e0c320adc1c101e235740ad8df909321ae418380bf0c021aa20e0c15b1bf2126401b8129055e180448d410181ea1ae424c810082bf0e94212415b8d72126407b815b097a18046fa91871aba105421f84351c0a37fc01c8dfb218a37c406f8fb90ea208b46f9415b8d72042e24c8fec81cb565c6f8401f8ce60a1a008c19524b1002e07b90ba80131e8470080111bde0024246848701ca381a004c0091c0e002c0088def003e078c0858129ab1e37d2005c00b021637d43d08e01038237b41ff812902b638242f88d9d045237f2094c0d30016042c6fa80091c0e1e8470081c11bda03e405686131bf21f0c152829f025238246fb87930be2073a0adc00b021637d40e08ded07fe03e415882ab1bfa37dc0ce82fb21f1002e0858df50012381c3d08e0102be184c0058df901a61f0c152829f1c1237dc2f889571e06056a0afc1c11bda13cc0048e07003e00940af81911be246d406992d082bf042c6fa82191bfa057c114c2a320c9057e0e08ded021637d40af8dfb05ee08646fe87a11c0213e47028037123e08ac11783371be508660e08ded021637d417d815f82be042c6fa80091c0e00446f7801f2b1e078e8858df882bf057c6fc80bf021637d400c85f682bf042c6fa87a11c0207046f6805107fe0a9414f8e091bee17c403e904f12ad042e0048e0702160a9c6fb82af1c1201f41ff82a11bf2184c0e08ded00a20ab46fe819d0f06207c0adc0111bde1e847008573113e380a085c0091c0e002c0088def038237b41ff80f9003e00940158037236a125c6f880d5032203c46ae813f0ae6380c03f877c81cb15cc701400b803e009401b80d70f1d002601580091bea039415695ad001237d407282ad038237b40cf87a11c0213ec0088def021604241ff80f9005644ac3ca881102b641fc03e807f001637dc70184010bde4b7c114864b063a1bd20adc02b02bd03960048df5005637f4072815b0c2637e4150815f86be17bc111415b9bfa056c3d08e0101f207046f680e522561e544089063001237d40cf84fb002237bc084805107fe00ac83f8293001637dc20082a70bde08a48f4897882b71e8470080f9038237b4072912b0f2a204483180091bea067c27d805107fe056c83f82932b5d056e0088def0216184c6fc82a12a1617bc1af40e5801237d43558df90c260bdc0e08ded033e1e8470084fb005608949348220801307046f6800905f6057c6fe4009ab1e37e43d08e0101ca38242f8815b038237b40cf84fb07fe03e41af800920fd057eac78df90f4238040728e090be2056c01b82f703c5056e3d08e01038237b407c829f054637dc6fe82fb0f2244aa072d58f1bf207046f6819f0f42380427d83ff01f200dc15282f901ca41fc0ad82f705f637c46fe838306c90396015807d00fe37dc0728e0282b7563c6fc82a505f207046f6819f0f42380427d83ff01f2418483f94f305ee0bec8638dfc81cb1924128401182b637f40088df902be03946fa87a11c0208640ad8dfd002237e40af803707420bdc1b743a180f603946fa81c11bda065c0088df90c2608ac6f987a11c020ffc07c907f09f208bc7028337a03235720adc0111bf203946fa81c11bda0bec0ad40118022382400f8025006e0a9487180110932382210cd4c70b45056e0af8613002238240728df5038237b40cb807b0f42380402883ff005608643bd815b103237dc12886390c92380c1cf844e8433007c0128037090a035407885a282bf004470480e51bea07046f6819701f20ac41558dfd1bee0cdc28e815e802303946fa906500221e8470080e51bea07046f6819701f20a7c1518df71bfa0cdc17d88910c121ec2008c7a11c0203946fa85f1038237b401b83a10022) (ReplayFast.packedGroup 6 0x69483d516b8b2a4fa28adc0d929f5456616794e29a63124c698449f893e4b52897c13d299544ae27a94c8a23f05aca6051118ab2479a624c679189144362c791c8a1f319b4a8c50f380f253da878c2e32765439e96e863684e707b4139503980ae40e2872c67928cd417607d905ca1c7196c9a14ad18cce2b4286ec66b273d436638492f2a1a30064a2750c78b124f6a15dc665273d014e02982baa18b04f4a3450c38b0a4742174c2e926bd42ee1d283af09dd42be24a8fc481cf039c8db509d884244ea848c0e724d5422e0cb9504a113095ca83435d853a0d72840c429227537ee3a58dfa855b0ab4113507f8b0a0f042a191f0a0cb1bdc44191c510a61b5c480504fa5f21c7a825c6792331410638294b0a04710bc952501b83da54427fec597259108de10b8236922f471438c86dd122d3fd624b80bd0b553fc6963933f21613fbe33186ae9fdb0b84811482d8df620b27f3d2390e353db62c4933a8c131bec3044f15877e51ca788c10f25013c3e2dd84ae9e0714fc9fd4eef869a528a774c34d11053b3e2639349225d0eae3a683aa9d8319949bf4eb79a7e35143418d429ce3126477745a78b4e115c06a85a98b525132710c4cd0de938362e485cd04a1382633595549c0f189c1654e058ca6193415586a89c0717049a94e0185460b5c05e92169bff3c5c764813f1b7d37f619791889bf70ccc17786ed0e5937e637984c909963f741794df78b761aaa6fac2e328bd22060e1888083c719bc0f148858e620b844424df3899a47626f8c87b10ba12ba6f7c74b066623226f6c2290dde53826d0c5371ed90a36296828c9b3b327c6488537191935762cb818a9a971424a3d4d4985c61bd268cc43f09692a2e0a3912894ab1d2c9f94a398c02537a4f7c9ef14ca0d1453149ef86960d1c5454965869e0d345984957869e0d2459249558df63462095c48b025524ce8c9840a924302fc7fa48378e62533a058c555106a20dc3ac87ad07f602d405881cc923f12342d784f507f655342aa491b90161da41fd80b100d122a61a98c38913f10ac89d45a1891216bc2d0489b883a445c8448fb88f0f03f43c34899808e0622187c23d061d18f644186dd0bb10cee31e9293067522461718e0d27dd222633c8eb690df4734106830c903b0b9c0994817a02a3f123f8c93311291f5e1a48c008fab534462347c98e8a50f4a2a47c38ce23ba23dfc02f0492093c155929e8f6f150c8e247b18f621edc6d2822d1e291ede118822b1b451ec67888da1045e3c3a3d0c02b0032084a3c8c04300e11e3e9df85da8efb1cc41a491c48ea316549e246cb86a606f4a9d469b8d36456a355c3c12529191636e8fd28c5b06f44904613840619a415c85db1f5621643ff87bf2162052c11c4611a77a1ac2304c58b021e20b228ed2990a3a152c2a88cd08c0b54dca9c45f7810e127492745a38e820e4228ed2991a0e140e94c854519ad13a668d86611a510ffe1ff8a4b146a14b451f4425a936109473881491b1910960a1813d1af10ffe1ff8a3914550ffe2a192d887fb286c50f854314490eae1678390874317242e1862c870719e433f84b886fb19b48ed83ab0c9907d602d81f486bf38847604337898a13a218ec2e723d90c3e32c9376861b19f42f6430b8d0252ea17ec6ed0dd63b2c17982f9876e5272169c59726e90a9e2b484ea8527165c27584331d950a3626183c10b12137a13cc3d50ad109be1a59344847f00649c5422988aa45ea10dc20b05e50866aad858b0b0e338a050c7430e82120c07580a083cf1d0c0c5415b88de47ec00e91f482570e7491941298d421aa424f865281cb19c47ca403788e649ba004c009025237e4148815b1c1100260948df9211e35741178df5025237e4004908f1aba562c0f580e5017e088c4b2860102563802004c009006e37d418780e5211e35747f38df30462569a0cec01f25bd04a607b80e4806f039484781e71ab9002607295a70012423c6ae8231045e00dc6f981eb1be900de07280bf211e357411782211be900266fe80e52b4e067403d8def000e0bdc0948ded01ca423c6ae8009006e03d46f883732b4a42ba0cec2f7025237b40ce80e501ae423c6ae804f0ef241c43d49063025237b40ce80e5211e3574004803701ea03dc6f88df911520dcc14941f583d648920f3c22f2b4d04a607280f71bf204a400480372b2604ba0e7c3a50815070624b92d081cb039409481cf055e3824072908f1aba07041188df31bf610ac21f84351c0238146ff904b0431070607281c11c02181c86e918d0762079c96093a103ea37ea0f3d08f2b1635720e0c1cf0436070406280e500b6423c6ae8009046237cc6fd81eb25820c5c0f3421ba11e35740e081cf055e382406980e5046237cc6fd8ffd043107060e782af1c120a9c6fb807d055a37f414480d3018a016c07286050bf6086c1148e03047e37fc1cd81c0847f09bc7759368845338246fb807d073e07062f7848f0c26423c6ae804f001200dc1188df31bf6079c6ff841920960ff4702880d038241c40ce8dec83cf0bb491241cf80b60394309908f1aba013c01b90691c0601fc0e78e01090e0e7c118815b1be637ec704926720be4b2c18a830b062e0a442f785fb1bfa37b437a819d20e220341fe8401082a106c20c84f31c0a37fc3958ece839f016c01b849501aa00a4303864481cb)) (q (ReplayFast.packedGroup 6 0x549285163802a458a8b3c01522cd442e00a910a9fbb00547ee4fe1802a3f8206ac01501a900c600a80309f8300547e05277869a06f41bd51a1a006185a8b0c1ff1e7945362c58583157142fe18894dca0ff46842bd4fa98cfe48427d2c589078241fc36b86d911de4a52776cf6d25c5265e2a589969cff111c87c4e338cd2196c5a34e0b8b925252304c54b0c1126962cc94d684c3098479e499d8cfe027c14248598e064282130c26110b1265e7b69300931f0d1c44149818152230402381e292fb32444b9c5511431253e00a939529a600c24a3c3a707d9246637a860f802a183a308c2c10c2122f67b688788fe30f04616430b84760c2a066c6712055016e29b84be80b303cc972405786660bd200ac015019a0ccc8a6894f019a25f43f88015019a1d2c46489190c4625cc45e805b00ae38cc02c8dbf118b04ec74e47f1928e1fc4462811f019a188c4c7805980b6016473f496b8e9625a639686ed05e1249e2c3927691c71b5436f928086f33e947b085f11f5103364a389a5019a0de42c08981118a249c2a8871d112a21242c988e3037e16da4a6c663246d24fe1ed843f231d2426a5182f2920b0bcc3798eca91e30bcc37984ea86f30de48f78379087247ca1bcc8c512d60de43f8c01529a2249a1bcc9810b0626942a88379036e1fc47e3411d823a06847764379887e0de245cc6730c9d1fe61c0874686af19dc8ea421585c208541ab830086f323144c094c10aa215144b440cda9a20052064c54b021e1aaa05dc10f1cd900862998e60802b382c064872b134a382c064872b0176502c1a8852b229a24fc38f88970ffe00541bc894f127e0b0405d86211339005649f8e0b01921cac05d940b06a214ac38f88970ffe4df400a8021019a23c430e821318c1033606480cd087e382c064872b066a0b8c8f68636819b02ec31088b88197163c8f740bb9c16032439580bb087e18ca05dc0bb1c160324395852b229a24fc313894d0e3e225c3ff80cb11e222e485840cb9c16032439594348177263c70580c90e5618bc19480cb01760b6c29588c5127e016402b899d0582526ca6381ff0bd217946c580cd06f21fdc3fc87fb0f9a223c3af903f120a21b48f8823b0d02193c4cb40cd927e382c06483290e5618bc4ce82c100b2032c05d82db118a015ca638d8b03fe526c19a82e3019a016c1a8832b0d52265ca5d823b121224148b093dd10d9242606486fd127e0b0429590bf06962422a63ce0b01920ca4395862f133a078c4cbc93f0582382c064872b132d526e49f82c11c160324395820d03c6265e4d29467132d0326462893f019202ec4c081dd0392526c46280c901760774a60c05900ae39d2a58c68323e1528e37984eea93b19f48cc52ef837a4bba0dcc1b920dd526e02c80571cd651ce6c3813d1ae551a63398746a8cf1bfc32c86831fcd518604f867f050d51060568068a0ff199c83f47618a621d84934c58b288107c633385bb03e13bde1a292689c17231477b8e0aa8bf3f34765544f8e121cb29eac65b27a951062988e60a817016c02c833505c654ca9fdc2311b854fce2c391c4a7df0d1c1a48a78a347012c8d153e98c9a194c1559502a7b70aa491953c381a60dba53ecaff069e29f29dfc4a90962551a43bccbb10ee1ac2976c59709e11d4e1a994b10ec64cb20cec19d04fd0dfe3a9837e9c2f020c97647538ea605c40b58e168fa7080c130c7d304c1389e03c807f1c4d4ef686a8b88970f0ae41608b86a4271c0490953bb8e2e0ffa9d0cfc109dd3e2e7c684f91f1541be1cd906e8a3b4e84a2043ff8a3a0ffa837c055091e41ba48fc4dd123d3b6e27a8edaa7671bd49cac4d509a600c2949c6ef25254e2e97e938381a64d4a9bfc5c326ef4a8c7025271890246da6cdc73118513616a8b8d9b03223612826c6730ba2091c3274cc7998e374265acfd5209a0c8a565d2711596161c65a52cd810a4b3265cc1ad234d31e663c8ca5077e32e292fd25f153d237e46f91d8a6eb13342914b1b869e2c6a9b9ccff0a8a34aa189d43906254d7e81e8366a6a703dc25e531f89e64dbc6478539142d394e03e80791ca543ae75d90eb29891e3e1a586690572080c3c746ab8b120f0498f86aaa6871154072534187ae18d299fc6f90cc220da8bcc35322f252a299dc6f927851f861a987e124d14c9e1d29458a5f350e401885d1122941963339064a3a3005ca844f499e923e1c1158f609f233e448e852f38b7e12ba96ec54b0aa62ad2739cd7b028639ca6b7c1411add4b66331866119814b561228650a5a71bc437792bd825a0432951c69f1f294a7602585eb2159497e92f8ab08bf317e47f4529b8b0e4c9a806c35320194a4e08685caa4e316142c68ae8a4d735141608c72a4d30d4c19e526195b6161c672525f86a62a2292cccfd0b0634a2927ca430cb6291a91cc6f10c2d0a667558f2702723b6214ac299052a3d4245cd14d117148d655081c915710c261848366a4671bb437988aaa44f55742be52138e062f128b7c59522dd47c633293949edb199c7b6435d83420d7244dc039113547462c19340a3930ccca0551a98b1e46a28dac4512abd098632f8260a3671bfcab951878352077234cc66d0d31434601590d09d77121c75d50af885242ba738c0f71ce122263a68888a30b19fc815503784da4dca138c271206d45d607b9174a307) (ReplayFast.packedGroup 6 0x2b5666f858715a94d760ff935d0bc156960de925eab23349c2c18cfaab1733bc2c18d1aaae31bcc8b5951497632ec42c18bc6aab721645e344cf805a101c267551587c64b92788ccfb1c722be2304d1c50db21c0c4f28bbb0c122a225dfc7310daa1b7c3978a9918123c444f84a1f8b0e287a540c3b707aa2efc5408ac50e064904564cac92b22163465953f1a42642825dfc6f71106428442986d70e021c0c2ec8bbea6c7309c1a38b88952b4d8c54a834f16394d8e1a3834914e12fa69f88a95069a2fa2353d4970d4e4d8a54dd51515360d1c53b551586920d3c59153f1868a0d245554d01a7e23402521ca430b0e26f2a6dc2092b252bde67d8c0f18aa3e9c5b242dd920a3b2c108958a84ef09dc16e4a87950e2bdc53b8aaf1f4e2a6a670c4cd19c1278e5df853f13c53386202870f29b6558a574cae915ae161c6704ae98b06162c5744ee78e021c0c5df4e7b937a16345104beb8ab24792212c42521a63e7a58fcbeb06960d1458f4d679cf654546b38ee6aa17556ca854bc18dfe2f02a88c55114a12a5ea889571155529ce54b8a7306922c7a54bc34f068e2a5aa5ccaf51c7233d25d9cbc90a862eca66dccdb297156861a78b26a12b00bc00e9094ab3f517c178959b87ba0f2c9725599988e565e1a98c00975f33042c48cee9753565c5d48589175d2ed65e585831769565e2c2858317495656631858318a951de2d484cd24164d8a267c4cf2809501e3799406971b2f442a18bba9603512ca3b8b3c95ff2c041a5834515fd2c065c6834716012a0654085870b1a2ea29b0c34f068e2a7a5e9d2e505e12c465e98b0d0cb62c425e9c65f0cd22f4a9a7d34f26c1564e17282f295032a042c28a84ab232b24573558f8782311aac6c1c321612f0638087031781545ea8b8280ab1708247e0557787ce0f4c01844cb8b2e509447884eb09963f72719c587157d324e7428c91157e55545a54b459c662d1432f8c92aae30d3c5994bef97de0d141a58b2297df2ce41a38beeaacf19ec8154c999a46317c5e68b712a72306a5a4d5671932197c5a455678cb219945a3555f8dbe137aaaec58b0b062bb28dcd39502ca46e2aadc34506962c72aa3c3672afa3e7aa9cc23d1c5d28b62a98547145954d62b484ec89cb179c2724d39808e062a5becb7d1a71502e48885c728155426622866b16715036a0691aa96fb19643328b7c99bb296432f89da99635424658858919b928cea9a8ce10aa228ca629c67d18a534e669c865f16fd54de05f80d3097514c62a18531195554663988c0ea9231c4ca484a4595ca06f40e18a4489cb139437a50c1835a4302a8bd3290505538e6eb8ead028a3cb2995c4b109520352669d4e32656334aa88c34b069a29c2a85cb33068e2fa2a84c5830b0a32925f5cb35068e2faaa83c5870b6d52e6521854314594fb633394b8962f4e542bf49ef93de4fb41a4834f162d5416017801d042553fe5c08347184553ee0e8859302c206122d4c4cd0b510d8e1b1832d075553de26386f4a9e7163c27754ef869a5582255c4ab096603529f6c34d13dd1836377860d0a5129069f68d090aa229029f6c53727d9483e24a89329a0b06d406a4a498e62483a51eca3d1a0a14fc5244a3d8aa214dc51e54e38a7e14c451654dd82c60d6a9abc59727c122469ca8890a5df1cbc699514d869a38e255ac4cf255122168a6888515694a6e04c83ec9e23152c7884c7f8d3e327a4bec20b006125ce0d3904703ad22168a6858718fd1a7e5d187030c6e25f44b98e8517ee325455f869f110a32442c390a10e9a199c32d8c7b193616549044885957e3254381874d190a162c9bd877d0cae199c8158c7a8baf175c442497d92e622a49778ba3151a1bdc7428bf7192a2afc61c897d1922367494d81c3098a199c32d87e118f6326c986c15529c14bbe9bd897317462a34454897d957e30e49778a1892e725cc31b930d12fa1d342cb92090dee2fdc64a8ba319361c0c2de8719111a2214260859709de0edc9ab530d8c6e25cc5d187031d0a2fdc64a8c8526f632442c18719111a483c5a5874d1f4a265463d520f868e4d124b9cba317ee30e46488973068a4c340e48a188a43133490794230ad646942938521080e4812a6bc09f0b32061aa69d44909d5533e3a78fda8d3f2fdc1a48abe8d3b1a7434f80d4915346845ca91a111522f828d0cbf706a62e8a7cad1a11f29532e8c9805c9f6f3edc96354c98aa21df2a63c587214153060258fc0a94b08f461a549f898a4aa2559cab30b1a161c63b4ab395721614559549b89de242426584c9041608140185495834a04d24bbc353039225dc7f65489a34a1dfaa24c6f327a5511e38090a0a87f080c96382b91f6d4e860de8ff0802b00549d052cd802a4b3270bc0151c2d4efe00a93bea76700549d95395802a4e52949c0152525147600a851ca5f3005497c4313802a0c4a6fcc0151bf1169e00a85a690df005443745f7802a17da2e5c0150b954aa600a92a88f9300543e44891802a224234dc0150d3541a600a9068a44b0054912400b802a002aa1ec015288d473600a91cca8730054a4f5427802a5292833c01520cd502e00a94889caf005472b50f1802a43c2980c015289137d600a8df4a5cb0054a1f52e3802a50f294ac015284d4a0600a9438894f005425348d5802a235247fc01511fd48be00a922ea4a3))) (q (q (ReplayFast.packedGroup 6 0x1ffc8d181b926fa0aecabe41b985aa1c7c44b87ff11261d7c44688510e2e23a45898b0d160e0b04481890d2aa2519c7c38637085e2bfc34381b91f091ac638b86b10cbe2c4432e823716091ac639787170d624bfc57f9303059612b45d446b18e5e468c58a834b05762ec4981437b82e62e6a15dc65f2519071638b9435038908de25682ca838b05cc38b83350e3e223442882f503fe3cf45eb41738e5e1c5c19a86f70e061c6444b888f0ffe08dc0e282bb0d620b5450486cb0cb227141a68ee9058205cc1bd46cb8e061c6444b87ff1382276c66e82b9216205cc91d42bb838a1c0c38c88970ffe1b2c15d86b1058227bcad24871a5ca0bba15dc6cb0cb2071449587030e3222343f186b1057627bc55888e315ed0aee38b8335057505ce0b98ea6857719643818719112a2124449885f111a1cbc37b81d9197621c415d8c5b2aaa318a15dc2bb14c921c6438861d18ba555459a48718c3a2ab2365c1c5046e1c0c38c88970ffe22343f186b110e22a1c0de86cb21622c8a438c1c5046e1ac4438872f155e2ce48cb8c5e838b2cbc55081c514112cbe0e2823714b908e603394e304711ac6aa3892a838b4c2c49582370e061c6444b87ff11261d7c42f8717066a2cbcaa382d517ca19641608cbb0d623e1c343856b085e187420a84391e063e144c88f83037307140dc837a97cb08dc5f78c98965f4c2c49582370e061c64449885f0e2e0cd4aa382d517ca32ec5978f032aae160479f8bff1fc200b4635870f0c3a567e203856b28093c0e19a8b1f0c3a15ac9cc80671bae1e446304b2f8e2e0cd42b28f031f0e0af45974be598a22fbc5f255478e2e50d2a9cc6ed0ad6501aa24c20d05e94ec690d9371a8c201644ce530b92561c5c19a92ffa8be39041e98bfe9d5b3bb46004aab850a4c2c1434aa58e2e3182550c659276127c60e4835893db1e4417a425b80e61a3c97f4237846e1c5c495943504b61c0c38c888d0dee2254424872f13da27c432f9555149927c64ea81c32a0d27b61a687030e32225c3ff81bd0c5a42c4abc425b955608dc38b892b286a1c0c38c88970ffe2bb412d89ab29d242c212dc1c90e061c6444b87ff284242c453142378e2e24ac55589f1286a1c0c38c88930f7a1cbc38b833503b24dc42b58f2d0c3208dc4f681bf1896043c75642378e061cbc5548a65154226c45528aad0cbe019c10b82370f6e096c11a53718e061cbc38b8335156227b4381871903b2225442488930f7a1cbc62d865f069e465c618806726e24d449815371a05e07fc30c8235042e317262dcb31165206fc0338f2d2856369c5959019205d27b6ad989cb0cbe27b258ec3d325c92aae4958717059627c6313892a93af45c4113492baa7224ac4eb87030e32225c3ff89bd17d255f41bb49d795561c0c38c8895109226f4a838c5a925754e4acf89f10e061c6444b87ff111a1f8ca8589d712562c749b88c1493e354e4acf83750e2e0cd4aa3843f0ad510ee1178f8086eb1c0c38b8719112e1ffc44a884911161f644468851066a165c72082f527a6517ca24820b09d64d7c16f92e5076e10ec1e7957d13e23744180822f06e9468e17a91a328bd567e63395398e061c5c19a8719111a214479e81ff05e9538e0ff8c60a5c34b8477b51978b0e4c0a781c717066a3c0ca71921f2192465a71cc1c92841238e087858b11c638e259cc65f0cb22ce264cc72f0e063264ad487b70cbe3374acf8b2297cb1cbc59c8c990cbe1eda187cb2d18a231341878be4a7e71bb4a034be3868a0d2c58c49ff96560d1c5f1492baa720d4c4958b6a93db4fcc4ff49d793ae3e9c4f654ed826a487ca7654e39e0604d40d294e2ab6b0d341a58a60ab3f0d4c49552e182d65082437c8dd10de0c34378821a937b26f498a92e118b5545637995148c1b1ba43064977868a25da34fc7170d3d3e962a18fa48ea71bfc3a9508981b24222322c6d50c89140e2a885029887310c16ece4105b950b6720959e8997390426554038cc23bfa980c59711e146d62c891b4a30f03d48c350d1805a4342713c07b1c4d45ae264916aa397160c8e5415780f6055a31ec6f90c791b2e1a286ca8f6f160c3db50f18dde43c282ec03520b9169e26685a68c8b1ccc32245a1832a16823c3c1490f0d47be2c891eea1d3038c87450e38b12438a568c58915a137e6aac8df890df24944374bffa6020bd258dc99d28064e124decaab137a07245714a9195220d2458d4a9195220d1c5354a99a94204ca53aca75069e0d1c54c4bfd8692298253acb21069229d2553c70327ad27c61a289f1120630544f6942d17f927c61a28c1913e250b45ff4aa395462a9c29f95b393620d3c4e5496592ca2aa2553cb2f069e2a9a5f6c5bd17d952ae1a2873d18321fd44f84be795520d245f34c439c824b8a5f6c4c329564f5259bcc43166e0d1c5f64c4386960d1459049fd8aa627f2551c34b069a26ac29f8a6c94d329a4551834f165529a61a5834d14d12ffe621834517fd2a3e5478be306922a8aad8c345181d56be1a6834515312a3e1a68345151d4aa638786f125524b92ad6ca5b15f22f6c63686cb184956ae04c804c93fb14ec4fe55a586f60dd4ad290d285f30be4a2f44d98dee16f492084d90ead2ede5e68583176d56a66288bb719ee2d84a9c8c0aab4f3904482c9052b360bca954c4070c2d4a2694484cd2551) (ReplayFast.packedGroup 6 0x37ec19892c11532296c6888539148d0716199874b119207141988a991dba296c5ed811f1a2107166a08af906661d2c464855f0c5233ec0e28a931a22130c4168c249527043c52d482d8b161cc41a4882c950f4f0c25e4a8598da350c532d4d114c92a0e4268a3a948f291c5e58d1d1d22340a540c11f1d912996199874b109a0e5c1c98f43242d213680a930482a706fc033810f06b221340a94a4390621e5c033814e94770e5c7008392944337c47f746ab8b761aaa50fd1cd250224522e5d2230b9650f250ed461133a0a7c4554279a3e609e40654a13987a0f046254a0b9776162c5444a01960e160c58549fd95aa160c2c58ae693f3080c5c2463d8e36223444788510c7927c632290a093d30214040928a93c71cc442c49d58a860d624e9c6631fde50aca5986b329ce0a440ca905693970214040828493771a3c6df4965841a19fc17989650de2435a4b2c20d124a0bcc94a86f1041d1f7e26287de9257197c98147f1877a1fc2486c2cb0e9d23ae37882e705ca17b41e883e5006123a61a9909891c7509448483e725291ede6518537194118b62c48b4e8aa71a3c7f282868a7f16145fc453b841a24944cd82ef079a0f7c9724389840a48921bdc20525290dd633d82f31e6e0c0e1e892e484df19ec79b423991aa0c320dcd51505e105ce0dc8a5b02e6154469381b9837227940dc81730a962eec0b985510aa606e4295823904de479c5cf426f8aa214fc5de4239847205cc2a885530a7e06e42958b9b06062f1c542826f069a160499d83b723c90c0e2a9853f0a562a0c5ce83030b1a48345d34303869a278c32d872f27e108e60b9854b047206e45dd426f977a4f845cf41b9837209bc181817306ea1c0c38d888d0fc61c5c4ee8fa723290dd650481b986ea05cc137854b0aa206e4601437582e6152c62a826f86061cbc0b9852b04de0dd4316838911d20dec19b853b269a216229dc65f0cba273a1bdc7030e362234474852b0dee1edc1bd95610a760f8474d47b791d21cbc29587b70cbe21642c091e28f6f274c29b89d48d97196466e43898c5a0dd413783030e061cbc0b989cb136256cc32f852b0d960cdc1c489f88d9714ac4fe89f707b6463a316c37502e614ac265437584de0c0c38181730a560dd438d888d10a218b426287b70d96238c3ef46cb91d21c0c3978ac30d962162474c34d069626aa3dbc52b206518b6137870302e623a43db862c91d305cc181826f04722a8c381871b111a2144397852b11d2197c42c86cb11d607fc79e8a5091d705cc29590430de61c5c9fa46cb8d9639ea474c7030e36223437b89ab2ac248344e7423982e614ac38b82388c5b284c51d437584de0c0c4e593e3140109be0b983030a7e154c2a8826f06ea06e4397852b18220cdc9c38bf507b636d47fe858110b20d341a58a6e84df1c5c0b9852b04721c0c1ba871b111a15442a9853f06061bdc316826f168a324a137c72f22be2b0c1378a97158a556a137c7030e3622343979241076e4b242c0826f10b20d34537462d8e5e05cc2958b6726de2a8c32f8a81231d0dd60b985510aa614fc18187030a561bdc38d888d1862315c8af9033187a2594ab08aa886071c5ca1a83750c5a0c0c47489c511d6196c52848eb8e061c6c446872f229a28da474c62d1411238e1db890314a11ede29586ca86eb1c5c1ba820d124a21bc1e983e725ca4fd21bac62d06061c0c39781730a5628243db84c506ea238c1a688e910b2196c988924e91d316049ad8a4291c726ec2a689b286eb1c0c38d888d0e5e1bdc8af8375138a0d348509561143d1ede2958d010d9749041db918e8d630cd44cd462d82e618b42a5855119c918b60b985510aa614fc18187030a561bdc31681b90e362234365820d205e1ac463b94ef15711b2e64887030e5e1b2c3db915f264621642c08ac526b24b223dbc71b111a1bdc56e9561241a32aa365c34d152518b60b985510aa614fc181870318ae18b461846b1841a0f6c437462da2be4d4461e865d0e5e2f9c850453b943a14ec505437b937214ec4d943758cb61974510430386ea0c0c381871b111a219438b81730a5608e4397943519b6196c2de92411fa60edc0ff8b1b07fa0f04515858510b20d144f44375860605cc0dc854b0e2e14ac11c8c0e8607282438b81730a5608e42a58c548473165ca6941b98e061c6c44587d9068a0b841a98303028254ea0b9c17317b605cc52d81b9047205ccad795ac837305cc11c81b90e061c6444b87ff06ea42c49be81c906a630621bacb211c722dba0dcc717286a06e20e2c6611a6506e60b981b9038a34cc3338375199507160dc837b02e608e40e28375813e0dd48e58d2686eb05cc67d41c58e0607141ba8d1525de1eda1bac7030e322254424888d1eda27c465941c599be0724a108c0883731c5c0b982391c8207141ba81b90cce332a1bdc17304721c0c38c8895109252aa0dcc7030e3222344288717066a06e41ba42f9a5fe468a11cc17318d90716ab893d283730be417a417382e627941bd871f112e1ffc0dc81c505724df493b925e838b05cc0e281b906f656d453095790c5906e60e281730e2e0cd41bd871f1126225c3de87ff0d620b540dc86cb057242c49be8f8711c608e445448e3888a372c0a28ea68d9723ac5898bff0582519c00e8b0f0c3a2c0c03880671b9506e6358871f112e)) (q (ReplayFast.packedGroup 6 0x9c487c846d07d2425c3654a178d9a015a4e6ceeb297618ca4a6c74d0cda0e5c35d82f1249211c6378864e870f182487c40a1a55a0e8202bc05718fa159c05080530c6e18d433781e3139a0bd4238838705e61bb44a6896501ce314a238c05300ae18dc31a89cd0142078c3378c7d0ace285c8fc8471050e0bcc376894d9c16180442644718142014c02b863703c647e417a866f18fa159c90382b3231611c480f81331cea15bc6e2894c942f028402980570c6e18d463e856723b61804426805700a618dc73891da936b36046d781711ad925364e089c3129a26d202bc0a100ad04a6094864e942b030470249cda00617fc8ed45fd855609221d0c64f0ca2021c30740a180a6285431b86350742082410685fd014228542b386370bd208341048053074218d44e68c7d142e193c56a8248942f1804a2d4a158142273402983330e960e440d3856306621cb437586ed0dd21c24416836f1fe6449c15485e90c9d2736029838701e649241c689cd0c6e18c438485630e59273610691732975028602980a106ea18dc31a83a129b60834a688adf0bfb0bb42fe8249125702fc86645fd84225564a5d85fd27650dd6199874b072d02860508aa881db39d450c40a186661d2c2b183310e5a1bac37686e9147608347f940538142014c1ba868f1892564c903874d13da01cc19982f3017a0b44076856718fa469c12783951b8a390c1a889ab14f229845368a630e061c643b18fec86eb0dd40299593240e158c6fd8c7d12560e1c42689b995aa0882495c05305e9232e851922b072921364268e371b7208bc7a2484d9eae4fec79d43759196014cac980a10e9a1b341ca884d217e0ccc2b38c7d0d860dd412794552a86390c1798e75197237144d548cb909a02843a686cd072a42fc199856718fa0dd40299593049e24ac87688cb003a32e44dc8e751b8a390c4d5492b909a0ccc3198053240e564c050874d0d9a0e5491586b912561bb491c492b80a60bca1bac05301421d34624892b1e9e0dd480b492b8142014cac990e480a71e4402948cba27a125420886192129014e02980a10e9a1b0c80b902b276d22161c881a7202d120644288ca86eb11f49db4053909a0ccc63e856701421d344958395217e417c73a89c9203a273400e804b042218cc2f7913900a6160446540538d7244e489e8375061a12046d78dcf1b2a37246f58de90322014a4e6c0a1109a0ccc2b38c7d12561d341ca905f217e39d44e4814d06e244e44dc85811196273430c950f061a12046d78dcf1bca36546b68d8124ae00fc4fec19102e203ec82a49cd81422134199856718fa26e489c86b905da24ac3a6839520be27240a6901d042642540f0913d06ea0c342408daf1b9e35b46e48a8520da36024e4c74d072a0814105867928ca0a0c4dcd113264124ae36680a091973a1450a89b3139a285c1a7892a909b02843a688ca8c1311b4a464481845e399a0a6c5eb02990dd623691f4861b2bdc6e141c59f0a3e0c20c8dca8143071434780a1146227b43c8947d00e60ccc17995931e6e02fc05e80ed01de159c31b82510cfa469cab641c5814212043048dfb240e0dc44268339038a0c344fe8a7506ea2efc9f843758c6e195c5aa83751e6d0c3624086091bf618dc33e86350b820c340509593240e28c4179896505ce526409980e71cea296a426c2f50c13213405089b90c6e08344fe8481146253441b881c5139229d4a3786089393272473a8f430269272652c866513b126e624083330e9640ec39686eb0dda1ba47f99449150512065328566829b4f941f740a1863621340a6871718fa2b9c38f888d1056223c196921315ba0edca808635014212042b386f70e5e2c3c80f8b55158204cc5758609160e398476289c913712c3ea808717161b0ce41bac3e506e92c1e446882b111e138c575ca9111052b760a687170142540413784b489031704186867d0902462c62982810092536c12880bf12ca028a240c67d0672536ca4c8049090249c48fc901f017a3fd40b38b1693931df41a789c88d9737147c989b3136e0eec4da40a1909a2b740a695010bd62b9c38b8635041a084419685ef029a1c5c2b38c7d06e212d47a181351cea2bac1ca80a12426400c24984bd017e4b2c8e187b30d962c1444289b30efa279a3d9cdc91b8636543d98dde960b399c1178af79ede10647b84aeb896a0e04ab34ae785ea21345734ad5817e2b52573cadd29a22b7e1c7882d1e86411c25e4add829a1c5c5544ad5819e075a55cc49526a50b5e07981d7019e0b5a557d193200e24ca554c637041a2a8e9c192c2952f00d40198008950b37246f5863b1bd1291e02582f492e725cc1c84339865a0ce21e7c3d307ce17ac52141b9879e06e251fca470a9e14d451f4a47949614f46834a43865a0ce494a43e187c212d251ac2f30de613b2130c47922d9086695b8c9c82a71bc41da4151840609820a6ccd9150a0cb4199814d02a22a5c10c8a5f02a62bf20a6ccd919162af46418c8f142e2e840df86e7021e053210cca4b15d6291c373810f1485054610c8ad9146a338c0df8a3519c6335c0a88bb8952f28fc683815315bd2a165428cd90ac621347968a9394be34ac0df8afc950b158c4b54a479496047c5e748c9a6a64c141cb482d81a641e20e2cc6d038a2a122afc0f5097507166a183330c461d2c46481c50a56) (q (ReplayFast.packedGroup 6 0xb5e16b8a3a85a32b2c54d91c4812b025425a426f905a405452a4095a9a2025416893b703ae02549db874d00ca485c1c940a988be43aa04ac74d072e019604a80650b320d5c19c833300a60f3c8fb838b070209bc1768211041202a431a43cf86660254032859906ae18da04ac4b528a6019603283390666014c1e782ed012a084410480a90d9a18d2134c34f011a09a21e7c06506720ccc1968053012a0bcc12c84810ad60f3c20f44818666025419c82590ad6019419682f30dda014c925940686ff0dfc6b843cf8dda501c1738619079e0e947f4945901a204bc5b143cf8d8a515204ac0650666552a032c0530672025417683cf00ca08241088333015218d43a69566879f01941998637072b1d3433b902a85ff17242874119883a35c2054c5c10a1d019640b8119012a0bb419c8333065a014c17f8211041208342f280a9079e15ac9bd850f258218d43a68395203a4ecc2738065234a414428d802d2ac620b492d4065952e4dec2b583711cea12042b680650a0d15b64f2821714ad141e7668f191c9227f475044e79b9e35b44da8dc904ae29ea1e7c09505fe08442f5820906720c362c7801485ff046404a82ed06660cb402986330c6e1c3c3a6839505fe15ac4e487a12a0a4144266937524da501217fc053066618cc387809505da0ce417f94f52262489217fc053098a53ca08cc817079e0254176833906660cb402985070422082410685c30cde25642f580a90a1e18d43a691d5072a13349d98119114a145c8a590972ac5046631a835126f615ac279830d09ce04648d28dc515762af453f903f042e1d8c17f44e78a4e39d42b686ca861b0c3435c89cd212e1b2c7c980671bd6367c6e78de71ada36bc2479589031e139a287d2fb156a00c2283c6330e1e172471043cf80a6131404a82ed079e170c37a820d042202a419681eb066613cc31a85eb0d324794abd85070a1e1ad208ac0fb02291ad69608fc50c6a1d341ca86b9139a425c35a8a190f62204c09d81451d7a08bc75f481390263a3c1178e8a9027362c09f822f1cd91ec63d88abe8d6b1ad44e28d671aca1ec411784191c463aa23d8cd851ac2204c6bb46b580ce361435a8da51b6236ac6d18dad0f62358a35acd8b102604e46cb8d931b1236446cc8d5f091a1ad2409c0091aea360c6be8d7f0f63123c35ad58909cf20447e143cf812a014c17681eb066618ca0f5c5c91c75025619c8333012a07ac20f874d079d107e13783d107ca4a521e7c67b0e8e264c23b85ec83d70ccc0f5874d0c6d07ae199809506720bccab8856b26f60cb417283ce837300b41f74095902e0ccc19c81b90ad6096404a81ea84b31f2447141eb85e60e5465c832d05ca07ac19981b90ad614ac37886ed00a631fc4b583b709ce1d1c3d886370d6a25fc7a783f500920b1420f8815112609647e48a9284b3204c428825916e925fe17982e505ce395c943496b866606e4465c0cb0ad50f3e0f5884c83730ccc17991f326f606e404a8817072906e637686f32a3e213204ac74d0969014e04a805300e61a3c0e98974812b014c04a83cf13720ccc2b18e410372517a1e7c569012b02541c3c33312d50e06941921b20e903b643e83e923a244c498094c109d5025604a80ed119617ac17a40ed812a0f3c31b89b90bd62c3204ad4d100a64bb463e83cf096a1664465867b0e8e3d0c09a838107160254076438180a60f3c25a867b0b3228c46b4897f17fe179450b8fcd076902561e78f43026a014c9768c7d096a1664465867b0e8e28c41b8918b07020e2c79b8635041a08242f781e72a92025425e80d309320884072824f070d28c625a9003092a120c04a84bc942f114425a49b9879e12d2465c3cf0c6d21f62cb859907d10f3e1e791388f67189416543cf8b26014a1c3cb050f6507ae4dc88ca80a70e1c19c833300a628c40f582090bd6285a0f5c3cf0e9a014c2c78f4f00a60f3c51881eb0e9a45bc9f341eb870e0ccc319838714620f3c199832d00a615a401184ed0dd61bbc51f874d10fa07ac5214a3f8d7243b430b4259916609640338a5094630e1c51f8a3100a623741c383392aee0e1c1998633079e014c3a6916f14620cb417986ed0de24a9c3a686b9276e185c521d017119528fe017801b14850f3e0298387079e28fa1bfc37f045a359a1e7c333079e18da518c985146213b40294a3f80a628c451cce9b096928c61c383330ad1285e1088fc12a6925a65238087074e2f4a1c3c38705e911c633686971f290e1e1c3847100a525660f98a3929751ad635a956a929b54744ac839088e31d34238488592e60dd2238d16f0e9a1b341cbd3b7202e0e5a1c3ca650c6a22141c385eb08e111b62368d9c870f22141c38052910b29942b446bb95aa0e3a304cfa90c6d11c631b874b289d11b69b78a3e870f3f342764057896a3d0c738906901c9014e18d805300ae11b49038471142e1824199856718fa0e1c51c884c8c131d34442447188da564c90380570e9a014c46584710666159c63e8a17109911c63a6866d1cee0e5c17786bb28fe11c2236c05700a611b44a683330d720e1e3a6920901ea0e1c30491db0c65253623680570e9a221402b874d00a61aec924856312d22732236c0570d72014c02b894d0666159c63e874d142e0e5485f8e7520be0cb490489cd03da11b410682c488db273463e85670c66) (ReplayFast.packedGroup 6 0xb9411282e70266484c0e98731277602ec46acead181d074e4b580bb1582484c37b93bb2142074c5488a7310aa3bb49638b58817733bc6968a511a1a2bcc05d8bd68d970bcc6308053084b566c06542d185e60b9c172842500a6187446a862703c60b4437882e705ca014c46a85ed0e8a528a212c2e702660b9437886ed0de60d9c0b9833503c6229436588d5008a159c63e842495d733d45758cee95ef1c648e2888d10561cc436f84e1181d019603290a095e32bf46678b8b110a2bc457b406580ca1c6257bc08d1c1d0196446873d26c20192578cd3704062e2a575d2c716c92b9e05e93aa89970bcc2658ece95bf2dc42c18b6095bb402c55a475d85721d7255dc67b15752b2e5788aee87e3402c1f8460b8c1650ca4b3d20512ce1942543cb8718de2e1c5434abba5e218d2131c2bd04c5271e33289c695730f247fb4ab583de4672554c28103e629e211fc59302c608fa1eec20504160bb49d943cb9c82526c1ee83cb06f600c2551c2e1068e54c254ec5850b062d320a9c40505ca0b9c48b82ed02a62a740184277808e09da54ec4452b552a6e2a8913289cb1394653866b16c1139633286631699132e62192ff09960b7417684e493fb27f49814a93997e33224fec9fd214127ae2a589ea87e30fc41794a7d94fa0d1c5fe4a87857a2cea542c1bf112a2124a154a838de24a4a53fc34f06922c6253cd45b05da213253ac249248e564a536c20309cd29969b693351975298e261852d21c52206160888094c30894960951a8f433bfc3d0884e94b3342c6764a55847638ba511d34103c5276e1a98eee83e30f040f847e183861f82452d559114a078a194c95903c60ca421e884c8f431f6482040a18f4202824e3c2bd1fcd0b465aa8ac107fe1bdc5e08719111a224c447882b10be2efc57591c505a229cc53a86830b7e17cc10b9467057a271c58486e714c102ee10b811f0175273e51189db0cc6273a511c66b0cca288a290c70f0b2651dc2028520925b02fc25e43e585e619c437986ed0de211549f4435b8cf61bc497283e50bd905960b2835a916f333c2c68afc916b1bbc2e783ed09dd22c645a88b1125a22da523ce231d060022521c14502763ccca4a8ee2947f15ac9bd8e74947b04cc51dc3ff147510e606591f3087215a251dc5651ce90ea62e1866f2ab22ffc17783a707521bb49f443b5a72a0ed24b5d58112d5255e814895694631b5c2734a178b7217f2503d55d24c10c3e1878c4e93ff1ec48f88b6492e73bdc4b98fbc93fb1bfc3818bb293e7160c60a49c99836160c60549b98b12300a4dacbf306922ac24bfc6670cd22d3a4b9c23b02aa37b24b5ccc10cd62dea4abc60f29ed25561a2884b0e7e1fdc3f49324929b289c51b8fa51499050e38d888d21424d143308b888283050c0a581411b1d050e6d481431d85245e3768405280d23c63a288f091c71c3c2ac8405280e07aa464ca3d2486340216cc0f705b11d8692f8ee51d121d84a2148aba40a448432648859a26297c08f8bde905b05147574813905a204a203c5d1080d0b66a4082d8890322ac442848091573eb46ed841b1f5d22961f38b1c910b107420b8ddc90eb1b5448b430387ca0c0a42cc6610cd229da203c60f080e02141d044fd9b4e13f4794482d868e0d2c5f84817940e0d144f9481581a64c3a409cb25068a2cea3dfc7b10b064e4cac841538de6054a26dc88712aa49e442a84da8757173c3df83aa8c83307c631835317a1101e350860f0c8e190406284068f672f8c4ff47b199fa4bd467d43b588b20ed2074c0e905011d8e42c8bd68e5b2a7c600808d164d17f6338917b0bfa1932365c1e30cde395c9f446c58e861cb235ac6692b051a9e3988c268d333ecc7be863b1f69141e0d290fc89fb10647954453a5ca1efc22944e78df24c5a258ca45140512066ef84191f61114e37883ab25c904a61248128883f344c67f84fd15f9101e2e783a1200e1aa21d5c45322f50e0696d857886af4dcc52f42d78e860e340c342a98e62308213fc27f0cca198c3308b5084ff09fc5bc866b197909fe333866916ad074e449888727fa0f3a032ca7b17122dec99f8b2680a70c6c029405784fe0a1c33988aa80a7534402b806500a6074c3a68f4f059e39dc1d581811cb60744154836e83a7321c032805306ea0b5c0e9835686eb0bd41058bd283a7015c0e881d300a600bc25a88d7287212f494f80d304a10d5e0328ade85af014c02b826f0e860e3490c84b484df265425a405380ae09bc3d9826f00ae014c3a582cda3ee12d2029c08b00ae01941378bff00a63f8497f8635005a1c3cacf426f80ae514c137805700ca18dc3a58375072207440e98a8684df1b34551426b998e3b6204ac4790e8d015ea688381012a019402b83570d9a0dd4258887480af01941c0874b00ae512416b40578c62019417880950702019420f867f05ca09ac105809d29320a14143829f059a015a135c0530e161d2c379894d083e321c17386f30e161d2c97292a9080e09ac137950d0d4e0b241c8426b85ea1d2c229826b1109107e3a582d785ae25cc51d4381a9a20e021e7d3ef12ae2a721c0c095072a0e0404a8065079e481424a8feb119212f43a0874301d6120a1e7c3cf070201940298409260a2b7a1e7cab907010e5e2f5863287030e0403280532a720bc21c0c0950b2a0d5c0298ef50c6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x199c3308ccc80c3014c06495a70672253490380611cbe0ca408d8bad196e1c744468ca90e2e33341fe888b18021cc438186f702a6332c5f68a65195a3314100c5210b3612fa0a9c7170192481c03082f500a6569c19c894d01fe397c194811b199a4b6465483fd209e0edc4af867302a6164c8c541538ce60bd417995a70c1e007c140849f210618bc55481530ac9046ead38667132e25b46728cfd1776303c38e85510e060b84449888b246e12fc3af87d905660adc1618fef0d0212443078cfb24824f5c1dc83c5040208ac08d43398e2e0ca402980c92b4e397c903806101fe2f5c4c68cc11a6a346c5288cdb25b24db4446889510462124a1581b700a6569c90382f30de20b9c4ba8089210602642348465147a4a541db93a48653032403082d18cf21d346a940c98192014c17982f506721092073caed106e307a064c0c9240e03fc194920701fe2f5c5798d1b19de4db444a884913aa06fc52840c980c2230403080c9240e014c0738985120903263be934d240e25340648061189246b48ac82cf00a632a41fe82d08193199c06489970e06339456d94c9181d1df6903934d01fe2f5c5798d1b0e061c6c44a8a5110923ae2194c32907530ea43818bba86532b041948bad199a289c5668c010e064b642a5877c86532b0433380c90782413c38183288c1f19cc00f89430132263c3078d310c99263e01692949183263c46082f2931f3124075915901460bcc00d923315aa4392482c43f09d92356378864c85a3188421f82d0918331243a6867905ca506487248b78c8a28c4850430f8b120f04a178eec80c3481c38b806101fe25ac72f88b7114a25341018645118233942a8830f26052306322854b11824c0c1a38c0091833e94776870317a122de72f80ff12d61bdc5bd8cdb0e3e223c6108731131d0ff638b854b07f922965ba8b591f4a2d92442c3c1077a3212045c3c10bc10186029808b120a0182432c083010e15ea418c34716f51ad6ac286b51c6920a681484c728791e9e2c4854707761e9a372c6e516b11ed6332866316551ec67f784630d0252d23d3c6f7083e223438c86d52711107e415841e8f2f034c8224793843a0caa3b0c4c507a652441f383d3143d1c1e0d992aa8dcb19ac3318b888d9716148ff467582aa2a8a1fbc8930ebe223441183f681cf1d341678c4922b209148db80e7017a3a322fac0ef050d13fe22a87c30b22381425280d120fd139e74488a907f255fa272cf471eb208ac7c044af88aa1f0c24c8e04883f557c42543f79f763fbc1d1c44707450f7e2a193ea87471a048ed40ff81fe21bc07f892507462a92194cac10752152c51389c513ea0ca452e43a99582303c6548adb19fa0ca6398834919a903fe93f80ff0652078c0b9835b8c3a014a187c347181d03fe07f87171c0e1c5c1d481e301fe310c1ad82e3240e4e5c1ef830f277624442e2940a87bf264c55d430f861e51bc1ef8589199a1c7c5ac88930ebe311c66294b119950f7e5aa871f11261d7c9818b37163e54b45f7435b8752078c07f8c430e2e264c55d835b0752078c07f8c431cbe2d54a379303079f4d8c9bc94ff079e0d1c4e3868318490f3ea7f8b85079b299458a43a9a4fe0ca2187c71f11261d7c4468865061e27fc67e4329829e0ca41d1c05307be0f3494a435ba6f22e344e88a330c0a271c5328a290f610ca638b8173066a0ea2168d273109903fe93f80fe83a70af435940ff829e1c5c030902f01fe014c30e862707ae4de40f1871b111a51bc37b81e91706212ca5c8f111416299457440ff8e2e053c030902f02e6078c1eb80ff17362a2458a8bbb1746151c38f88970ffe42c40e18bd081ff1c5c0a78061205e05cc0f183d7076e074c1d5835b0b8618e4381871b111a224c44588971056217c3ec87ff05a20ca407f8547169630e48d0937c8653497c19440ffa05e0b44279858b09be138c26086e10dca03fc08786f50e1e2aec35683a30602085c635937d17010e8eabf88a9042e12bc2fa94d9053a0fdc892879285a33b9416841d3a4261c6c44688970fc620ac3ff87170ec2283c16883290b16074a194ca7b26fa2ac2168cb6526fa31520a7d559011605ca064ca8917762794064854b0dae3bb2030c06103d225ac0a7934d02ad07a60f495a1153d055e0ab873121421b5c38184e704062c520abcb93164e1c0c10189f0829f25ac032ca95158a30844f18bd680c301840328053029e1cc40f48ac10c3a4de40ab90a083d30d1c1a48a7a82af564c32b93670b86189c09482f509ca5204194854b139d053e5608c0f17262a7c6008b270e060d3c33589f50a96043c57b406582e6256433781e30b8626041b3833500ca407ca3e80bb1a9e497c3da9481204a059c46d406583c6189c21e82d51a9d018603080652222014a032c173114a0bca031d47f0ce901860328d9b079e0bcc17382df18522bf46678b8b116e0234031806102662bc446080ca80c7019457e8ccf1716023445b8c291b360f3c17982df04b201866898cff09861bec5ef870713462bf452f8885083e043c3738533105220c43ec88330eae1e5c3d38215060a13fc1d1814f02f607a4246806100c6055a0e9c4e324d2304c62c92e1178902eea388f4680cb0bcc1688c610d9602ec90980650e624eec46a8c2080cb014c0e993bb1582484c310806483a7014c310827e8177) (ReplayFast.packedGroup 6 0x2a9c11a40a18142018415b820b040a07fc029809d05fe39042cb8fc1002a4f841db921324861c6c446885107724d7217fc15707920e3438f888d10a2028403082b7041608140ff8053013a03249998fab0bc216e436b83b70e3e223441585931cfa0aec2cd83df061e331420282ff076a4b921efce5f097e33921e4c0a100c207fc38f888d10a23cf408d43b98cce33321c6c0a100c207fc38f888d10a23cf415b820b040a027408d92650577164c90583b8856f175404e80a100c207fc15b852b02ae165c8ef92ed24260edc46442b78142175413f806103fe1c7c44688510bc20edc06580a10baa09fc38f888d1056229415b830f273e333215bcca921ba33f2050c09d0142014c90d899507160e34a3088d7041602145e9827987920806228938482af0f7c9c040a180a6080415b82010142055c38b83ff0a56014c2e489170e1e38820abc71713ba055c4468851258e1812050c0a102ae223413c8cfd1a521b5461342798cd24e7a050c20102ae224c3af809d17122dd45b286610ce217548e5809b07ca5484050420182ae222c446809d00a60804295827907aa4bb213cc71713ba2e341fe870305c22924a37869109b25642100c71700a608048af8278840313fc0ab888d11161a4415d872f04022c52397c8512a4a292461242018e061c5c04e8691057651bc37c8b75170a2fb41008b688577160cac882bb16e91b562c18a488d2321445b2952519f513fe0ab888d10a213fc5c492c71a7913fe0ab888d10a21a44449885f28de17545bb84ff0e5e4c1c36a8f0f29fd1cbe2c187bf2b224bcc69046d5a9fe4ccc34189f882af1c7c38d870302ad1a76a4b800a8d231754575459f8ce211543e1859f0d3a38122cfc59908aa05842bd43fd953627ac60143a9912a2124449875f111a208c8e089d28237046c6654235975a265c5dd415797a22e342a685371746457c5e241538cd229b20a1c74d0199027611a8717013a054c3a791850daa027411a871b11261d7c44687e310a2054c0b983fd0b9208a411d87c30d02167c0a183a9282e1a443978973153e162c0ab472f98e2271c59e469197ba2e6c8f88b148be71df498943fd813a1c5c11a874f02a6461404e859f046a4de438d888d10a205cc0a983fd028613fc38d888d0fc619c425789730b724ce459344ff97b24b1c58a43fd98d64b1c59e423582a612b404e817302a6115487c85d50e2e18ca0f4c4550b2239f4266928723b206bc33886bd25aa4caa073c5c90ce20c1c22a91b5254608a4123803107fa129a04ec15300a6027436c870324262a248af8a0b17762e3438f888d1056138408789e4813b054c0f4871b111a039c4288f3d03fe164473e91b50c7219fcac98aab013a4a52073c15303d219fc02980e70b2a0f54a49949a81cf1c6c446805302a6039c57c9591095a350499f8c2481cf054c0f482350e761cf41ca871b112a2124446867f00a61be42c88e7d060e46d439780e725ca07fc1028fd3272a16e446f86f509fe1c3c9dd42358e362254424888d03d2054c2f982350d2219140ff872f80a6164473e8307236a4a5211ac7e300a6054c2ea87390cc213a45198bdd134219fc1838455046a309c32982e10476091c1a09395261907a636a87330b7a196c0a992411fa60edc0ff81e90b2a24220f4c65b0e5e07a434846d58dae1b543818b1517a22a2453e86690b0e29b2399c05302a61ccc8af8a410be607a415b8b8515f2349c6a08203124d1cce0f485f302861a4439a81568d234284aae8adb298e33920a1c7330e72050a2f9c053095a054a2ecc203116d0f6602382f287531654263845523de489c1db802b142e1762183c09d07b223ea15bc455098e457c88694e1035e50c211ac6ef11bd054e0a98235196e2eb45668c4703860d34acb953a846b08d40a987d7159908d646a81ff056e198432d805306e20ea412988d503fe054c5d680c90e06188438d8cc51126085c2dd87bd10be17cc119823523660a44070848f0d220c1c16343a991aa07fc0a983a914d221921d4c1530752278c4a788d503fe175413f82b68753054c46a81ff07522196ac082b6875323540ff873b2666257a0a9c1530752167e43289b48b3b31ac1a68af4875323540ff8667056f4d3445b415380a623540ff8905056e054c46186d70b7a1c6c52d859d15f1054e5e881531a4d0ade1d4866711aa07fc9a688b726660adc1a4859e9187199c9428fab0e0615444f2459f983e2e4c4fa936d0b3b154454242b78c722bb457d8a8911c22bd447289c526da1c0c4718551118612fc4498ae1056e0b0c2ce859f0ebe1e047f7884129c90ea633388d503fe275436b871b111a21442f083c10751241646a81ff139e24144f1c62100a52416333933326f2241469d49d58cce4a147d587031719273e0298eb50b02188433388d503fe4ccc45b8af50692308a4c7c8d503fe4d340f488b692bf2d4c1a78ac6929f29fc56649058b7a4a1246ac71700c23182460c8d505e521d6a7485b690df163445b4865869a0d1454f477d83e654ba31ec6f70c7a1b5c36a92908c1f1bbc2bc449f8a9a127a290ccaf0cd62daa24fc66720ca0ef443a437b80360dea232c2e327e50ff600c83fc867319bc19c4425841a21ba1fec0c323710f161b88a44877321944a7433981a64dfa194c5431f21054e2de93548237349c7d28cfa8193)) (q (ReplayFast.packedGroup 6 0x15403f848720e10f1657283c5037e317228dc147029635ea1c6c38d0a421c4428d453d80960124555451b871a14842ea871729a231847678717071a1484a688c6103fe0b8c7208205084a086c7e083b7206214ac37a85b90a3514be35b90208a4302840b9451b9fa21c7a1c6c38d098e17243888d48871b02842ea871705fe17243108e31066a165c17c82f504160e3228bc1ed0a2e4ab4a3a8593113234e475a824902c2421228bc627099313240f691710491132626494748a2725fc29044c989920b2c9568271009623ea264c4c90e9207b4124947501a619b47ed84b6899302fc92344af8ce212ba19cd14f0672491a246c6fb266d12061ed82dc87c308ec760437f8cf64bc21b2c36704d50c26289851b03dd0b9628b851103dd0b6e2ff924c84c31e2c3ac84fb091a55948e9422192c656748cd86a8818b033c06240ef9cea39ac07790c5028e361a077ce6b1ade35ca076cf8b1dad031605e82da812b0914142401f80a60cd400f861b00a60cd403880950b2e1c9c3958747260240c497684c900960b9204ac053066a007c384809505da48f402983350e56007c04a82ed00e21c243c8805319b203141108e6f241604ca062c05306ce03bc869957d1e2a3b9204ac07100a60cd4393872b018a21f404a80ec818b014c19a8727003e187c03880c5092a12d498293f91fb5031602983350e5601c417982e702660f8411083090902434cabe8ee50a7a0efc6f28a431d6101c602983350e5601c41768053066a007c39380c50c361c241b2804b201609841f643658c3e28e2062c053066a1c9c00f807105da1e441b28cd90c361e4438480c52a0a4cf402981d9241e53a43a840c58c3e03121b2ccd900a61f22172c47907d908861b388a90f6a2862077d20f090101c60298335003e187c384861b05e61bcc37882e505ce07641b2908300e601c4a3e80bf017a0304077801d146a088402b816721b2336453a86811b8a390c5338a6b14ee29c447e8a6e86cb014c0ec82f305ce04cc19a8727003e187c184836519b214bc06290d305aa3d2c6ef82311f190d96478916d096903168c284b4803f014c19a801f2392007c0618053018a0d940128133002e01c4013822501720204041833503aa22c43958e75028239ac6b888cd119e0d4c468401f86fe014c19a801f0e921b0c6a947519e663cd420c8dae803f014c19a872b0fc20bb4029833506fe007c47188ef0ea253d48988723244923be99e91b507d1238e8f987e10f22014c66c88e30f9307644548a8d06ce3cc46ef8eaf028a1f223f0c053066a1cac8f987e08a7b0d9c34c853d1d111f8618d837f0ac63364ac982f3044a1b3453c47c990fe1f823dacee10d3339cc0a4813d1b1d17d60c587b5031110962cb949a859b429c06782cc87c3164c12d41b9803206e21bfc01f0c610b3607982da84b3420c2fa8072803f014c19a8625003d08664b18fc4803f007c4b284b4803f007c10c805320ea12d4941805992c64c1200fc053066a1cac10c947d00a60cd416685c30cde25641f0820d0e4e39a412c91ed05ce04cc212801f050a0164a40852f05b60dfc05e91a6884b49c48fc8a1487c30b3433785c307c20824495812887c3014c16a82cd12b20864a3e92e319b22132166c219059a083433e95932a862aaa166c2190bd60864029947d066a0f8416a93692a861a843918cd9109a014c1b381f329e2089c72189212af214bc34c89d88433014c19a86250432014c19a87270599086602983350e56014c19a8625084a084410487c90f22014c10c88e3aa1e0d9c4824219884a084410482ed00a60cd410c85c30e464eca10cc6a100a6109410882090f9208641b388e28f933f042764425884a014c19a81e30f9218941b382d5211e543c47789058902497c869957f1dca3a241fc810f0a923aca477c6a106ce08644548f8f1e9a08c46f148e3915233647da47c98f9213c21bfc05318a60a141bf82b3047626b44d8897b135d14be73a852f1cd62adc0de947291c348d40df81bd18611f864f08a1113ee279c3f089b29193069436a48c389321aa245ac59307010e3e7ae848d1ec50a0e8eb90b705050d660e18358812f53541c7905b06c2025a2e3c67d0b8e081c2f648a58b223ea23dac1a3214d168e38985a287931ed4a8442eb85d60f22442c67b0b8612ba432c23b1f9d1f5e34087b70f7d1ef602580308f6f170c3e1477d8cca49ec9d147338df24fb2397ccf90b063492383c731164d1b7e10293b2812f025c06a44db8df2136a2d1c2eb291d0c8619085a3071e4b7c0be82828dbb34ac2c18cfe8dab51ec1c04691a8f61c1c1fe41f18df216240f8462d825a4be22efd14107da13b2066c1e90199136e26d86dd0dbe23bc2ef4531999e0f0467f44ff953a18b45ad44d9910a4f221fec58f07f903a60fc80e888a347643e1822929c23fd40d792cc87fb131c1c043e58a621eda1efcb750b062d921e4c4d125790ee6042808105050ed6a3292df06450e3633c88b524121adc826864d128e005217fc2ff28ae0272187d3cd07dd0bfe05081730ce2027438b94ce82372674a30824525f90286050852b23e6055c050c0a10e9a014c04e811b0b2e569c90493e124261c644468851056e07fc79e8ccb0cce131c9ae42b78e9a459208dc0a10e9a027408d82358b26482208dc0a1072a01840ff894d0236) (ReplayFast.packedGroup 6 0x3d5414880f11b7e013c0758e45006601e407a8f1701ae052c7ae848f06763d8420d8fb90ece43a43bc8f59032a063c0c88f631dfa3b246a78103017245f4a3d871306320c24912433b82963d7424780f71eaa0a440788dbf009e03ac722807901ea3c5c06b843307120f7c3bd877306750f7e07a8f17032a3fd47b1438981ea3c5c1c4819503223d8c1ebc5091d910e260a58f5d091e03dc7aa829101e236fc02780eb1c8a01e406b877b0ee610cc07880eb1c8a03d478b80f70677353c172c5eb00960b94a828253235e3a72172c3ed08ba441474e414b81ee3d5414880f101d6391403c80f51e2e030405c8421074a4a9c80984f30296108c28685011ec63b246ff849124ba353c07c81ef0f79052e95384f3084203dc7aa829101e236fc0758e4500f203d478b8f6102960cec8a48ec905ca122c7af85731dfa24dc74e42e589e60e9405c925d1a9e03e417287bc867703c46df80f51e2e3d8427980f71eaa0a4402780eb1c8a01e406b8f630b5e12440ca93ce86433c5c6df81f9828a3a720e8ca2b038626da04bc3d70642025c0e8823d06760ae44bd41d187be0cec17b81d1071205cc72f8a0703f24f2c39743df86420cec04b838907ae0afc4bd823d2b210f5e0e895948713397c19d81d1012e281c1c483212b2a562c4b987b70fce1a043af91f124b20ed63128e0687130cec72f81d1012e11541da90f9064256541c489730fca214c96343b58642496419d8e5f03a2025c39e9595057e0d4c3b2897286770cec4bf43899a42160c67a433b9342074419d95952b220e24190433b940e074472f867106750e2604b82b9140e397c12981d105aa18e411e83890e9e47dc92c80970286562a1c4c70d05c60cbc65a8f7286774e6ca674321983e160c60741d19cbe53440e8420188aa0ce20e8c1d1014208041ad958a84030c8410081d10e2e18ba190c2b7140d08062c0946324b21604a3187d703a2025c458887b111e1c7c996860483a31b740e8820100a618a419980530c4632c44848a07012e094c11f94fb02621cd439b8baf273616ec9638ba914c2213c1708705042e1d5c190833b0b12130c655433b8642257c5408cd08643160c2c2910f15023282100c333273607442c08a07242219ec9e589a5012e014c311820103f20e245da832105930af41018fb68403281c029862314c21604908867b12122a649e589a5012e1ce439e823d0402253c5db85bd05c21a843df8edf25ae0cea100c09702861604908867b2b15074650380970b022594908853f134a4f2c33d89c904022174029939b0c460744a92884f10b632ec16443899a2a160c67443219a3a160c67842c9980e160c60b42019812160c60c41f999ee160c69141d1971e160c5c84143857a054204bc5811cfa050c50388a50402397c1ef809f0cfe0a7c6a9832d012e1bbc37886e9143a07bc1da88d705920b5c8c883d702c634e42e5931c812f1604503820107be397c33f8d531cfa1d3414f84b1012e034c06884a70c6d025e2c08a0704020f7c72f867f114a354c1968e7d02861d3434e829f096207e41c480970e2616a4a1388d725be439a04bce7d0cfe0744a6b809702c2509a0e8c1d1297e4644464832111690e2604f8575031107e62c08e7d028622941ef8e5f0402281c0fc86eb0de613549038e5f07be281c1c4938483f34e1433f8d530e9a39f42bb94150b56509c389891111ae51840fc9233009602fc55c894c8287281c45282011cbe0f7c04f867f0b02115445d88fb1cfa050c02b84991aa6191c1148e050b3e091c02588908b3f19fc0a1845526ee027ca3092f705ae442c2cf46478de21ba42e88647244a267202bc09f11f622ec22a867f0f86413432886ef0de21ba412294e107ae489402b48a58402281c72f83df053e12c4ac580a10db921764f98c04896322944d9892b1cbe08043a58a07128e2b7c4d284b110ba4e6c500485d8d061ce465d885d274d26ce10089af8c46014a452ce5f114a080672f83df0cfe080450394cf1343160489c4965981a160c60e494da72a50a4018420184020f7a45dc16309aa5382100c94d140e397c11b958b040222ec2c18cfc917734a4100ca071cbe160473e82010e721cf4aca82c1117625943208997a77242624b2ca070e721cf42c18ee521321fdc42889650b7a564245dc09f023623ec0ff83b71175080604f940f0e1a37f4171832f040a4894100837492ff2eec2c18bd092cb176c0ff93b08a7f14fc4dc8bfa8a7f160c29f495fa21e28aa4a7cceb0b06345a34ec69d28c2406c46b494d8e92251c2c091dc928f281c8b284fe92572db42c18b5c89632dbc2c18b5e878b0f142584237846e486a1ebc599221615da11bc237053e08349b842378c4a08da14fc29f0c52014a14fc09f046e19f41068c53133a264c2f6829f07ae014c97e49278e861d04049953d2b0d248631380528d23163c02983cb26ae1a4417394dc922f145c775462d898a18b4ab749099bde014a482c46b096923f606f905891e3567403946019f423e6c27a8f9e8a4f17ac1f4451f8a3e149c2688e98855f1804157926691df125c682410d8dde1bc408648e3837e541a468c05306cd233e0298172919b06d491748b18cca4e8a43ec20d01fd1f3e197801e8f771eec3e747938de61bac3c947e1952e01a21abc15706ad0bee70982fb1c891f2602983348d6f))) (q (q (ReplayFast.packedGroup 6 0x3ec27c84b102ee25c405a811482ef137401d880b101e20148298839078e44a42aa858508c205dc81644b1a25e404489541cd888e1dd474e803b1ec2001405e80db032a05c42d79155039a117425887ad1eb620348958f5d085a1d6a3bacdbf01b211aa3b2c0bd085611bc3adc49b096d142e28584b68eaf02f4840846f1c8a1cf606c80dd1b7e4a5c7aa4583885210b4235cf5f1ec23a746df8035000a02f4249846b096e105403487670eb210d405e8f611eb644ac44f8f5c88d73a7401a800508ba11bc2358e451eb61074034829f0ece05a40b7878b1dfa44bc2c14737883a137450647359d3a00d40028493092a3d7c7ae841b09ea1cbe87b80688de3450c77e43eb874e0faa374ce9d000a13cc286954f1d911b7605e8473010e0e9c1ba926e8dab11ac2ab4075817a01d234ec0791d3a001405e80fb033e4184a3682890f1a385c3b991051e2d182623580bd21390c8674e816f01fa1d9c3b487990ee60c840ae452d9d3a3bf40b78dbf01b23d6c3c38f610926127621f8fc486433a740b780bd033606647b18f59093a23fc928832082273a740b8803b000a02f476480fb0322167c27986090f12044c34e845d220a427c3b8852d10023d842208ebb0d4b3a5c7ae469d9d9218243c4859f1d3a03ec0b8800506d23d6c8948f610882181605e913b0c0918262cf8e9d017a1dd4882845d08be3d6c21b909d0c0b50dca57459f9d3a03ec0b8803b000a44b4a424583a3563b222abc493017a10fc25b448f9d3a05ac07e80051ec2123c8948dbf0a7f12c47ad450b9d3a117423784c9a20a3912253ce9d01fa063c25342b1800a0a941588f5508463d62258c3a7008a10dc8e7448f9d3a123c06f91170f0e3d8c7ad94c31eba106c43f448f831e3a7407e8ec9091e36fc06f905d094f1e740ae448f9d923a7407e800506d23d6c89487850f16544c8458f5d09e63f8a211c0e321f50fee895939d22510f7e3478e4480bb1254215805c807300e47dc4389aa863912198c3691b7d0c867a890891ea90c261b48f5a858f3d941488f54853f456c06c90bc84e70a2406a4123892e3b4a007c7590f160fec007812284bb02f422e845f276e45c48348f5e84af117489d40f58c6a18cc36680f483af13cc27b840b09423d8a0b6c005143102a6aa6855681371b346a74059883613e4019d0f722b5001604d8dbf061210fc0b68f1703f205b478b80051c8a026c6df803301b202f40b4843f0152016425e84b501a6121424a8493093211742cc8f5d1ebe02441cf87711002113431c88bf049a0a7c30440a9887e05a40028e45013636fc01980d9009e01e40b68f170d5a04043668f651eaa0a44054808f0ee21ddc3ad82c706e241ec8c3818d2ad23d8a054c25304ae09747a884c91e71026e8cf8e9d1ec205b478b813d1d923ffc2c9836902da3c5c7b0813d1d923ffc97690c91eb600147228189234a51ec19884f326f6133420a842d11ce3d742b980a91ebd00160b68f1703ae05f40c08e9d0642117404d846f08fe11ec7af8f5b073a00146df868f00da10542168f61241a3d7409e8487297a3b24401877f0eb2484494c83fa800b0c842378f5f08fe11740b68f1703ae05f477e8e9d01fa06040b4813b02923b247b0918304e6041ca5f91911ec63d647aa8489051e0384002432182da3c5c0eb818106420cee89c84b486433a748418dbf02920b9621f8f6083af05b478b80bd05ca075a184cf6102923a72172d0831b7e05b478b81a5118a3b22083c1a5020d09ce0b68f17034a066c7b18107a196142408386d483f3014c0ec416d83f236fc74e814702973d842208073817a01ca07ac5eb1a9d03c6217850b0a02532a06bd47d1eb5030677e8d4b1d9102f606b80f701d603d40788f551c8a3c5c6df80790066013c05e8f6502960c2411880691e7210540b6831928b61ae40608f5d10c20b9413987731ea224141458f5f090e1dea060c0bd1eca03dc0788dbf01d639140a583090d7200cc06b80690632516c07a8f1702da105406080bf0642057c16d85ff254a3d8c7ad84f30a1a481435283991d923d7c31c845f0912113474e881b20c651b2190c3191ec2105428282da8633107420d8f5b02be3d720b6c195032205b47b18ec91ec2107420d8f5b29863d72184c7690ee603c46df80f51e2e03ac72280f71eaa02fc74e817122ee46bc8448f3904a6491c7a8416d832a064c0c88f631eb23b2428495a2829703c407a8320817b03c46df80eb1c8a00cc07a8f1701ae052c0b68861017a07e403440bd82da3d7424780bd1ec603dc7aa829101e236fc02780eb1c8a01e407a8f1701ae1d9c1848779031e3bf20b6c16d1ec202f47b185051fe902f60b68f61029603dc7aa829101e236fc02780eb1c8a01e407a8f1701ae12440ca89610ef61de43b587730f5210fc18c8861017a3a740b891af0572072a05ec0f101ea030405e8dff0a1a455a18ccdbf1e2e07e48ad416d82963d6c07b8f55052203c46df804f01d63914019807901ea3c5c06b841d1f721d9c0b68f63092206543bc416d81ae03c40758e4501ea3c5c0a58f5b1b7e00cc20e8fb906123bf40b687871d390c263b487730ece052c7ad80f71eaa0a440788dbf009e03ac722803300f203d478b80d7063243a43bc8f5903223b24081833b08be0c2219dc09102d2494a18cc48b061315cc7af414b81ee) (ReplayFast.packedGroup 6 0x2968418e44801b011c7af807f03260a7401c8dbf073a3a7426e803f000a41c43bd91bb0f12201c83b87a9078e117422f8e45008246b4052816904a6108c8948f55001a49543f78f508073013c20e80df209200e2051c0751ec23d8c0238f5f1d3a02f40da8497245e3d440518f5b007e13741ce80a91b7e107401c87670ed2200440283c708be3914040916311423d92054ce9d00ea3d840518f5b09ba3d8c0238f5f000a02f40548f652002458c722808308be3a8c07e8efc81533a740518f5b007e3d8c0da80bd092e48bc7a881b7008e3d7c14b80a922ce020c0408efd0306236c72288ad08be229a054c0471ebe3d4431d8f5b017a3d5422190931e7248843e5881f22fe04aa051c3311ec606d405e8497245e3d4403a8f61008e3d7c03f8e9d000a037c051841b06323d747b292a729860a5c279941d1d91028e06f8e9d006a3d8c0da80bd092e48bc7a880751ec23ee43b48773014639140b8808f2112094c7aa82a32585028e3b490530ece1f0474e8035036a02f424b922f1ea2011c7af8005010241d4aa1916304a605a47b287ef001a044203ac0751ec610fc0238f5f01463d74243805500fe3a7405e8497096e12f422e80a910c2030436686b91eaa3d94071829101621dea054cf63092e10fc05e8f0b096d01d67b1843f1d3a001405e80a900ea36fc01a80df00d21da43b98497096e117423d84c880eb02a421f8074815310fc05480ad81b6037c4dd8e448153125c0238f5f01463d74243839f087e02a405687ab0f1a3a7402a807f000a02f4060877b0512063c76480fb0242044c04080d511de06bc7ac8efd06aa421a089c0bd0152125c0028e9d1eb600fc0238f5f01463d74243839f087e02b43b480691b7e015403f80c10ef60a240c781131c89063e0d9891c8183063c0c880c081631dcc88283de815b20640238f5f017a125c25b845d089502a60518f5d008e3d7c74e84f30a1253140588ec8814702f428284a1085212dc25e840b243a164485d80878c3e1582023c047010e10a405495231ec5021e0568e4501463c5c74e8171010e3d6c01f8047000a155c22e919f1b7e218414f40a981463c5c2498047017a10a405486e90f1a1dcc28541999b7e05de20a868e82bb001445740ad88de02b208ac6491fad02c68089484815b155c02340a3808e028c722849308de1272051c047233e028c279808900f2011c74e8005017a36fc06c80ad02de3bf4058849b075a14142868e171ec63b2414480fb033e418424890231ec902c66df84f3010e3d6c0238e9d000a3d7443087e10ece1d643c5915d016a0e3ca3683d6815b36fc06c8e9d010e3d6c01f8047000a02b4430829f087e0972056c0a31d3a021c7ad803f008e42bc282845d1ec602448d886e88147021c023919f0146105480188608147011c0438e9d01463bf40b7919f1b7e3d6c01f8005053e117429640a380f2011c74e800501463b2407d85731ec6067c833828901523d741c784fb0e7a4182054c047088e400c3ab8582814f474c27d879510224572051c103259d021e36a8047822a39140438041014e011c7ad8473084e0faa023c0a302d202c477e80471ec6066c74e80fd1ec2001489491470f09028e08a8e45010e010405e80a2814f04547228087008202f405380a388de028a053c0471ec63d847ae8e9d01623bf407e81151c8a00140b483fb0dba3d6a043c0471ec604547228f61088e02f46df846b01c2037c7aa8f17092611bc3b282771eba106c04381810d8e12ea043c4f51d3a0014aa188d51eb61374054912a808f0454722846f1d3a02c477e80fd022a39147b08005017a05dc7ad8047014e02940b48dbf22521e1c3c280ad228d011e74e81771eb600fc0588efd01fa01ec08a8e451ec202f41298087003a0104023938f1b7e3ce431c804f083a21fc78b85f7051209147a881e504821f143aa839b0eca3d72043c1771eb615c474e80b11dfa03f408a8e451ec2001405e80a302d244a43c2879903463c5c0c0808721a20ecc0ae819703323b247ac831f1d31068e74e8f6101623bf407e800522521e2425340878ce618e40b485711dfa021c05e818528d217dc0d482451ea2090c7ac9163070a193c1d0838125a60d9a0bbc1150dba3912058c1151c8a111c05e849308de15cc7b1856f016205a48d680a3257636fc235801d01c2037c22d8f551e2e19cc8c881da816315d408a8e450ae63d8c2378f61016251340d191ad2a863c5c6df889b1eb502c62b791f3017a045472285731ec611bc2498f61088e3a7483480b1235a4aecaa193291b7e11ac7ad88d501c2137456c8f5523ba498a058c1151c8a15cc7b1846f09263d84043844702fa482c78b81950162116c0bb8dbf01be11aa0bbc63905120104052803104a609140f0904d1ea2090461782b0816316bc74e800507320e9c1d68f5b1eba137420b84f50161045608a8f17039a3d8c23081151e2e3a740b880fd031e129c3c4848f0f561e6c0ae41159ec2021c00281151b7e05dc7ae841b22b612c41908efc8963045422387750ae63d8a0bbc447022a1dd47b18dbf1ec205dc230c5731df905de06c8e9d02de1e1c3048f5a822b0454039c42d00e5045629f8f5d1ec2110c0378ec9082e0452037cf611d3a001405e81a500de006402281311eb6479481341159eba0e6c74e84dd036e00ec0028d571ab2)) (q (ReplayFast.packedGroup 6 0x2c7ad80471ebe001402884a90d1e391422f8a1a80a3002c02380bd096e19dc2cc868f0905008e0238f5f00fe002c7ad80030912065401d8f61007236fc74e84dd0b5e001405188350046105402f855480473d8405188351d3a011c7af800300163d6c0288efd00fe12240ca803b007236fc26e85af073a001405e8023014a16842aa883d082e20647ae80a984ae112a052c59b008e13cc27a8f5d227a0ebca0640a3808e3d7c03f800b1eb6000c2448195007600e46df839d017a1d6440081df2256112c2d08f5d08ba017c89d405181fa05ac54590cf223d00ee00180bd007613cc0288dbf00be1a9403ac00309ea052a02fc42d08823d7427a8f6080a300ec001805108563d7427a82e480a3017c01d84f30016011c05e805110c2125420880110bfe426c3018f6501ca24cc14e82971eb24f6c7a840518016017c052803b09e63d6c00180bd00a23d7424a913d096e45ac2b14051800a3a7401f80af00d21d9c14480471ebe122471e82610bde3b240288f5500ea1b0446140759eca1a2c0088c9c807702bc74e800b1eb600fc0238f5f000a00ec76480751b7e028c05280a91eba218439740a9851202f424a850d227a104401491811eb217fc14e8f64814b36fc7ad8003000a3d842d7841d1421028e74e800b1eb600fc0238f5f00061224002841500d21d9c3b68759107245747ae84291ec216bc9144075808e3d7c0058f5b073a000c74e800500ea105421684411eba247c7b0407580763b24001859b008e3a7403a80f901fa3bf40d591ab284604c203ac03b1d9201447aa80751ea20a5c7388f6480eb00ec76480511eaa0a240058f5b00063a7400280851ce23d9414e8f59036221cc7ae807507f64a5c7b040759d3a05a40b890731c89014605e828f05160a447ac8f511eca021488c403b80163d6c74e8003290a00ec6df859f1c8a1a3c74e80fb008e3d7c2448005082a10b40538f5c8077403c3b680af1d3a002c7ad803f000a02f402f806910c2105424a84bd00231b3435c82c68017000c0ca8e9d000a002c03a8ec90076521483187ad00220a2405780508023000c03a8ec900763a7407d8011082a011c7af8489032a01fc002906124ba037c7aa8e791b7d00ee27984fb007501d600583691b7e01d477e8083035602940518f60814b037c02780471ebe000c244819500fe001405e85af0e6a09cc47e40a380220da46df80751dfa037c0278415008e3d7c0018489032a06dc03f80811eba02941fc80a30ef61e0440c88411d76117425a86ad0d721a4c7b240a586d201d477e81b70146011c7af83691b7e037c02780030912065403f878310861692051c1030356020c05e828901aa12647b28291053a0a5c7aa8f591ea21b34929903712e9020628692a680eb36fc06f8e9d009e002c0238f5f000612240ca807f000a447c3cf8799016e1ea4144805183960dc415a90ab1ea900ee9538f5c8023014477e8083007606ac19880471ebe000c2448e9d000a02f4027803501be01a43b387591002004414480d5093212547b28f5d073e53f4346844e8077000c74e80051d920da46df803501be01a43b3878b04c200ea028ce9d10fe0cc201dd4851eba003627992a680173a740b481710711000e0238f5f1d3a3d8c03a8f610006121c2458f5d1eca003401d8dbf006a3ee43b3878b00163d6c2109149074a3b240eb948480173d8c03a80471ebe000c2438f5d09163d940068f611d3a00ec6df80351f721db43d78769100a1d9c3e080b5090a02f426e839d078e117422f84491c8a21fc0408efd035e4b3406a800b1ea20ac47aa816924424ca479c403b9ec601d40238f5f0006121c7ae848b1eca10b41b48f5b0046146416d40239d3a3d8426e80471ebe001476480fb0d1e0304722400d9ec202f420a83191b7e3a54952400380063d9403a8f61001a0c646df830900063d9403a8f61001a0c646df84151ec6105c7ae817705b6391427985190b3e3b22006c0031eca028c7ac819300ea3d847b180471ebe01fc74e80bd004636fc01a80df1f7204443b4876d051e0a543b987af1eaa4b3400681af1c8a3bf4136816b0f0e41d47ad402380063d940518f591ec602f4054802300760a3c14a8f55024e4b32011c0751ec601547ae80511d9214647b08e9d298610b489e8f5b004613744a2403b80063d940518f590326011c7af807f0ef61dcc3bc87a9014a00360c98e9d000a05c48d784230396094c7aa837122e9000e0518f59032601d47b080471ebe01fc74e829d00063d6c0068e450076036c06b83310223013c08840d79d3a0034722817101b6000c7ad80a31eb20a740c980751ec23d8c0238f5f00fe105406b8dbf009e106c8388f5d20ba452476440d7882a000c06b400d80063d6c03a8f61001a066405e841b1eba11ec84e400d81463d6414e819300ea3d840238f5f00fe3a740068dbf009e00d406f8111a0923ee2006c0031eb63d8c05e849708f610dc25b400381463d6414e819300ea3d840238f5f00fe3a7400283b709ba00e46df800d000601547ae80c11c8a05dc088845d235a4bb421689448223011c7af839d1d3a00fc1e388031002112a060c45f1d4500360238f5f00fe01d47b080a31eb2064c14e80391b7e3a7400681771c8a036c22f80b1aa8a1dea006c0471ebe01fc03a8f6101463d640c9829d007236fc00680a981b6) (q (ReplayFast.packedGroup 6 0x1724203409b80960532048c749223a412c00f82f8810f198c3af882510aa24041de85b90f61020638d888d11261f343af886d061647c203ad521268501ce530803c80df1cac6e5406d88ba2352034d4d10141017e19a942c80b316141d44055821e06f45b9404f809e4b74779405180a63182027c9c3157a152456c40498b8a17b2023c0ff193d010621d8dd0807f31cc69581c315f900f610b8002804319843328b7b0cc61984660866119de00f4330803f14a21ce438f888d10561964330809f131a34cca0788fb076e015c01086471a1a08a490d85a9287100fe3308cda807b198401f803d19dd00fe3308a50807b1ce42a5803f0e3e223441584e10db200f201fc661007d00f62a58719111a20ac3308739007a0edc271803f821e2bca01ec4c10a961c6444a88490cc21ab439c803d021e2b2c46f8ae2807b1c64330803d0cb2198457788951092238c68a403d912a212444687a50e721ceca7088fb11be0554044817b15c500ee5ee8bd90d062f6a01ad4ad1bb100ce530800280471e4412c40138d060b0443b4011a34a39bc9d78578801f529c6d0400d9d8e36dc09f8f12801715148694005818606bc08680308007000c215800a8007003c6df800b008e3d7c03f8e9d000a02f40068f5b000613cc0098f63091205b420e8f610a1a125476484bd01f6067c00886cd20c203847aa4013800600347ad800f1b7e002c74e80050a0a14447b084ed0e6d000e0b6800b0026102c1d78411001a3d6c0078dbf00063c5c05e841d1ec242bc25e9275010d004e24a800a801b002c006800b017a44ec05e800b254e12540018f1708ba008c764808100264a7425e800f0135008e05e800b0046391424a80471ebe057c7b2848b006600fc7b14033801e36fc06c8e9d006a00140cf869d28da3bf43c6816f2a81008e23d913a80273bec7e2400f80e6002e0018f171eba002c007919f088601ba007c01302d2000c78b800b034a3d7474e8dbf006a003c20a841b10c23d8483d810106e23d9401180331c8a00ec22e847708f202440838189297e1dc47b191a51eb21fac17b835c8077004c6df800f10c23d7420d8f61082a346436186cd0d9246642938d4e8067060423d91391a31008e07080d91eaa3914366847b0969003e74e8035002605a400780471ebe3d741cf80031e2e0014019891b1c8a414c0be86f08027002c00980030a0e3c5a009c0031e2e02f400581a529a20752007c4f300063c5c005908d259d002e7ae8ec9001e002c27c814a8017002c0238f5f1eba004c3c688191d75004e0238f5f1eba3b240058023298a10541cf8487001e3a7407d805500fe001405e812523a6422ca9f82f71ec63bf47ac91031e7200f4009844d10361d540f290971ea1004e05e808322c6011c00940239d3a03ec0238f5f073e121c00280bd1016203c40c900f089a04948e9908b2a7e0bdc7b18efd1eb2020c8b18013a12e22fa007cec91eba011c7af8e9d000a36fc01a800f0026008ca624013801e00ec74e8dbf006a002c76480fb008e3d7c7ae839f090e01540018f1700fe001420a841b1ec204047b2803f1ec6067c8e980130f1a1e540f08819102211342008639117e1a3483080e101b23d54722826d049500fe0018f17017a50dc778911a801f3b247ae84f309f6003c7b1403b9d3a36fc76480fb008e3d7c7ae848700063c5c002803b1eb5003e00181c11e2d002e74e8ec901f6011c7af8f5d090e000c78b800508ba002c7ad845f1c8a003c6df803b90c2029c7b181a9024600fc8ae8023901e2044807876f288251b2007ce9d01f6011c7af848700063c5c0028041235a424403681691dfa3d840cb841709f244a4007878480173b2422e8f5d017a002c72280231b7e10dca1b8f63033e00ec06e8fe51ea900ee0018f17004636fc41d8f6109f210dc74e80fb008e3d7c243805500fe001405e946d20c2418c7f280111eaa12e44b084991ec9008e0238f5f000a008c02c8f608047036474e80fb008e3d7c243807f000a02f421984b5286e18147b1819f00224182005cec908ba011c7af8f5d090e000c78b8e9d000a550c0be81811dfa065c0058f5506d236fc01a80e100463d84219833a8047106c27c8069001e1d9a005d543009243bc8b44003800606540238f5f1d3a00140058f5b007e00ec011804f082a11042148dbf1eba037c034876b0d6d013e02784d7004600ec0238f5f00163d6c1ce8e9d007e000c2448195000a028c722805f1eba02b435b8051101a1dac40c844b077601a4a6280751b7d017e0238f5f091202f402f86e90f1a206405440a3873a117c88293d90895017e89e801d092a028c89d847d00bd028e23f838323f5017e3a384bd0e921582028c03b008e3d7c0018489032a01fc02a80ad0ef5013e011803b008e3d7c0058f5b073a3a7401f80030912065403f80bd009e12d425e845d092a3d7402a80ad20e21dec4038773078e441443092af1c89013e011803b1d3a002c7ad803f008e3d7c0018489032a01fc00280510196017c72280a3014a36fc02790710ed6418c0348861092a1ba40438410814b017c1ef40a381be26ea02fc03b00163d6c0238f5f000612240ca807f1d3a036c0b8845f02ba02c2028c023036e017c02892af1ab9017e0b4803b1d3a002c7ad803f008e3d7c0018489032a01fc0028dbf009e037c08b907080a3) (ReplayFast.packedGroup 6 0x1ffc2f081ff01ba31749928bc881bb1c5c050852102ba021c04e859701ba51a20aec0f90cce032c050809d010e017c0ae8b3116162d0c38183bd0e364a3c4498b6d0ebe0e345b882c10d65057607c80cb0142021c02f858502ba2c0c57f849e82bb1c0c04e8b4b0b0a199c2cb83bd0a9a1c6c0a9c88d112a208c4248469285602247bb40f981960bfc5ac809d010e028426385970e2e011402f82a681bb0e343a7408785fe021c65b82ff010e339402f93d1012e175433380dd0d3d021e07c8fa500be0bfc63d80f9077e0ca437085430e3e223442885dd03fe021c44b87ff012e413c3f1865705fe032c5ac8bad264a300207cc08700be0bfc07c8c75174a054c3a98bf882a7153417f8ba51f8e225c3ff8521194a054c653816b17f1054e7758a5517f103e607c805f0baa1a7a07cc087012e03e424f4087812e017c17f85210142032c38b8c3702a6057461d8b2d172e30b433387f10ce61c0c9478719189a22344498823010e118c73f8c5082bb0bfc0508fa5188d054e02f80a10e2e30dc04b82ff187a284c6728667209d017e0a9815d00be02720a9c09d02a6017e050871700bd05ae1a288e882a7054c07c809705fe1bdc909871b111a20ac0b783e502d61cc49818bad195232b473084c30bad05ae17f8c0081f30bfc1a2817501f1054e0a9816b02da05c45e88fa5177505c60b8834502eb303c7d28c1e82e31c0c04b816f8cce05bca8c90a082df025c33383c10c7905b69ab809c82d702749ab815d82a602840ae8c6282a7028417f8c4705fe054c5d68cc5265a222c3ec94a91801054e17f80cb16b21c5c05086210e9e14843398d53013903e61a28c008197032c0b582ff02a603e433482e304064ccc57a871129a22ac4a7b85b90c2627120b5c66904a6263c065c15301960edc0b5888d10a222ca0b5c71f0a5640cc52040cb8196054a0afc33505f1054e0af94d12896054a0afc0a105fe054c1a58c630142311c0aecfa518a9054e04b86690bb103e61018169013a094c2ea80f929a2054a07cc09d069e19a445b8587240e057444688970ffe03e4631415d8e361b5c63186131499054e1a78669013a22dc04b93332a0a054c38d86fd1d9d054e2c380970cd2223444b88510ffe176c2dc80f902a6317207cc0f92161054e9a4882880db01b40ff81530cce057c0ae834f10dd05760a98aed00da07fc333858502b9057e0a98a7b0cce01b40ff858d02bb27bc45b415396f601b40ff8d1b18ce2bcc0e182b921624f74134414d86c21aea04acea71daa04ec6e54045802e00142628045012a163c9134095866a5282022c005066a25a406540178b2e02f400b8189013e011426280170b2e062404f80bd223a001419a948921fe05340a990bb1ef20bc2022c0b90969005e05e8053000a02f400b80950089037e2fa80de808b165c0a680450cfe027c90d85f52916202446b414d8b2e40d405e890d293901160028597206a0cd42628ecb017a0fb40a99347008a17d40ce8d4e812b165c81a817327220cd42628ecb076e46948b583d31526025410c818a812b02240be868f1b7628945278a4b0b0a1be440b88f6802f165c81a84c51d9602f4a34874f1c0e053400b801d074e02541be4017898a3b2c05e801707d90536900921a81d3347c10b8bcc817b10d45f54005a4fe053417180e9000a2fac38984c503de156456e8e1d025a40a491240b98e9a412a002c0e9000a02f43194005a4fe082c17189150e2613140ae80b9000a04b4195867f0b2a168c3fc802509de2a0c0d6867f08f60a0a05cc15d0cfe165426282e324461c4c93f81ef293e401c05c8f530771057626282e3244603a41f694f2800b163c26284ef0e2649fc26281ef01d24d1c02982e3122a488c1f68ff924fe13149a3821f017a0b8c178874f062a183400293be82a74a6c765414f8b9a4632074c2e323d902f6074867d029e156c17184c5122a380c2f389cb017903a681a814f0ab60b8c0a68713098a1d142ca8597122a402c07482e90c4614f42ef40e98ba62ad400d80e8829f156c69787432075025635e84b4802f005c339919901324d2449380950b4d05363398713098a0b8c10d945103d617442e794d1029a255c09682eb000a15cc0a7832b2182475c328414fa4e6182c328414d898a51442e782e303d6086c339871329a20534012812d23d618b42ac840d12ce034493991d706550536262945105c6086c33987130146246404289430d820e820a5c5bb02a504fe38784ce825f07cc96282808257049c09794f5226204aa093c4c5280a14940828126825704ac4b7412789a200b400c812723c904be26291e50a4a4c9c291412b80320074a1d812e8233291c08c8dc4824f1bd42f185de824b420c835828682470ab49628390824318dc31986971399040e4d889ad1382040c4df4117993a0af49d44113841a0bba088c3f52ae5043639883452019041e1a690e124ed040e1609178820336bc792822f1e3103f60e889fa81f7390421240f9869619a43e681751d01038616080a88027196400940df840a0a1a06ec547209d036e33d88ea81b3064c21140958ce6025206bc5970795029e2c680a6814b0d2c05240d5924a053a061c02706f503068148096817b0f6c3b040b58e62276a058c6fb083d02be21e8552815b198c0e940a98cc61aca053c66b1b65029633282648147))))) (q (q (q (ReplayFast.packedGroup 6 0x2572043c0a30f9a0264000807900fa03fc0ff808728ba23b2043c7cd013201e403e834504be242a003c08701260294055895d00fe19cc04c837100021c5c03b8455040a082c8c2939529c247640d7874f03d23fd422885ab0d36001c13886508157257403f80ab130a11542c894e1244e042417940ab8b2201fc339874700ee02641b8809f00ae1afc08d40a5812621f4000409380fe028c2e18093014a23d43db82290556491a052c1ff0f9a026403c807d28b9028e4c587cd013201e4469890a810f000404380a501561f340ff80a31215029605980008147026403c807d06963a1a043c82301ba25b203fc999014601fc000808703fe2352051c07f000226648de8867111e214c38f89030a5629041db87df014325b42a588c680ff2664000807f00f20284433886b111e209c38d871f13161bfc52089910146257430c899f2186260a051c52b0002187419b89510a8e25b2050c001013201fc03c807d014219644c5863f0dae1c6c44687cd014a21f448540a1933e02844c8861913150286000809900fe01f437f85bf0e3618fc4c5888d0cbe19743d2890b12ba260c11b91bf11c902664a094d11252026400088c70e3a260a04cc9410132028c05040dd80fe01e4333846681430004a6880a11315028e44694d1000221f43f187cd126a000402980ff03fe242c03d807900fa0d1c1a0826705c219ac49184ad122502664a080a3000202844c5800110fa0262059c87d13150266485888d0f9a199405981ff013102ce00080a1015703fc4c540a3a9a2250204cc07900fa098a049c0ff0001021e79e92032379000649a800111ca260c04389a700f601e40bc939b1251021e0438940806f1be49744001934e021c9cd8935000200dc4a0836700f601fc03c807d068a242c4948353067a3c3473187e702fe1f4443480a5133e1d244239209131646f44cc4037800200dc03c807d16022504485809301321fdc3e680a5133e145c6fe409993060ae49c688c6812724d44858941160201ec4948353067a1f8c3fb937c806f00dc2b9807b00fa250449a809306ce24a41a98f06812701ec03e832f1e0900de4c1807d0126026401b80791cb205f479080dd12810266049800101322644059807b00fe01e403e89831602250448589350e620cfc3f387e90fc61f4443487f7014a267c77589990cbe18fc1bb86d10b5a1cfa04cc093006e0264000807900fa242c06f80eb1c9e02ac05140eb928201e403e90b90572392a06fc9350e6200044858941160201ec03c807d02fe40d404b896d01661bec19f87e70fd21f4439f80a50cae0fcc4cf40ab865e393204cc5ef012600dc03c807d29d6260c4bc80ab0132394a055c94102fa02cc055807d1e3603760e488c681674e6c05140aba7360d9a04cc4fb28f63842049c0930131028e4a0893506a624a204cc00101f1024e3258643000200dc055809302c20b64249857501321c24311892d2a05026632581150f8615d49848fd500f254dc124950300561c2c386899f026e53ac4a0890b12f224a468c8723057e0bec07640938c864cba01bc0010126045400080931faa01ec03c80a3049a51d412780bf01a600bc0fd87c724b6131c86c8097132253ac04c80370be2056c70c4099a9063f5403d8f011e1208ac77c4037849e07ec03d807f00f201f47128475006e17b45808098814701ec03c80a3015638aa051c0930c8600047ea807b00f2028c0558e15016638a42d78982816701ec03c872b1c3d02ae2498d3108de03ac31584b68147000403d807901461d2430f862b283226449028e191c5a17c471240a3892634c4982862301b9024e8798093014634c4336864f0b26183a051d0f30002056a049d0f30d7234c2003c07900fe01f472a80d3094a128470689911cca088c72340018b26000403b80070cfe028c88e91a9098e024c1f1816301be00c2051c007046e000403f807d012e028c4a08935131626641a291e08147164c8ee807f00f201f422a88fb2736046c72a81f324920da47238e5d045e35aa04cc98b23c22662003c59323ba00044c18099030e267c4ae8e27000e115c2af40998132164c8ee93ad2b0d02660b08593000207740c540938b26061c95581a907f900060008679265d0006000809f0b2634c45739486800300043a087490156260c0b081630126027c4ae8007127a02cc498409381260264051864d0ca6091c96682ba8167027c03d807d0e620d144cf895d0b0a47043318821104a41f444386d3068102ae00087491a61001e4cc807f00f2430c410886320fa198c03d807d0c7e24d44a086e3282500060be817f013e05a4a3491dd0e8e09f413d8275000e000498c8dfd05e60bd42b986ed28ee1f3a000c07f00fa3dd478e807f00fa3a94000868f028a371a003c27504f601fc03e80070aba51ec6988f751d4a3c7476881390001001e13a827b1a6201fc03e8f751d4a3c747bf8147000301fc03e8ea50156001c00080b31bfa41541b383731ef503e6a3a9593049d03764c8807b00f201f470d8e271faa4ae470c8e2d0be210ac7124087934e1d2c19989af2736048c4c8803d1251017e2ea87170142027402f80870b2e03e4333815d008a131c16983b718fe03742c2854d02a61c7a06ec05f0e2e0284290815d010e027402284c705a603e433383b7251e19cc9b58c1f0e36223444b88510fc6) (ReplayFast.packedGroup 6 0x2bc31386250c3203d406cc62512421ac2061c62b003102de0c9828f01b21ebc025405d8dca19ac02e40298e3e00a4520405d8cca3332014c05d000a028c05b8029010902de02e80050e3e154405b89df0196294205bc02901471c7c38d86ff1a42154452b40298c3a00a2042cd1b00c7032c5ba405d82ae1c7a01cc2170bde1bb437994cd00060b7c382805305ce1f3c45483010fba1cac42f811128090006000803880a30004837404f80021e0a025c001016d011e000877a804f4ef415e82c116790066025802710fa006464a8029009e2904646870105c6326c85293d6804f00640148c8d207a2864029804b1f96225c3ff804f14821c0419793990ad2009c64a80ff0bd251d402382cb11c207645a590b11e3e52945f040479d0a2d243a791c7214100a60278019193649fc0ff8019008e3254027903d14320cbc0298f3d10aa224c64f80290e3e00146444047a07a0cbc00c804700a2170400c89531be9014600c903d065e18cc64f80ff10fa014c00c903d065e2864319804f1d0a0b8c2f28c9f122a37d437b8097127623cc4a593311291013e00c903d14320cbc029804f24fe1e440288c8d00ba18d4319820d04120b2c031931f0ad20764470810080bb014481e927f009e0cbc17187110b92017431b8211041255649d9405d8b9211c2028d27f009e40f419782e30e26014431986370242172434b808503da147430b820b058a0172028c2e3042208242f295590a39013e81e832f24fe0abc0278fd529760482027d03d24fe0abc18b832f041a18cc2fd865507b901360298c3880974e6c00c8c9e805b198437c82c1020d00a65a58c9b0b7a184c61c402781962d2a00ec2031a6d006681e832f003a009c00c846d23ca4dea00cc02700a600a40ec94e9003100a681e8029065e00b4a2984b4805b014c2cc91390c6e17a4a674029809e40f200cc01d00320c6c3a84027a07a0cbc00e88ca804b4f7c179401da4fe40f4197801d0e220e5a00ed03d065e0e5c02582e30bd6454c2f5903d00320074025832f220e084c9f385cd0b2a18dc2978616803b40f42f5801d05c6081401294f52449009617180df065e00142b49140803b012c029802723a2084c2ca867f1ff20ee436789e8803300b4026801d074a49141718053003200941b5922505e5009600e83a500a60b8c922804d005a00a401280a2805300641d2924505c6014c557804b005100661d2913d074a4914171805300320096069879708122b3a00cc3a5283e006401282e3081a17040dc8005025e2372016c01d074a4914171802d288a014428a9450805b1bbc00e83a5248a0b8c029802d039e4ffc02887970c2a170400c94110372177c1978568805b0074026812d0bf20e9492282e300a6031c016404d803a0e940a7802b28fa0e9492282e3009a014428a86f480a3073c0688130809b00ac013801b074a4914171804d29ee0fbc7ee9189065e24442b3404d80a6013402881f90b2e40cc27581cf27fe1e5c3c940518056009c00d83a507de3f746fe83a5004e00ac00d83ef1fba0142026c0ef004e006c1d2924505c6030c206821d064e0cac0268312818700ac013801b074a491417180530f2e0cac19281f5043a0cbc2078a5f122a03fc1f7404d8056009c00d83a5248a0b8c206840b043a527c19383ef065e297c87880fe805b4894014cdfd18c1007602683b1075e00740168029005e0b8c28e85cb2a1d028e02e840c809b44f48c6804d00bb0b8c80486070a2a54ca027c32f00a10136091849500a60dac8c6913d05c60174026804f035a028c061812f0b9a2442061c05307060a0a051c05301460cbc630404f824601740298137009a028c091805d00a60dac188918d063644f417190db05d62a0c018957b018627bc027404d8246017418d804d01e2014c051812305c6125402e913d0272051c86d831b065e082c4f7804f0a0213bc2b5404f86220d44197805323ca0464077804f14be26ac3ae89b081e3014c051812305c6125402e913d231a0c4409c814721b60c6c19787450b0212f430c815b245e0a0c77589ef28de402407884c502a604640778ac3009e4c0c52f415b85c6051c188831b009a033c30c831b00a6082c92389ef1dd651bc9db81538b020cbc7ec856b26f628fc08c8a5f269e4c0a0a3c2f31132060c2cc8fc4827300640d68167026f164c8a2818a80bb0b8c1ec913d231a0b8c89d847d2512134402e412f8a1e170410941238246463489e82e300a644dca99851500b9048e303918c814749148c6913d0146014c9af40a385c647a40518322822b4b04097410998ce563c62a40f9902a4452076c1c321e903ae10b80aa81bf086c7e040dd840a087412381fc816700d490291da80df01bc6e740ab857a42d49b640a5866626bc01940a38a2a1852050c21713c9026611c86348127072467240878cc6078c1db88d9074644d203fc6fb22a101ee9e0923e80f30d1c3be40778696052a003c38b0315000603c807f0002001c446807b0e361bfc4c885c90e0201dc4bc8df501fd01e60438001000e223404c871b0dae01e43c7898a810f242c0008007111a01ec38d87010e3e25e400280a080fb0cd4001407b8002001c446936d1251001e0038087126a1f8c000887d1316214404c807b00fa0d141a086e305be1b6c179821b000201dc0ff82050bba4a147e083b724ea)) (q (ReplayFast.packedGroup 6 0xedc07d813c81af0dc40a7815d0e2e018c022805f0052225442481610b360dc40598cad196e14dc2d9858f159a035c0b190fe82c3058410288d482c300a444a884906e20b8c6568cb7043614dc15d934d10e905760ae805e82bf053c600415d82ba00a4446885103fe534444a8849029e057c0458c47144e152c04b87f5196d057ea688c552b6200a4446815d03fe19140a78ca90e6633920aec14f11a9056e207900321f1054e13c8247117600c20a7c0b305fe12b40318717230a53443a74131895a533a065c0dd060e4eca031c0690196018c58087170dee02cc3838b7500be00a44468895112e1ccc42487ff167a2d640538097109604c432b94cf10b1018e0a780cb14f6053c03185d500da02cc04e8029112e1ffc44a884901962cf4098c7170262029c5b289dd06b1053e065870702ae017c0a7885116020b8c0a984cb2b020bf20a9c0cb0baa1bdc0a94157895a02ca0a9c96b09fe212a0a7c88d0052017a0a3c42f1f3504f602f8029111a214446a91611591022e333808a8273025c85041378776008a097c2f700e634fa038c01900e1046e029811984f20dd2025c4f317ae262466087032a221c6444988950ebe21247f780a9296650ac3428687032a038c025883f0b49015e02b81b72435033643c86b280af34ac11b8d370df231cc0668357012e015c9c88d430cb630a41a29230819b029c08c91f280af265404f89a900ae23ec34083b70d7a3514935811b03fe4ac2008d1850e9e03346898d2b185231cc52f897717be0064053856500210486102959281df0b044cb40ed814e025a06fc481016700640354011895a297c05380110a0607643a7803f230a0b545438f24802302cc6958a4d0022029c014888d1056339468486e715d902ce9cd80118b2200441b381d90c82293405994e91d8604f479840b38c8207641b394e91d25029e1ea8595087e13c2035c12d01fe084407780530e2e008c05389590bd60b7406f861901da1ae4366806b066a076400181c509fa0f1411780b281db4814a3540a7814e037e07684b4814f029c09686190e2e0b2c06f40ed825a0354076812e814f03b409680ff01aa03bc43e8121014d04be43e80ef01fe0486108845305e1029e0298121004604b443e8c550a8e1c64449875f111a208c3e68717025e0b2c053412f81fe07fc077887d00a6008c1e4812f165631143d98080825f19bc2e1887d0b120eec3d387b117dd03b638b87c881bf008c0768053025a21f44f780ff03fe04bc06f93790e3622544248a7b06b22dd2098ccb72b1a2d62097c053025a21f44f780ff03fe037c5b240a7988e315459e8ab10776029a096c05f002d048e26c802282431c0c5cd40178242014c096812f0246165c00b91f3242614ac38d888d0fc62f5c09881b728423082098c18502aa3bdc610412f80a6048c029871702be0482096c05318cd048e0788bd682431c5c0298023145a0cd452889ed00ce15ac6eb4119802e15a208bc625096904462a78022808f1dcc023401f8032007a083c3bf00450406101947881eb027463340f185ee027463382f7013a2bcc5f487032afa4c5485440c380da3302048c1c70b6d01f649f801880ef334c52c404d99b6032c4e8403992d6212a011c01900a630e4011807d0c3e00e403b8c950df22e8c64e82c10cc254a45fb403980720dc42c080972342013203bc0230c3601f201ccc91004601f455f80390c36325201cc1c30072161c742803700ee327201bce510ffe00da03bc61f00f9013603e911d04b628643e794ed06c9008e0118c9680730d3402640238032014c0488c9500ee17bc5d1821701ea0d9c01180388123014c03e862517ee327461c82c1068a03c2011c019258202440198a19004644fc6e08e9f02923daa01cc01900fa030c01c82f281eb0064454407780fa01dc3128c9d009a2d2c15f834b17ee03c68bc80c380322e8a03bc0c3192a013474280771695030e2f780191746085c00c8581012201f401987cf0e8e1ca404b8c91206638ca048c09100fa1d148ee8c9d00a6030c1608c388187024433e807d0e8a477464e8c950df219fc32b804d17ee0d140784091820e19b43a2807d278a04040298c950df24e6432b8e85018622a41b38117110e044442a809101ea046415c8b3f2aa62d1a08ccb2918564fdc61a409180fa030c3a28053206a024450c87cf11c20764793411780fa030c5598091012d04460808c950df2014c9cc86571d0a3f7c39f8b29186a1f4c5f041078202014c64a86f92732195c03e8e85193a0b5408b801911520d9c25a8f810ce2041c04b8fdf165230d40a18be0820f1f3c3958efa82031d1403e93650cf612d207acb4105723152078ce8518f61b2c648407d80fa014c61c834517ed03be029801902e501f600c8c9f119e01f464f80190d3d0206458830b1d8101f664f8053003221f407f81ff01022ca45ca870300fa32744e3936d0d022234a5d87cd07c101f600c805301022e5430c89591866085c03e4081993e03fc0ff887d0032020464e82cb0c32037c5a5408181fe07fc43e801916962e8c381808081db151c64040dfa6f20ae4077932d01be225c54480ed17a103be64b8d2115ea153498d40dfa76a42cc99640d992c64422057c20d0c4e1894490867d015e272c06d8019066a044a057c6270032189449083350cfa186431389d701b2) (q (ReplayFast.packedGroup 6 0x4d3444187310e5a3542028c04d00d2012c43e805c809b003ca6880450096013443e8ac5001e00a444a8849137a014466d85b71a35014638b800508710136025804d0186189c059404d801e0cb481e800e8097055c022804b10fa02cc0538050809702cc0538097001e00a444a8849002a001c25788850dde013446f8084807b00f45bf82c1166900f615c82bd18d1008615c8b98802f085c85a932c801f01a407f81ff002a21f4059800f15ea29ec54482170156189c57d400f80d203fc0ff887d000e02cc00a800f162a028c1a7888d11261f343af80810c4e2f72007c06901fe07fc00a800712b221f405986f7001e277c5268a57042e028c055888d14ba00f42568a26801f01a407f81ff10fa02cc38b801706ae008410b800f16ea02ac3138d28801f00549bc800f0e3100f622e89811c1202346a64021802a33d40258d20802f0054003895910fa03fc2e180b30e2e37e431380a70146224c3af8017007a34f45c080ad1989005e17691112835005602d80210182011400a80170c4209fc03280c1008a005400b806326ae336c060802100b6011400a80170c420382031c05b11aa016c01080150182001c02280ed008a278c48b80f100da2eaa02dc0210182011400a8017000e1c5c053805b00ee55d4449875f08aa039434090f900d5016e01080c1008a005400b80a7009a001c33880210e1e03040228015002e101470586810c4255d4449875f00d500860608045002a005c003805b014e025c0108bd71a3633bc9b68543112a21242d8859b1be501862e485f2804303040228007002a005c310805b014e1c5c03b957511261d7c69a802100e9016e0608045000e005400b80630c4201840658ee700b61c6c4468205008a34d42cd86f718424d2c96c820b106e0aec579405b808a030400a8ee7008a343468d934b00b5032e003806300c203040228015002e02f404b80cb0b362f5c68d87032a2212fa065c5c90e1e133437a81ef080a228c670852908b204144be4063800e228c0608045002a005c2e4806304520c1c0a980e680c7030400a80452afa001c03186810d2e011469a8c2118ce4b641a2861080c7030400a80070ce6032c37e80452afa005c38b86210e36225c3ff80630e9e354a065c0070b92005445c81f30182011400b842b0c2d018e02280f101ea2fa484c8bd4802b0b8c00a80c100c6032c06b804501db3404070c04519822dec86e8d3481bb011413f8029111a1bdc154884a8187011406140d78c4202ca065c0070196035634b93428197030402280150052224c3af80070b921f0c340806b96f622c469a4015800e01ac2e487110dea135445180dd002a2242035c0071146172438886f5019602ca031c0070b92244200ac20b11a9001e00a800700c601ac07f83db00be082406a830c80c7001c03180c18c3a02ca031c015012e51bc07080c101ae018c5be80ec8183038400a800710fa4de4031811b170a03045c4411ba8de4de404b811b184a0d1c5c190a082374de404b865f018227f41a38c2681c3005400380e10c4e01aa076d4ff13f90386a3780970dee028c44680e1109621f41e740e190fa2d52060c0e107990056a68800701fe17a40b9800710fa00542c0859126ce2c040604015800e21f405981730052223437b80ed002a029c256809728de27bc5c1884a802b03b400380ff0412017c43e80b3002a27bc43e817326ce0306014888d0dee51bc425401581820052076c0ed000e037c43e83b5012e51bc0b98029111a1bdc5aa8b01109503b605987170261038634189c681af21f4003c00700d301a40228d1b15e629440df85510e3e225442480451a3602cc053942b198101a602280519a3633bc5798a510097150c38f800f912a2124471400781c2011403480d71a6634d40768c21008a2f5c9b68d1b13122634059841506e205a43488cef012e150c0038cc1001e0162003c593013e2654003811a801f150c0228bd70e064db444587d9042a0b8444a88491066224c3af8a651982012c0548fef29663434161811d023e003c02891fc81db534407040d7808a30840228b7b068e2ddc059804525de035c98180ed2695038603480e10166029c0228d3318ce34d466d8aa081c301a40b9802911261d7c0228cc118ce038469a40fb808a346a034c0690cf21b246a940d7808a14ac520903319b501a605980d700d202cc02292ef01f6025c3b180451062308207dc4c7052501a605980450052223407d94d1014e542c03440fb81f600a4446804525de1bdc04b884b29a2542a07dc0b301af12b456140b9808a346c04ec045039242c45bd4069808a4bbc37b8ac32696212a031c4ad00d5005604b83db0029017e10880fe808b0574263805f02ba01143338029111a2144059806329a2053c46a81ff0bb616e490a82e326ba160437a88b70e221672031c59726ba569a022c069008a19840a780630172027446a802903fe223442885db1e7a16e406b8cc312b61c44171821b0dbd035e0318673008a19840a780b911aa07fc54788b70b021ab43a387170e9d02e602f82e302ba165c03180450d5a053c38b80b919961d3ca3440b980524f544464045808a05740a7806301ae03ec05c8c4681f701140a780691889035e04e814f0faa01160af83450e620dc40a7815d0e2e018c02280d702e600a44468851199632b432d8903288e) (ReplayFast.packedGroup 6 0x761c581e68023004402d8049003a011c02e800f010245343fb82c101450076015801d001e012402c805d00a202041a285890df64b9a00ec051002200ac00e803f00ae00c431740578032187404e8057008a050c00a403f802219c4a6740318cf6533a015c01100b50076028805d012e0d9c0358011001e0cd46ad80772a4d0046028801d015e027402480110df6007404b80810cf2003c015803f00d603ac44e907d00ba3f7c15983b900b2164400b845512aa3bdc102820b006100fe008803f003100ae008802b020e00fe25680588057011404b80eb2675004600e801100560114040800f078201741a2848d00fe21543f48eff01223bac11d803f1f7a005a01fc621003100ae02e801d015e02742c486fb010219e4007834515a207fc4aa927f002d007600a801d00ca017404b800f0092012c37d80ec803b007406a8015012e017400e8085012200ac04e8081029500ae0248015012e19dc007862700564dec3fb80b1076e017a015ce070c4e00fc8584025847a01ea00ec01d002a011c02486fb00ba0ae4007805102b2012a00ec08500b200540248589076a027400e808f0092003c1ab84da801f0094007866b0029003e0078058804b003c034805900b6199c008c0af0139003e0388025014e003c04e865b008a015c0084025801e02743348014801f01c403e800f015e00ac0578025008900ae2e1802a80fb08dc1da80e0801f003c022865f00e202bc00a407180d2016a02fc45523b6170c32982ab248e17b2007c06900b6189c2b08c7d001e0eac0ad801900a61864035895906ce02447b58fb1042e034402f400f815e556432b800e80d3198c02c86570d5a01a4330809d0cb20114038800f846e01f4007402b899a00aa038c6ad01c1003e10685c3041e036c511800f06fe21c4287807080fb170c2e38207048e01f2018c15501ce15f426a8030817b23e4a0140258cbe0052002c025017a0014029836700d6026419a831b00ce3742063cf271ba20514755407d850a11cc32940258ab63bec05e80250c3e12d2012c55b1df64794012870b000a04aa012c70b0ab60014314861b23ca049c7f483e707a617ac0639294800b01f43898005098a0b8c00c802517d503b6998809881d70d1402e40e789a611642be40e5886a078a071c01d0029038600a866500b500ae22a85910bfa15f42bb802b29f1008e20c802281bf106c01140dd883a008a033c067004503662a4802281af105c01140d187f2008a065c5350045030e2a080228183522c06c40b9868a45e205bc661278d02ce18783e8815b08b46c640ab8096161c023403f80a600fa053c0531112029c02280ab048a02b41b180a7008a18840559273096609140568247125e0b3c33c80b30f4606a40d2812525d615941ff8715109a29e41058165272a2462059c0a7008a12cc0558245015a034449782cf0cf223348c081a7024a4bac51d8098815b24bc25540ab895a0b3c259867905a2545a053c4ad0c720b3c33c84b305a2545c09094650f462b5412840a3a4ee0262003c007025d02760038d3680af001c02b4011800e004200ec007003902660038a5e807f001c01f4091800e34fa047c0070a61021600388128103001c6cd4077800e49aa03ac00726e501b60038eb680d7001ca214069800e261a032c0072721018e00389a280bf001c5e1405d800e31ca02dc0071a8901660038cce80a3001c614404d800e344a025c0071a5501260038cfe808f001c57e4045800e350a01cc007076e0f0469b820d0c3a171c4c98098802f001c5ef4015800e2e2a007c67b07a20122003c01710fa011452880fb009633bc2a18097002a34b499688951092001c3fa8c66800f005400387170e9a18ba003c017000e003c014c6731aa5005e00b804d008a011c1548029001e00540038d2d1a6a2f5c610866d0ea60d1c633932d0e9a0adc44691990071005e0268045008e0aa4014812d002a4de40078665002e07fcad38c21068e04e2026c047008a2dea00bc2bd008e00a400a80451a5a005c5eb4047801e001c38b8e0701fe080400780df008e014438b800f1c0e03fc0ff802916ca00541a38b8f181603ac603404780a2005405188930ebe011c1a3804d015a3002026c00f068e1c5c7038c26808f1c5c0078e071712003c003804d012e1c5c703801501462254424888b0fb2224c3af888d104603fc19c844706e200a49bc816916b22dd45c08b27162a241c4ee83f72966430c02c8fef208208541e180910342023c344804680a3003c00380970e2e381c00a80a311261d7c44687cd01fe07fc014805101021c1c02e89fc80a31c5c0078e07002a00a49bc805d0d4e4282026c717001e0ed43a780070cde354a014c00f009a0ed4007804d000e01442cc8eb50052225c3ff804518ce02e45284039808a1bdc5d7803880a30114a68950b0552012c01488970ffe223437b80971096144c35a80510cd602745994051808a02e461f404da9a20134028804b008a542c5d780dc80a31c5c00780070ce25344a67404d800e01341d5800f2ab21c5c02f8bd323ee0cb43a7404d800e03fc19c9559001e116411f8fdc8097003c38b80b326ae10e2013c0e3016d003e00a8007001e0134034866f0b86012c46a820910fa009c196812929020532013c04d00d221f402580071302003c014888f0dee0b5402889ef004e)))) (q (q (ReplayFast.packedGroup 6 0x41978cfd0c56076451b831b11a2019c7728da8800700740034001800e4e6c00380030022000400b800b06ce0dbc1c38909135e029454c81a71a1e11145ec8a57023e02b4006400b800e000c00589af06cd002e008843f000e005c0018001070e1a8ca00836d20d6069c1af8a568007009400180170042089c003800b09ca02ec94b838725690096003862b0021000e00180210002002c0128a568007005c010822700060044003862b1212002c97e90930081008600386230023001c00b80210c3e014c97e88d10636005c005804100224b2c0014021802e089c00188d100160082000c00b002e17bc113800300022344010c31b00a642ac0204001800e0004484935f0bde00cc00b82270006002c0184001800e17bc00b800b005610fc1c3862b00021aa440a84a509461802000c007087e0e1c01580170bde089c001800b004253ac01f80f9094216ac9688fa31f3e3e74891818d1e4e0a6c2458f99000210c46e8403f800e17bc015843f004253ac01f921f0afe15ec37586c4807f00ac21f80210bde002c01f8f9f1db213dc7d0403f800e005ca758387102a0db420981ad075e15fa010c007070e005c2f782270006002ca5b86a301f20082015c5ef006600aa01cc62b000d00ce00380170c56230a015c02b087e001c00b85ef044e000c005838701f200c621594b6805710ac00b85ef044e000c00589391a1252dc21f800700060e1c1bc85af06da069c79585f11e5d00860018379127213dc76d4017800e0084015801711a100ae1b38021800e034c05f800b00420c6c015800305420044960861f097900ae18d80d3017e002c3f680408043001c3118007001600c406781351db200ac3a58387072602940108391054a3e8c663800b14ae17c40a3402ba91600ac0194031800e00c431180338ada00ca01aca0905822972018c0071212522c1b3802b8016423c0634021800e4a841c3400b800e002c00ec053002f10fc1c34015842e00ea005c009000e002c00a86290635005600390d3001600543148066802b002c00b899b0a76044c49283030029005e003800b0c4a0b54abc80171b95005600381170017001c320800b06360054abf861f003a3a24065802121a6019c6eb8725005609bc17c402b8016434c033831b0c82497c0ec81bf1b4d0086320800b003a3a24065831b21a6158c0338dd6803b002c01080072afa002c0028ee5020e190406180152afe187c18d8dd71ba61c941f4802b132a026c00e402ba1a600ac3204015800e002c18d957d0c8217bc3188749002a001477290d3020e019c6e983e90cee3f6c015d25f03b206fc0878d72802b17bc005950f0029008603390d2801719040108e89000a3b9400580070c4655fc0198217121e29842ae862b00560b5486f837908060dd2015c0070c4655fc530855d1e92516c0218038804313cc32090d30a72001c869802b0c4655fc31582f525820bc437986ed05ce04cc010820b007236ec11082cd000600c4117945b085e00d201cc0070c56188c80c84311ff656741bc40319f0e406404a402185ea243c16a95052af240e401080948057001c31180732afd009e7df92c680430af40104023804e008c6ee80dd1f61008e06b80231bbd009e7d78ddb01be3eb2012c2f1103a09ac8808298803b0b54abe957904063d0400bc2bd21a9005618d801900a6139c86980671ba900466e88f4704623e02007cc55012603f2004d39b000f001c0028438800f003c02486fb0012005404b801d000d003e0088053001e18740078681004a005c02486fb0012005404b80070d5a02440368217297608ec0408051068e009c0ff8a2300b2021c0254027857a08cc3dd8ec0801f009400b8009002a001c04e800f05920242007c00901c6027402486fb000e005415e8097001e0204028834702a201142e488650012038c04e8681012e003c916808f20090076040807900a1002600894d1009200740ff820d013a001c00480590116214443c8857109220bc413884f20fa16240478063002e01441708731001e40141a4804700961abc3598463051a111c245804d0056011431d8593099a15dc2be859b02aa52cc2da834300ea009a015c01d041a02740ff8007001201640458857105e003c025828d009a1ab442888790d5e1a04030862e803b001c008801d06b60274004804900b200ac7f78357117900ae004805900220d6c04e85ef000e012c024858900c6003c04c83571eda211443c94b32856539c35981c703760a4402788430fe61a5453185a4803b002400386ad001e024404b801d013a16ec00b8059011e288405e868100da111c33988c0803b004404887210056007400b402b8022014c00386ad01ca01b200ec01100a6025c00380090d5a012402c83571fde288443c86e11056137c18e80388013002437d80488013014400480470156003c0258837108a02641ab88e2801319fc0088053132a027c00e811901060b5c1dc400780b600240034025a9a20042003c01129a200440298621000e005a004c0490096026402d8009021e0044023802b004a0112015c74d0469009600880a700a20cb400b8015056e381c04e80e3068e003c02c923f004a213c044859320fa19d40c440098022002404c8545008e029c2c983951d6a518c02c8045013a038c86340098022029c0b48015072a016404692bb0011) (ReplayFast.packedGroup 6 0x3dc24b80390976023c90d806c80030014004800d015601a46e68039000a006c004800d00d2012400094f1002a013c1608a5280370014055801100120034034927d0a8a00d46d480190072029c6e64011800a0024006852b009200440328039149a006c055807f29e23704074801d1b9a0b0400f401d8156020c057401b80120164006852b149a002403f87b4802f295c00ac0090142370404080031b79004600680eb1a1214cc526400d8082001401c8005002e370c00680090092004408580a50029004600280171b8600446f3800d009237ac2f88020802b0014003800d00920134000801700ba29e400a805b01ce0f046f24017800a0034004804924e64b149608225055a537c6e48dcf1b7207dc6ef8deb04aa01e401f800f006222e40514011800a001c0068009009200449628225055a373c00d80391bbe036c04f8de5010e19fc08a4011800a00340248011004100560028049001a013c02e806f007a037c6c0810f00bd00466e1800d00120292006c00d001f00e4002400d801a02ac6ef400d801200140038d470092026c03d807900e60b046e7804502164b146f58dc30d06085c5c98bdb068a03940f88581011200dc2cc806c800f010c002c0090636001c3568041000a01cc03b80d900ce0034025800f00f20b0404c80bb008a4b1410680ad002a370a006c0070d5a0034318400f8012001403b806700e60364020831b009601e40078959014a370a007c009000a01e400386ad00ee019c03980d900820c6c35080250d0637aa006c31b00820024002807700e60364033801100c6012c09f808b005e02cc006810f00f900160078051001e27d400382c1068a42643fd875f0152289c00386ad003a18c400789f5068a00240718085000a005c2c58007001e27d41a290990ffa21240618f68803b001c00b804b003a1984035401d801e27d41a280ef000d005e069800f81220c6c0208067002e377a003c09106360024007805d000e026c0498052800f014402e8075000e0c6c004807701160364033802f01ae515c03e810f00823602007c00f008e12d40078063003a4fe406e401d8012003c023809b00e20072007c00f004601540469457019d0156004800f004601e403a8a56804700240118055013601c603a8a5c80ab001c004806b020e0154003806b001201d44f2943f13be1644038407581220c6c049406b81220c6c004807b0129015603b806701b202c403a809d00aa037c03e4023817e19dc06e800a801f01ac00780bf000e002403980c1018a02f406380ed0cce1e82007c09106360024011809b0082003c52e40238636002400380d7004601dc045806701b200be0208de48047001c06b80910636002406881071bb6010401186cd231a3e24017822f044a3d9a068c09106360256020800f14a101ae004807901220c6c03580cf01aa001c03380d101ae4acc6ed406b801201e4048831b00d6001c06b80951bb6019c52b4095826e0382035c00900f2024418d809314a500a6035802880d302540344035812a00d2045c0950115007604a801c81db02540914087812a021a075c09519c9039e04a83f081cb01aca3440b3812a02ca071c06b23ed038604a8c7880e7025403940df80d6265206ec06b1fb5036e04a90ac81af02541f4405d812a0172046c0950119035604a8a2e81a7025451b40d1812a339a067c09519e5032e04a8cf4818f025465440c5812a2eea060c09519dd02fe04a8cfc817b025460740bb81b2019c05d810b1c7e37aa05dcf9711e201ba058c8b30f72040204fc09f013502be057851b1d2605246d440af9bbe20b479840ad8cfa004402085c303c622ac23291ec8157002402c40a7812a01741608cfc8017025400540a5842e00ca051c6830049025e04a8ce50df6025c0048bd109d254aa00bc095002d027e15e8074813b025404b409ba81200c204cc06700dd025602091f28127019c06c80411bbd003e033800e80d301dc039854500fd0006034800080830104000409180122342031c049008e018c24a930480c7000402480472236010403180910012147a048c0490021023e36680448103020490b400b80162b6a044c089175901ae0358000811b002c569408b80e6041c03d40358392151402e4003800600d201ec003007902260019598800f1894003406f80de001a043c0030211021600181028107000c16640818006031203fc0030c8101f6001925e80f7000cabe4079800655fa03bc00321a501d6001957880e7000c7724071a3ba001a036c00329d101ae393800680d31c8c00340658e16001a031c709000d01860018c4680bf000c556405d8006315202dc00318810166001836680af000c0ec405380062812028c0031411013e0018a02809b000c632404b8c36001a024c623000d011e30f8006808b000c16a40438c52001a020c72b000d00fe0018b3c8067000c5cd4031800631c2015c00318cd00960018c6c8043000c635401f8006318a00ec00b15ad006600180f30181005e06c811119c9004600f8000800b000c003800100320c6c46887cf0c822934033800519ca1cac007c0d91bbd003600380671af21cac6c0400b801633bc00386290032001c00186290c4a31544688ee5001a0b04001800f03b24e2c791400d800e189467e400b99ca002c001866118aa0d34440400b800631540e180070006)) (q (ReplayFast.packedGroup 4 0x400882c100120484112801300422792009c0130082002404e806d00ae3c646aa8217005a2a22009c0070d5a002c2a2801a8023002c004805100660b2401f8121044a00442a2801e802300240198217008201b4001c0571e310006003800d001200040088003003a004c02e80330e0a085c164803f01be018404385890d5637dc7b6813b10ae1f6c41792bf0609004e1608013004e008e0048b1501722c9a009c6ad0012037c00980c5175a3db443c8029007602da009c2c1002602e40148c2480071ab4004805113ca000c010c0b913e9007600e86ad0012017405380c5017202f200ec0070d5a151400f801b812e307a00bc5451a51004600280170022006601c8030802f001400ac03914b900460068011001e34a2008c6f90012072404e8ff1001e2f745c480df01920434613400d801a003c69e400d800e008469686610582003406680071a5a00440658f6d198a037c06e8671170234ec0a18c22801b00346904011800e001406586fb004234b40048bd915ea162c01c8d3d0cc202d4611400d800a012452b854501950006002803901560044004800d00d23734001800d0156000434c401180120164006800900d2001401c8005001a012400492c50002020c0a08016800300140088009001a02ac93e8069000200646d485af1bc2) (q (ReplayFast.packedGroup 2 0x2e46104001800a004400c800500220054008800d000200240098121044a000c0078bdc8007085c001800f15f5000e00581bd001e005c020800280270014009943f00722e22009c005001200e45ee40118002003400480110582004c00d801d15124e8458a401da87e008a00dc00913ca50fc4ef4013801a) (ReplayFast.packedGroup 0 0x211e0014024800d00020014003800917ae00ac01c8d350582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32060 : (runProg 6 (evenMask 217) (s32060,get4 s32060 0) p32060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h109 h112 h116 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32060 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z868 20),(R Z4832 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1791,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1791,Z1791⟩,⟨(R u116 Z2646 116),(R Z6894 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3832,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),Z4955,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1968,Z5668,Z1968,Z1968⟩,⟨Z2825,(R Z7059 u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),Z4240,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),Z5209,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2217,(R Z5796 u112 112),Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z7331,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z693,(R (R (R Z4670 u63 63) u112 112) u127 127),Z693,Z693⟩,⟨Z1639,(R (R Z5306 u63 63) u127 127),Z1639,Z1639⟩,⟨Z2348,(R Z6744 u74 74),Z2348,Z2348⟩,⟨Z3388,(R Z7688 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4853 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1845 104),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u116 Z2698 116),Z6923,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z294,Z3875,Z294,Z294⟩,⟨(R u71 Z1161 71),Z4979,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5708,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2872 u127 127),(R Z7103 u74 74),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z514,Z4356,Z514,Z514⟩,⟨Z1388,(R Z5231 u93 93),Z1388,Z1388⟩,⟨Z2237,(R (R (R Z5846 u63 63) u112 112) u127 127),Z2237,Z2237⟩,⟨(R u116 Z3105 116),Z7431,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4728 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z5452,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2423 u45 45),Z6779,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3447,(R Z7738 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R (R Z4875 u63 63) u76 76) u127 127),Z1046,Z1046⟩,⟨(R u104 Z1862 104),Z5603,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2746,Z6950,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z322 71),(R Z4032 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z1200 20),Z5002,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2083,(R (R Z5742 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u104 Z2914 104),(R Z7192 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z553,(R (R Z4467 u63 63) u127 127),Z553,Z553⟩,⟨Z1472,Z5248,Z1472,Z1472⟩,⟨Z2253,(R (R Z5870 u63 63) u127 127),Z2253,Z2253⟩,⟨(R u126 Z3201 126),(R Z7512 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z773,(R Z4748 u76 76),Z773,Z773⟩,⟨Z1729,Z5476,Z1729,Z1729⟩,⟨(R u121 Z2535 121),Z6809,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3517⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3792,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1098,Z4922,Z1098,Z1098⟩,⟨Z1943,(R Z5636 u112 112),Z1943,Z1943⟩,⟨(R u62 Z2783 62),(R Z6993 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4117 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5028 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,(R Z5771 u112 112),Z2159,Z2159⟩,⟨(R u57 Z2945 57),Z7261,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u109 Z629 109),Z4556,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1584,Z5274,Z1584,Z1584⟩,⟨(R Z2289 u112 112),Z6715,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3337,(R Z7593 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z811,(R Z4801 u76 76),Z811,Z811⟩,⟨Z1755,(R Z5509 u93 93),Z1755,Z1755⟩,⟨(R Z2586 u52 52),Z6853,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 Z899 90),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1808,(R Z5547 u93 93),Z1808,Z1808⟩,⟨Z2651,(R Z6900 u74 74),Z2651,Z2651⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1129,(R (R Z4965 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5676,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2831,(R Z7068 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4250 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨Z2222,(R (R (R Z5801 u63 63) u112 112) u127 127),Z2222,Z2222⟩,⟨(R u121 Z3046 121),Z7352,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R (R Z4689 u63 63) u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1650,(R (R Z5311 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u62 Z2365 62),Z6751,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3415,Z7697,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z4859 u76 76),Z969,Z969⟩,⟨(R u104 Z1849 104),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u116 Z2706 116),Z6928,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z298,Z3879,Z298,Z298⟩,⟨(R u71 Z1169 71),(R Z4984 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 Z2059 104),(R (R Z5716 u63 63) u127 127),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z2876 u127 127),(R Z7120 u74 74),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z519,(R (R Z4367 u63 63) u127 127),Z519,Z519⟩,⟨Z1392,Z5235,Z1392,Z1392⟩,⟨Z2241,(R (R (R Z5851 u63 63) u112 112) u127 127),Z2241,Z2241⟩,⟨Z3116,(R Z7445 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4732 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5457 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2440 109),Z6784,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3469,(R Z7765 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u93 93),(R (R Z4886 u76 76) u112 112),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1874,Z5608,Z1874,Z1874⟩,⟨Z2761,Z6967,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4048 u63 63) u76 76) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,Z5008,Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z5748,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 (R u104 Z2921 104) 116),(R Z7217 u28 28),(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨Z561,(R Z4488 u112 112),Z561,Z561⟩,⟨(R u62 Z1510 62),Z5255,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2257,(R Z6029 u74 74),Z2257,Z2257⟩,⟨(R u126 Z3301 126),(R Z7527 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z777,(R (R Z4770 u76 76) u93 93),Z777,Z777⟩,⟨Z1739,(R Z5489 u112 112),Z1739,Z1739⟩,⟨(R u121 Z2544 121),Z6825,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3524⟩⟩,⟨⟨⟨Z163,Z3806,Z163,Z163⟩,⟨Z1102,Z4926,Z1102,Z1102⟩,⟨(R Z1950 u40 40),Z5644,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u62 Z2790 62),(R Z7037 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4195,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5039 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u122 122),Z5775,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2955 121),Z7295,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z652,Z4582,Z652,Z652⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5284 u63 63) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6720,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3352,Z7598,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4816 u76 76) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,(R Z5515 u93 93),Z1759,Z1759⟩,⟨(R u116 Z2599 116),Z6870,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u90 Z910 90),(R (R Z4842 u76 76) u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1816,(R (R Z5552 u93 93) u112 112),Z1816,Z1816⟩,⟨Z2657,Z6905,Z2657,Z2657⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z4969 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R (R Z5692 u63 63) u112 112) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2849 u63 63),(R (R Z7072 u28 28) u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z461 u26 26),Z4324,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1373,Z5218,Z1373,Z1373⟩,⟨Z2226,(R (R Z5813 u63 63) u127 127),Z2226,Z2226⟩,⟨(R u121 Z3059 121),Z7400,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4707 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1654 u94 94),(R (R Z5424 u93 93) u112 112),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6756,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3427,Z7705,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z982 20),(R Z4864 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u116 Z1854 116),(R Z5591 u112 112),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6933,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3976 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1175 71),(R (R Z4990 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 Z2072 104),(R Z5733 u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7148 u74 74),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4411 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1427,(R Z5240 u112 112),Z1427,Z1427⟩,⟨Z2245,Z5858,Z2245,Z2245⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7457,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4738 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5467,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6792,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3500,Z7778,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u93 93),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u109 Z1902 109),Z5614,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2769 u125 125),Z6974,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4072,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z5014 u112 112),Z1228,Z1228⟩,⟨(R u121 Z2125 121),(R Z5754 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2935 57),Z7232,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4511 u63 63) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1553,Z5262,Z1553,Z1553⟩,⟨Z2261,Z6059,Z2261,Z2261⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z787,(R Z4774 u76 76),Z787,Z787⟩,⟨Z1744,(R (R (R Z5493 u63 63) u112 112) u127 127),Z1744,Z1744⟩,⟨(R u121 Z2551 121),(R Z6839 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3823,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1108,Z4931,Z1108,Z1108⟩,⟨Z1955,(R (R Z5651 u63 63) u127 127),Z1955,Z1955⟩,⟨(R u126 Z2806 126),(R (R Z7043 u28 28) u74 74),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4206,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5044,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R (R Z2188 u74 74) u122 122),Z5779,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z663,(R Z4596 u112 112),Z663,Z663⟩,⟨Z1606,(R Z5295 u112 112),Z1606,Z1606⟩,⟨(R u109 Z2332 109),(R Z6732 u74 74),(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3372,Z7614,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4822 u76 76) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5519 u93 93),Z1763,Z1763⟩,⟨Z2632,(R Z6886 u74 74),Z2632,Z2632⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,(R (R (R Z4848 u63 63) u76 76) u127 127),Z943,Z943⟩,⟨Z1822,(R (R Z5568 u93 93) u112 112),Z1822,Z1822⟩,⟨(R u116 Z2693 116),Z6919,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R u7 Z1146 7),(R Z4975 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5702,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z2854,(R Z7076 u74 74),Z2854,Z2854⟩⟩,⟨⟨Z493,Z4334,Z493,Z493⟩,⟨Z1379,(R Z5224 u93 93),Z1379,Z1379⟩,⟨Z2233,(R Z5841 u112 112),Z2233,Z2233⟩,⟨(R (R Z3092 u52 52) u64 64),Z7419,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4719 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,Z5440,Z1659,Z1659⟩,⟨(R u126 Z2394 126),Z6763,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3441,(R Z7733 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z4869 u76 76) u112 112),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u116 Z1858 116),(R (R Z5597 u63 63) u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2719,Z6938,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z318 71),(R Z4002 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1193 20),(R Z4995 u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u104 Z2079 104),Z5738,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z7176,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨Z547,Z4422,Z547,Z547⟩,⟨Z1464,Z5244,Z1464,Z1464⟩,⟨Z2249,Z5863,Z2249,Z2249⟩,⟨(R u62 Z3191 62),(R Z7491 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z764,(R Z4742 u76 76),Z764,Z764⟩,⟨Z1718,Z5471,Z1718,Z1718⟩,⟨Z2507,Z6802,Z2507,Z2507⟩,Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3783,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z4898 u76 76),Z1082,Z1082⟩,⟨(R u109 Z1914 109),(R (R Z5624 u63 63) u127 127),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u62 Z2774 62),Z6979,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4096 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,Z5019,Z1232,Z1232⟩,⟨Z2141,(R (R Z5760 u63 63) u127 127),Z2141,Z2141⟩,⟨(R u57 Z2940 57),(R Z7248 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z605,Z4532,Z605,Z605⟩,⟨Z1565,(R (R Z5267 u63 63) u127 127),Z1565,Z1565⟩,⟨Z2270,(R Z6411 u28 28),Z2270,Z2270⟩,⟨Z3324,(R Z7588 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4780 u76 76),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1751,(R (R Z5502 u63 63) u127 127),Z1751,Z1751⟩,⟨(R Z2581 u52 52),(R Z6847 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3827,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z4935,Z1115,Z1115⟩,⟨(R u104 Z1962 104),Z5658,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2813 126),(R Z7054 u74 74),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,Z4216,Z387,Z387⟩,⟨Z1352,(R (R Z5053 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2198,Z5784,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7319,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z676,(R (R Z4619 u63 63) u127 127),Z676,Z676⟩,⟨(R (R Z1631 u28 28) u64 64),Z5300,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R Z6738 u28 28) u74 74),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3382,(R Z7646 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z854 65),(R Z4827 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R Z5532 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2642 116),(R Z6890 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z877 20),(R Z4833 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1793,(R (R Z5544 u93 93) u112 112),Z1793,Z1793⟩,⟨(R u116 Z2647 116),(R Z6895 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),Z4957,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1975,Z5670,Z1975,Z1975⟩,⟨Z2826,(R Z7060 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),Z4244,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z5210,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2219,(R Z5798 u112 112),Z2219,Z2219⟩,⟨(R u57 Z3022 57),Z7332,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R (R Z4671 u63 63) u112 112) u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1640,Z5307,Z1640,Z1640⟩,⟨(R u62 Z2360 62),(R Z6747 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3390,(R Z7689 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),(R Z4856 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1846,Z1846⟩,⟨(R u116 Z2700 116),Z6924,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z295,Z3876,Z295,Z295⟩,⟨(R u71 Z1163 71),Z4980,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R Z5710 u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2873 u127 127),(R (R Z7108 u28 28) u74 74),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z515,Z4359,Z515,Z515⟩,⟨Z1389,(R Z5232 u93 93),Z1389,Z1389⟩,⟨Z2238,(R Z5847 u112 112),Z2238,Z2238⟩,⟨(R u116 Z3106 116),Z7435,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4729 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R (R Z5453 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6780,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3451,(R Z7740 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3757,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z4883 u76 76) u112 112),Z1049,Z1049⟩,⟨(R u116 (R u104 Z1863 104) 116),Z5604,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z2755,Z6955,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z324 71),(R Z4036 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u20 Z1201 20),(R Z5005 u112 112),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u57 Z2086 57),Z5743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z7193,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z555,(R (R Z4468 u63 63) u127 127),Z555,Z555⟩,⟨Z1473,(R Z5251 u112 112),Z1473,Z1473⟩,⟨Z2254,(R (R Z5871 u63 63) u127 127),Z2254,Z2254⟩,⟨(R u126 Z3202 126),Z7513,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z774,(R Z4749 u76 76),Z774,Z774⟩,⟨Z1730,Z5479,Z1730,Z1730⟩,⟨(R u121 Z2538 121),Z6814,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3519⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3801,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1099,(R Z4923 u93 93),Z1099,Z1099⟩,⟨(R Z1945 u40 40),(R (R (R Z5637 u63 63) u112 112) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2786 62),Z7003,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4118 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5036 u112 112),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2162,(R Z5772 u112 112),Z2162,Z2162⟩,⟨(R u57 Z2946 57),Z7268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4564 u112 112),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1585,Z5275,Z1585,Z1585⟩,⟨(R (R Z2290 u76 76) u112 112),Z6716,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3339,(R Z7594 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z814 1),(R Z4807 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z5510 u93 93),Z1756,Z1756⟩,⟨(R u116 Z2589 116),Z6855,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z907 90),(R Z4838 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1813,(R Z5548 u93 93),Z1813,Z1813⟩,⟨Z2652,Z6901,Z2652,Z2652⟩⟩,⟨⟨Z261,Z3858,Z261,Z261⟩,⟨(R u7 Z1132 7),(R Z4966 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5678,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2832,(R Z7069 u74 74),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4251 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,(R Z5215 u112 112),Z1369,Z1369⟩,⟨Z2223,Z5805,Z2223,Z2223⟩,⟨(R u121 Z3047 121),(R Z7359 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z4691 u63 63) u127 127),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1651,(R (R Z5312 u63 63) u127 127),Z1651,Z1651⟩,⟨(R u62 Z2367 62),Z6753,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3422,Z7698,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z4861 u76 76) u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5587,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u116 Z2709 116),Z6929,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z302 7),Z3881,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z4985,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 Z2062 104),(R Z5718 u112 112),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2877 u127 127),(R (R Z7128 u28 28) u74 74),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z531,(R (R Z4368 u63 63) u127 127),Z531,Z531⟩,⟨Z1393,Z5236,Z1393,Z1393⟩,⟨Z2242,(R (R (R Z5852 u63 63) u112 112) u127 127),Z2242,Z2242⟩,⟨(R u116 Z3117 116),(R Z7446 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4734 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z5458,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6785,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3470,(R Z7767 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1072,(R (R Z4887 u76 76) u112 112),Z1072,Z1072⟩,⟨(R Z1893 u45 45),(R Z5610 u112 112),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2764,Z6971,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z328 71),Z4056,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1217,Z5009,Z1217,Z1217⟩,⟨(R u121 Z2119 121),(R (R Z5749 u63 63) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z2922 116),Z7218,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z564,Z4500,Z564,Z564⟩,⟨(R u62 Z1515 62),(R (R Z5257 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2258,(R Z6031 u74 74),Z2258,Z2258⟩,⟨(R u126 Z3303 126),Z7535,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z779,(R Z4771 u76 76),Z779,Z779⟩,⟨Z1740,(R Z5490 u112 112),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R Z6829 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3525⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3808,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,Z4927,Z1103,Z1103⟩,⟨(R u104 Z1951 104),(R (R Z5646 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 Z2792 62),(R Z7038 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4196,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1277 121),(R Z5040 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2185 u74 74) u122 122),Z5776,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u121 Z2956 121),(R Z7297 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z653,(R (R Z4586 u63 63) u127 127),Z653,Z653⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5292 u112 112),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6725,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3353,Z7601,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4819 u76 76) u93 93) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z5516 u93 93),Z1760,Z1760⟩,⟨(R u116 Z2602 116),Z6880,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4843 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1817,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1817,Z1817⟩,⟨Z2658,(R Z6907 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R Z4972 u93 93) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5694,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R Z2850 u63 63),(R Z7073 u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z462,Z4327,Z462,Z462⟩,⟨Z1374,Z5219,Z1374,Z1374⟩,⟨Z2228,(R (R Z5816 u63 63) u127 127),Z2228,Z2228⟩,⟨(R u121 Z3060 121),(R Z7401 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4712,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1655 u94 94),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6757,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3428,Z7708,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4865 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u104 Z1855 104),Z5593,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6934,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),(R Z3984 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,Z4991,Z1182,Z1182⟩,⟨(R u104 Z2075 104),(R Z5734 u112 112),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R Z7154 u74 74),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4412 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u90 Z1433 90),Z5241,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2246,(R (R Z5859 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u62 Z3181 62),Z7464,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4739 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5468,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2477 u64 64),Z6794,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3501,Z7783,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z4895 u76 76),Z1076,Z1076⟩,⟨Z1903,Z5615,Z1903,Z1903⟩,⟨(R Z2770 u125 125),Z6975,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4080,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),Z5016,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5755,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2937 57),Z7235,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4512 u63 63) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1554,Z5263,Z1554,Z1554⟩,⟨Z2262,Z6245,Z2262,Z2262⟩,⟨Z3320,Z7577,Z3320,Z3320⟩⟩,⟨⟨Z798,(R Z4775 u76 76),Z798,Z798⟩,⟨Z1746,Z5495,Z1746,Z1746⟩,⟨Z2556,(R Z6840 u28 28),Z2556,Z2556⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3824,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1109,Z4932,Z1109,Z1109⟩,⟨Z1957,(R (R Z5652 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u126 Z2807 126),(R Z7044 u74 74),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4208,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R Z5046 u63 63) u127 127),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2189,Z5780,Z2189,Z2189⟩,⟨(R u121 Z2963 121),Z7303,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z665,Z4602,Z665,Z665⟩,⟨Z1614,(R Z5296 u112 112),Z1614,Z1614⟩,⟨(R u109 Z2336 109),(R Z6733 u74 74),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3373,(R Z7633 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4824 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1764,Z1764⟩,⟨(R Z2635 u52 52),(R Z6887 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R Z4849 u76 76),Z956,Z956⟩,⟨Z1827,(R (R Z5569 u93 93) u112 112),Z1827,Z1827⟩,⟨(R u116 Z2694 116),Z6920,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨(R u7 Z1148 7),(R Z4976 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),(R (R Z5704 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,(R Z7078 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z496,(R Z4344 u112 112),Z496,Z496⟩,⟨Z1381,(R Z5225 u93 93),Z1381,Z1381⟩,⟨Z2234,(R (R (R Z5842 u63 63) u112 112) u127 127),Z2234,Z2234⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7425,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4720 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R Z5442 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,Z6764,Z2401,Z2401⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3750,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z4870 u76 76),Z1023,Z1023⟩,⟨Z1859,Z5598,Z1859,Z1859⟩,⟨Z2735,Z6939,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),(R Z4012 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1194 20),Z4997,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R u104 Z2080 104) u112 112),Z5739,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u116 Z2911 116),(R Z7178 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z548,Z4424,Z548,Z548⟩,⟨Z1469,Z5245,Z1469,Z1469⟩,⟨Z2250,(R (R Z5865 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u62 Z3192 62),Z7497,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z765,(R (R Z4744 u76 76) u112 112),Z765,Z765⟩,⟨Z1723,(R (R Z5472 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u57 Z2509 57),Z6806,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3784,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1087,(R (R (R Z4900 u63 63) u76 76) u127 127),Z1087,Z1087⟩,⟨Z1920,(R Z5632 u112 112),Z1920,Z1920⟩,⟨(R u62 Z2777 62),Z6983,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4100,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1233 u84 84),(R (R Z5020 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2145,(R Z5768 u112 112),Z2145,Z2145⟩,⟨(R u57 Z2941 57),(R Z7250 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,Z4540,Z620,Z620⟩,⟨Z1574,(R Z5270 u112 112),Z1574,Z1574⟩,⟨Z2271,(R Z6533 u28 28),Z2271,Z2271⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z808 u112 112),(R Z4781 u76 76),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1752,(R (R Z5505 u63 63) u127 127),Z1752,Z1752⟩,⟨(R Z2582 u52 52),Z6848,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3828,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R (R Z4936 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u104 Z1963 104),(R (R Z5662 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z2815 126),(R Z7055 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4220,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,(R (R Z5055 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2207,(R (R Z5785 u63 63) u127 127),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7320,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z677,(R (R Z4620 u63 63) u127 127),Z677,Z677⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5302 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6739 u74 74),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3384,Z7654,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z856 65),(R Z4828 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R (R Z5535 u93 93) u112 112),Z1787,Z1787⟩,⟨(R u116 Z2643 116),(R (R Z6891 u28 28) u74 74),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z895 90),(R Z4835 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1799,(R Z5545 u93 93),Z1799,Z1799⟩,⟨(R u116 Z2648 116),(R Z6897 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4959 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,(R (R Z5671 u63 63) u127 127),Z1977,Z1977⟩,⟨Z2828,(R Z7061 u74 74),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),Z5211,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2220,(R Z5799 u112 112),Z2220,Z2220⟩,⟨(R u57 Z3033 57),(R Z7333 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4680,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1642,(R (R Z5309 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u62 Z2362 62),Z6748,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3412,(R Z7690 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u84 84),(R Z4857 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1847 116),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2703 116),Z6925,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z296,Z3877,Z296,Z296⟩,⟨(R u71 Z1165 71),Z4981,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5712,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2874,(R Z7112 u74 74),Z2874,Z2874⟩⟩,⟨⟨Z517,Z4360,Z517,Z517⟩,⟨Z1390,(R Z5233 u93 93),Z1390,Z1390⟩,⟨Z2239,(R Z5848 u112 112),Z2239,Z2239⟩,⟨(R u116 Z3114 116),Z7440,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4730 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5454,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6782,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3452,(R Z7750 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1053,(R (R Z4884 u76 76) u112 112),Z1053,Z1053⟩,⟨(R u116 Z1864 116),Z5605,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2757,(R Z6961 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1202,Z5006,Z1202,Z1202⟩,⟨(R u121 Z2112 121),(R (R Z5746 u63 63) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z2917 116),Z7198,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z557,Z4473,Z557,Z557⟩,⟨(R u62 Z1504 62),Z5252,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2255,(R (R Z5872 u63 63) u127 127),Z2255,Z2255⟩,⟨(R u126 Z3207 126),Z7518,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z775,(R (R (R Z4750 u63 63) u76 76) u127 127),Z775,Z775⟩,⟨Z1731,(R (R Z5480 u63 63) u127 127),Z1731,Z1731⟩,⟨(R u121 Z2541 121),Z6818,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3521⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3803,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1100,Z4924,Z1100,Z1100⟩,⟨(R Z1948 u40 40),Z5638,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z2787 62),Z7016,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4119 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5037 u112 112),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2164,(R (R (R Z5773 u63 63) u112 112) u127 127),Z2164,Z2164⟩,⟨(R u57 Z2947 57),Z7293,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u109 Z638 109),Z4568,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1600 u93 93),(R (R Z5276 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6717,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z5511 u93 93),Z1757,Z1757⟩,⟨(R u116 Z2590 116),Z6859,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z908 90),(R Z4839 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1814,(R Z5549 u93 93),Z1814,Z1814⟩,⟨Z2655,Z6902,Z2655,Z2655⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z4967 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2838,(R Z7070 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4252 u63 63) u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1370,Z5216,Z1370,Z1370⟩,⟨Z2224,(R (R Z5806 u63 63) u127 127),Z2224,Z2224⟩,⟨(R u121 Z3048 121),Z7364,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z705,(R (R Z4692 u63 63) u127 127),Z705,Z705⟩,⟨Z1652,(R Z5418 u93 93),Z1652,Z1652⟩,⟨(R u62 Z2368 62),(R Z6754 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3424,Z7701,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z4862 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 Z1851 104),Z5588,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u116 Z2713 116),Z6931,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3898,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1172 71),Z4986,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 Z2068 104),(R (R Z5724 u63 63) u127 127),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2878,(R (R Z7133 u28 28) u74 74),Z2878,Z2878⟩⟩,⟨⟨Z535,(R Z4400 u93 93),Z535,Z535⟩,⟨(R u90 Z1421 90),Z5237,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2243,(R (R Z5856 u63 63) u127 127),Z2243,Z2243⟩,⟨(R Z3120 u122 122),(R Z7449 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4736 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R (R Z5463 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2458,Z6786,Z2458,Z2458⟩,⟨Z3471,Z7769,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3764,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1073 u93 93),(R (R (R (R Z4888 u63 63) u76 76) u112 112) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1894,Z5612,Z1894,Z1894⟩,⟨(R Z2766 u125 125),(R Z6972 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),Z4064,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R (R Z5011 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5751 u63 63) u127 127),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z7223,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R Z569 u28 28),Z4506,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 Z1516 62),Z5258,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2259,Z6051,Z2259,Z2259⟩,⟨(R u126 Z3305 126),Z7538,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z780,(R Z4772 u76 76),Z780,Z780⟩,⟨Z1741,(R Z5491 u112 112),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6830,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3528⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3818,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,Z4928,Z1105,Z1105⟩,⟨(R u104 Z1952 104),(R (R Z5649 u63 63) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z2800 126),(R Z7040 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4199 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1316 90),(R (R (R Z5041 u63 63) u112 112) u127 127),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5777,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2957 121),Z7298,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z654,(R (R Z4587 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1604 u127 127),(R Z5293 u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2325 109),Z6727,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3355,Z7604,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4820 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5517 u93 93),Z1761,Z1761⟩,⟨(R Z2611 u122 122),(R Z6884 u74 74),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R Z4845 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1818,(R (R Z5566 u93 93) u112 112),Z1818,Z1818⟩,⟨Z2659,Z6917,Z2659,Z2659⟩⟩,⟨⟨Z288,Z3863,Z288,Z288⟩,⟨(R u7 Z1143 7),(R Z4973 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5697 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2851 u63 63),(R Z7074 u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z464 u26 26),Z4328,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1375,(R (R Z5221 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2230,(R Z5839 u112 112),Z2230,Z2230⟩,⟨(R Z3069 u127 127),Z7412,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4716,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1656 u94 94),Z5431,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2391 126),Z6760,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z7714,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z4866 u76 76),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5594,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6936 u28 28),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3992 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1187 20),Z4992,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R u104 Z2077 104) u112 112),(R Z5735 u112 112),(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,⟨(R u116 Z2905 116),Z7173,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5242,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2247,(R (R Z5861 u63 63) u127 127),Z2247,Z2247⟩,⟨(R u62 Z3182 62),Z7470,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4740 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z5469,Z1706,Z1706⟩,⟨(R (R Z2478 u40 40) u64 64),Z6795,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3503,Z7793,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1077,(R Z4896 u76 76),Z1077,Z1077⟩,⟨(R u109 Z1905 109),(R (R Z5616 u63 63) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2771 u125 125),Z6976,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),Z4084,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),Z5017,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5757,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2938 57),(R Z7238 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z599,Z4516,Z599,Z599⟩,⟨Z1558,Z5264,Z1558,Z1558⟩,⟨Z2264,Z6335,Z2264,Z2264⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4777 u76 76) u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1749,Z5496,Z1749,Z1749⟩,⟨Z2560,(R Z6841 u28 28),Z2560,Z2560⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3825,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1112,Z4933,Z1112,Z1112⟩,⟨Z1960,Z5653,Z1960,Z1960⟩,⟨(R u126 Z2809 126),(R Z7049 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4211,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R Z5050 u63 63) u127 127),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨Z2194,(R (R Z5782 u63 63) u127 127),Z2194,Z2194⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7308,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z667,Z4604,Z667,Z667⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5297 u63 63) u112 112) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2339 109),(R Z6735 u74 74),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3375,Z7637,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4825 u63 63) u76 76) u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5525 u93 93) u112 112),Z1765,Z1765⟩,⟨(R Z2637 u52 52),(R Z6888 u74 74),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z4850 u76 76),Z958,Z958⟩,⟨Z1833,(R (R Z5570 u93 93) u112 112),Z1833,Z1833⟩,⟨(R u116 Z2695 116),Z6921,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z292,Z3873,Z292,Z292⟩,⟨(R u7 Z1149 7),(R Z4977 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),(R (R Z5706 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,(R (R Z7097 u28 28) u74 74),Z2863,Z2863⟩⟩,⟨⟨Z499,Z4348,Z499,Z499⟩,⟨Z1385,(R Z5229 u93 93),Z1385,Z1385⟩,⟨Z2235,(R Z5843 u112 112),Z2235,Z2235⟩,⟨(R (R Z3094 u28 28) u64 64),Z7428,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4726 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5445,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,Z6767,Z2406,Z2406⟩,⟨Z3445,(R Z7735 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3752,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1032,(R Z4873 u76 76),Z1032,Z1032⟩,⟨(R u116 Z1860 116),(R Z5601 u112 112),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2741,Z6940,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z320 71),(R Z4014 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1195 20),Z5000,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R u104 Z2081 104) u112 112),Z5740,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u104 Z2912 104),Z7189,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨Z550,Z4459,Z550,Z550⟩,⟨Z1470,(R (R Z5246 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2251,(R (R Z5867 u63 63) u127 127),Z2251,Z2251⟩,⟨(R u62 Z3193 62),Z7501,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z770,(R Z4745 u76 76),Z770,Z770⟩,⟨Z1724,(R Z5474 u112 112),Z1724,Z1724⟩,⟨(R u57 Z2512 57),Z6807,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R (R Z4902 u63 63) u76 76) u127 127),Z1088,Z1088⟩,⟨Z1924,(R Z5633 u112 112),Z1924,Z1924⟩,⟨(R u62 Z2780 62),Z6986,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4108,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1234 u84 84),(R Z5022 u112 112),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2151,(R Z5769 u112 112),Z2151,Z2151⟩,⟨(R u57 Z2942 57),(R Z7253 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4551 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1578 u63 63),Z5272,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2276,(R Z6713 u74 74),Z2276,Z2276⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4782 u76 76),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1753,(R (R Z5507 u63 63) u127 127),Z1753,Z1753⟩,⟨(R Z2584 u52 52),Z6849,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3829,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z4952 u93 93),Z1121,Z1121⟩,⟨(R u104 Z1965 104),Z5663,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z2816 126),(R Z7056 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4228 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,(R (R Z5056 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2212,(R (R Z5787 u63 63) u127 127),Z2212,Z2212⟩,⟨Z3018,(R Z7322 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z680,(R Z4652 u112 112),Z680,Z680⟩,⟨Z1637,Z5303,Z1637,Z1637⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z6740 u74 74),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3385,Z7656,Z3385,Z3385⟩⟩,⟨⟨Z859,(R Z4829 u76 76),Z859,Z859⟩,⟨Z1788,(R Z5536 u93 93),Z1788,Z1788⟩,⟨(R u116 Z2644 116),(R Z6892 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R Z4836 u76 76),Z897,Z897⟩,⟨Z1805,(R Z5546 u93 93),Z1805,Z1805⟩,⟨(R u116 Z2649 116),(R Z6898 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),Z4963,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R Z5673 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2829,(R Z7064 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4249 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1366 u28 28),Z5212,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2221,(R Z5800 u112 112),Z2221,Z2221⟩,⟨(R u57 Z3034 57),Z7334,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4688,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1649,Z5310,Z1649,Z1649⟩,⟨(R u62 Z2364 62),Z6749,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3413,(R Z7693 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z968 u84 84),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1848,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1848,Z1848⟩,⟨(R u116 Z2704 116),Z6926,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z297,Z3878,Z297,Z297⟩,⟨(R u71 Z1167 71),Z4982,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2057 104),Z5714,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z2875 u127 127),(R (R Z7118 u28 28) u74 74),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z518,(R (R Z4366 u63 63) u127 127),Z518,Z518⟩,⟨Z1391,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1391,Z1391⟩,⟨Z2240,(R (R (R Z5849 u63 63) u112 112) u127 127),Z2240,Z2240⟩,⟨(R u116 Z3115 116),(R Z7444 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4731 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5455,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2438 109),(R Z6783 u28 28),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3458,(R Z7751 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1056,(R (R Z4885 u76 76) u112 112),Z1056,Z1056⟩,⟨Z1871,(R (R Z5607 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2758,Z6965,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4047 u63 63) u76 76) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1206,Z5007,Z1206,Z1206⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5747,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u104 Z2920 104),(R Z7205 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z559,(R Z4486 u112 112),Z559,Z559⟩,⟨(R u62 Z1509 62),Z5254,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2256,Z6015,Z2256,Z2256⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7522 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z776,(R Z4769 u76 76),Z776,Z776⟩,⟨Z1734,(R Z5488 u112 112),Z1734,Z1734⟩,⟨(R u121 Z2542 121),Z6823,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3522⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3805,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1101,Z4925,Z1101,Z1101⟩,⟨Z1949,(R (R Z5642 u63 63) u127 127),Z1949,Z1949⟩,⟨(R u62 Z2789 62),Z7026,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4120 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5038 u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2173,Z5774,Z2173,Z2173⟩,⟨(R u57 Z2948 57),Z7294,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4576,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5278 u112 112),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2292 u76 76),Z6719,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3351,Z7597,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4814 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,(R (R Z5514 u93 93) u112 112),Z1758,Z1758⟩,⟨Z2596,Z6865,Z2596,Z2596⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R Z4840 u76 76),Z909,Z909⟩,⟨Z1815,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1815,Z1815⟩,⟨Z2656,Z6903,Z2656,Z2656⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z4968 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5691 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,(R Z7071 u74 74),Z2848,Z2848⟩⟩,⟨⟨Z453,(R Z4316 u93 93),Z453,Z453⟩,⟨Z1372,Z5217,Z1372,Z1372⟩,⟨Z2225,(R (R Z5810 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u121 Z3058 121),Z7398,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4706 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u94 94),(R Z5421 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6755,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3425,Z7704,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R Z4863 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u116 Z1852 116),Z5589,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6932,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3973 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1174 71),Z4988,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2069 104),(R Z5732 u112 112),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),(R Z7141 u74 74),(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4408 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u90 Z1424 90),Z5238,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2244,Z5857,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7452 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4737 u76 76) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5466 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6789,Z2461,Z2461⟩,⟨Z3472,Z7772,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u93 93),(R Z4892 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1897 u45 45),Z5613,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2767 u125 125),Z6973,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4068 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,Z5012,Z1223,Z1223⟩,⟨(R u121 Z2123 121),(R (R Z5752 u63 63) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u104 Z2924 104),(R Z7228 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4510 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 Z1520 62),(R Z5261 u112 112),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2260,Z6053,Z2260,Z2260⟩,⟨(R (R Z3315 u112 112) u127 127),Z7567,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z783,(R Z4773 u76 76),Z783,Z783⟩,⟨Z1743,(R Z5492 u112 112),Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6835,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3530⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3822,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1106,(R Z4930 u112 112),Z1106,Z1106⟩,⟨(R u104 Z1954 104),Z5650,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2803 126),(R Z7042 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4200 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5043,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R Z5778 u63 63) u127 127),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u121 Z2961 121),Z7299,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z657,(R (R Z4588 u63 63) u127 127),Z657,Z657⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5294 u112 112),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u109 Z2330 109),(R Z6731 u74 74),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3359,Z7608,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4821 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5518 u93 93),Z1762,Z1762⟩,⟨Z2613,(R Z6885 u74 74),Z2613,Z2613⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z926 20),(R Z4847 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1820,(R (R Z5567 u93 93) u112 112),Z1820,Z1820⟩,⟨Z2665,Z6918,Z2665,Z2665⟩⟩,⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z4974 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5701 u63 63) u127 127),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2852,(R Z7075 u74 74),Z2852,Z2852⟩⟩,⟨⟨(R Z466 u26 26),Z4332,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1376,(R Z5222 u93 93),Z1376,Z1376⟩,⟨Z2232,(R Z5840 u112 112),Z2232,Z2232⟩,⟨Z3071,(R Z7413 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4718 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1658 u94 94),Z5433,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2393 126),Z6761,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3439,Z7729,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u104 Z1857 104),Z5596,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6937,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3996 u76 76) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1189 20),Z4993,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R u104 Z2078 104) u112 112),(R (R (R Z5737 u63 63) u112 112) u127 127),(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u116 Z2909 116),Z7175,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z545,(R (R (R Z4420 u63 63) u93 93) u127 127),Z545,Z545⟩,⟨Z1461,Z5243,Z1461,Z1461⟩,⟨Z2248,(R (R Z5862 u63 63) u127 127),Z2248,Z2248⟩,⟨(R u62 Z3189 62),Z7489,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨Z758,(R Z4741 u76 76),Z758,Z758⟩,⟨Z1712,Z5470,Z1712,Z1712⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6796 u28 28),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R (R Z4897 u63 63) u76 76) u127 127),Z1079,Z1079⟩,⟨(R u109 Z1911 109),(R Z5618 u112 112),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2772,Z6978,Z2772,Z2772⟩⟩,⟨⟨Z334,Z4088,Z334,Z334⟩,⟨(R Z1231 u84 84),Z5018,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨(R u57 Z2939 57),Z7239,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z602,(R Z4528 u112 112),Z602,Z602⟩,⟨Z1564,Z5265,Z1564,Z1564⟩,⟨Z2266,(R Z6409 u28 28),Z2266,Z2266⟩,⟨Z3323,Z7584,Z3323,Z3323⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4778 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1750,(R (R Z5498 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2566,(R Z6844 u28 28),Z2566,Z2566⟩,Z3550⟩⟩,⟨⟨⟨Z194,Z3826,Z194,Z194⟩,⟨Z1114,Z4934,Z1114,Z1114⟩,⟨(R u104 Z1961 104),(R Z5656 u112 112),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2812 126),(R Z7053 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4212,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1341,Z5051,Z1341,Z1341⟩,⟨Z2196,Z5783,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7309,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z669,Z4608,Z669,Z669⟩,⟨(R (R Z1629 u28 28) u64 64),Z5299,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6737 u74 74),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3378,Z7639,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z853 65),(R Z4826 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1771,Z1771⟩,⟨(R u116 Z2640 116),(R Z6889 u74 74),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,(R (R Z4852 u76 76) u112 112),Z961,Z961⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R (R (R Z5571 u63 63) u93 93) u112 112) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u116 Z2697 116),(R Z6922 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨(R u71 Z1158 71),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),(R (R Z5707 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,(R Z7098 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z503,Z4352,Z503,Z503⟩,⟨Z1386,(R Z5230 u93 93),Z1386,Z1386⟩,⟨Z2236,(R Z5844 u112 112),Z2236,Z2236⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7430,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4727 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5447 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,Z6775,Z2408,Z2408⟩,⟨Z3446,(R Z7737 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z4874 u76 76),Z1044,Z1044⟩,⟨(R u116 (R u104 Z1861 104) 116),Z5602,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z2744,Z6942,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z321 71),(R Z4016 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1197,(R (R Z5001 u63 63) u127 127),Z1197,Z1197⟩,⟨(R (R u104 Z2082 104) u112 112),Z5741,(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,⟨Z2913,Z7191,Z2913,Z2913⟩⟩,⟨⟨Z551,(R (R Z4466 u63 63) u127 127),Z551,Z551⟩,⟨Z1471,Z5247,Z1471,Z1471⟩,⟨Z2252,(R (R Z5868 u63 63) u127 127),Z2252,Z2252⟩,⟨(R (R u62 Z3194 62) u64 64),Z7508,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z771,(R Z4746 u76 76),Z771,Z771⟩,⟨Z1726,Z5475,Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z6808 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3515⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨Z1097,(R (R (R Z4903 u63 63) u76 76) u127 127),Z1097,Z1097⟩,⟨Z1931,(R Z5635 u112 112),Z1931,Z1931⟩,⟨(R u62 Z2781 62),Z6988,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4112,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5027,Z1235,Z1235⟩,⟨Z2157,(R Z5770 u112 112),Z2157,Z2157⟩,⟨(R u57 Z2943 57),(R Z7256 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4552 u63 63) u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1579 u63 63),Z5273,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2282,Z6714,Z2282,Z2282⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4783 u63 63) u76 76) u127 127),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1754,(R (R Z5508 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2585,Z6852,Z2585,Z2585⟩,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3830,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),Z4954,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z1966 104),(R Z5665 u112 112),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 Z2818 126),(R (R Z7058 u28 28) u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4232,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1362 u28 28),(R Z5208 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2213,(R (R Z5788 u63 63) u127 127),Z2213,Z2213⟩,⟨(R u57 Z3020 57),Z7325,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z687,(R Z4660 u112 112),Z687,Z687⟩,⟨Z1638,Z5304,Z1638,Z1638⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6741 u74 74),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3386,Z7674,Z3386,Z3386⟩⟩,⟨⟨Z864,(R (R Z4831 u76 76) u112 112),Z864,Z864⟩,⟨Z1790,(R Z5538 u93 93),Z1790,Z1790⟩,⟨(R u116 Z2645 116),(R Z6893 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32060 ok32060)
