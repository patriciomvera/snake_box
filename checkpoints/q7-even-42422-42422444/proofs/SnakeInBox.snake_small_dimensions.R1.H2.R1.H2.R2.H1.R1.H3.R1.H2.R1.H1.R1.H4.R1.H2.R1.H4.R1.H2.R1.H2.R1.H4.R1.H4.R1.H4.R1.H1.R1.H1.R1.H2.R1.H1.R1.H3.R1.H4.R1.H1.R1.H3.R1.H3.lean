import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32539 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837755296490520604) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651596) (lf 123156845821996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48934106488855) (lf 136353804124246) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 7231799298206673846292) (lf 7986798647) (lf 7986798647))) (node (node (lf 647185) (lf 7896161312436369653788) (lf 647185) (lf 647185)) (node (lf 105015642742935) (lf 8855473083357955145782) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832738461) (lf 1130534357481406472) (lf 14832738461) (lf 14832738461)) (node (lf 3178765) (lf 909828290133966874) (lf 3178765) (lf 3178765))) (node (node (lf 14563860617) (lf 102260621656104) (lf 14563860617) (lf 14563860617)) (node (lf 1597507) (lf 954868680159297600) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 1130525562998865952) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277119) (lf 1044943977549987910) (lf 3277119) (lf 3277119))) (node (node (lf 6375596055) (lf 7527091331768779194412) (lf 6375596055) (lf 6375596055)) (node (lf 1044953874094915720) (lf 8855464088253328293964) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7315497005) (lf 1130534363923857512) (lf 7315497005) (lf 7315497005)) (lf 3482023))) (node (node (node (lf 106663500726404) (lf 7822194192156302082076) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400999) (lf 7822257256844736544822) (lf 1400999) (lf 1400999)) (node (lf 66526963769431) (lf 8855464099248444571744) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531562716496056) (lf 8560009908611962896406) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (node (lf 2039993) (lf 105565599039546) (lf 2039993) (lf 2039993)) (node (lf 1585320401457348696) (lf 909804098797781004) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3227927) (lf 8191327234213792120864) (lf 3227927) (lf 3227927))) (node (node (lf 972878685320413320) (lf 954875276826345512) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 55531042086981) (lf 105560230543424) (lf 55531042086981) (lf 55531042086981)) (node (lf 8781695141208057757862) (lf 1130507971483648042) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 8781560015069509140550) (lf 3293511) (lf 3293511))) (node (node (lf 2886000675) (lf 9150422824656682041388) (lf 2886000675) (lf 2886000675)) (node (lf 59928551661581) (lf 8855401042256591503444) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 5534689831825006821388) (lf 16175194343) (lf 16175194343)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 8264961085922410414108) (lf 13221666949) (lf 13221666949)) (node (lf 11216124835161333628944) (lf 918834385582129206) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16711885013) (lf 9150666049822886068324) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 8781442895090918227990) (lf 2056429) (lf 2056429))) (node (node (lf 1220755) (lf 8855473069064303984668) (lf 1220755) (lf 1220755)) (node (lf 4094124077) (lf 8412679170193105797178) (lf 4094124077) (lf 4094124077)) (node (lf 7181475939) (lf 1130488178931875862) (lf 7181475939) (lf 7181475939)) (node (lf 3162407) (lf 828759099868315690) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 1008923970718318632) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 1116998268758081600) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860028456) (lf 1130525564072607792) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3473755)) (node (node (lf 10847144904496058220550) (lf 8265060173910305767468) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 16175145137) (lf 6272568601973985820684) (lf 16175145137) (lf 16175145137)) (lf 11543085063))) (node (node (node (lf 614411) (lf 7896071240443822080028) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 8486466144289054965814) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 138002266234954) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 8560181045397803286550) (lf 3252619) (lf 3252619))) (node (node (lf 10256777044238822162438) (lf 1116987273641295912) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35738356260913) (lf 1035930175990972474) (lf 35738356260913) (lf 35738356260913)) (node (lf 13134604257418382426180) (lf 1130507970409906202) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440941) (lf 7969885249331675054128) (lf 3440941) (lf 3440941))) (node (node (lf 88521223348365) (lf 1035953265466703912) (lf 88521223348365) (lf 88521223348365)) (node (lf 14564253893) (lf 8855401037858544992332) (lf 14564253893) (lf 14564253893)) (node (lf 61030076801067) (lf 1130531062570352702) (lf 61030076801067) (lf 61030076801067)) (lf 3457383)) (node (node (lf 10994520700901422022666) (lf 8412679162496524402732) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14430134419) (lf 8412724221582542372950) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635)) (lf 1035945568885194763)))) (node (node (node (node (lf 155659) (lf 963856087935942684) (lf 155659) (lf 155659)) (node (lf 97318390292621) (lf 125355869110316) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 125351439925338) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 8781695095570539806740) (lf 16712130743) (lf 16712130743))) (node (node (lf 9961593097067841011718) (lf 8486457122796149047324) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9076653869361651925142) (lf 131953610063926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034719) (lf 1130485979237498892) (lf 53332690034719) (lf 53332690034719)) (node (lf 3293453) (lf 8560262112390119358490) (lf 3293453) (lf 3293453))) (node (node (lf 12416360585) (lf 1080966172666970152) (lf 12416360585) (lf 12416360585)) (node (lf 5570617411) (lf 954868681233039424) (lf 5570617411) (lf 5570617411)) (node (lf 135805324288199) (lf 101166210785318) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408193) (lf 999917876880851032) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 8412535047308448284716) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979639883) (lf 8855473095452583051340) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676941) (lf 828753600028393480) (lf 15906676941) (lf 15906676941)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 8412490002516081475612) (lf 4630585349) (lf 4630585349)) (node (lf 1958055) (lf 8486340043499488362550) (lf 1958055) (lf 1958055)) (node (lf 123709622509781) (lf 9150621011627589025888) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007707) (lf 7010528442413815775254) (lf 1007707) (lf 1007707))) (node (node (lf 10403111059) (lf 1080949679992815644) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 8486421110491804434490) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321437) (lf 1130534357749841932) (lf 15101321437) (lf 15101321437)) (node (lf 3195163) (lf 8560054953404329705510) (lf 3195163) (lf 3195163))) (node (node (lf 50031738740763) (lf 112157300195368) (lf 50031738740763) (lf 50031738740763)) (node (lf 11953940565911115702276) (lf 8486511185782886891584) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1908841) (lf 1130522265135022122) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 1400995) (lf 7896071249239915102252) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601103884) (lf 1026937269984641108) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129856913457) (lf 6272559594774731063308) (lf 62129856913457) (lf 62129856913457)) (lf 3539325))) (node (node (node (lf 319495) (lf 7084387479601361141788) (lf 319495) (lf 319495)) (node (lf 131954281685164) (lf 8855355989767643299894) (lf 131954281685164) (lf 131954281685164)) (node (lf 2040025) (lf 15435907174) (lf 2040025) (lf 2040025)) (node (lf 1941725) (lf 7305766419586253045782) (lf 1941725) (lf 1941725))) (node (node (lf 14295408787) (lf 131951865233436) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 1008908577555562554) (lf 4094009373) (lf 4094009373)) (node (lf 15369789635) (lf 1130500273559961622) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 1044936280029069354) (lf 3309863) (lf 3309863))) (node (node (lf 33537319477269) (lf 1080981565829988392) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687948871) (lf 136352327729216) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 138001461477438) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)) (node (node (lf 15503646887) (lf 8855355984270085161004) (lf 15503646887) (lf 15503646887)) (node (lf 1974477) (lf 9150621005030519259220) (lf 1974477) (lf 1974477)) (node (lf 958547) (lf 7305586270103599759372) (lf 958547) (lf 958547)) (lf 1008906378532012043))) (node (node (node (lf 80999653353768227677749252) (lf 8486367050803601473564) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 1130485978969063432) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 8781623039076013375510) (lf 3350935) (lf 3350935))) (node (node (lf 14429642899) (lf 954863182198259752) (lf 14429642899) (lf 14429642899)) (node (lf 1441187619047702560) (lf 131953878499386) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906676933) (lf 1130525562596212762) (lf 15906676933) (lf 15906676933)) (node (lf 3178801) (lf 8560262124484747264048) (lf 3178801) (lf 3178801))) (node (node (lf 990879889489084564) (lf 15301640232) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1908935) (lf 1026932871938129996) (lf 1908935) (lf 1908935)) (node (lf 109412288176133265261609002) (lf 1130534361507938372) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3391851)) (node (node (lf 12550774955) (lf 117659287601196) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726248130400632900) (lf 123159664394326) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056371) (lf 8560081960708442816524) (lf 2056371) (lf 2056371)) (lf 1080987063388209163)))) (node (node (node (node (lf 548883) (lf 85769020833820) (lf 548883) (lf 548883)) (node (lf 15906250925) (lf 1080958476085968940) (lf 15906250925) (lf 15906250925)) (node (lf 8191327264458147414166) (lf 15435874394) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 6272613643467817746454) (lf 2039929) (lf 2039929))) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (node (lf 12953526455) (lf 7896071256936496496698) (lf 12953526455) (lf 12953526455)) (node (lf 12913148743045081579550) (lf 1130494775330652172) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260687) (lf 855785095008075808) (lf 3260687) (lf 3260687))) (node (node (lf 14563942537) (lf 963875879145439272) (lf 14563942537) (lf 14563942537)) (node (lf 15235326147) (lf 8265105220901695832128) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 1130512369261789222) (lf 131407143526567) (lf 131407143526567)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 7527109346167288709164) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291233317385855918090) (lf 13691076684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1957999) (lf 882806691161735176) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 9150359765465805717532) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 7527136373262611120182) (lf 35737416605737) (lf 35737416605737)) (node (lf 136904298930391) (lf 131956428636256) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007709) (lf 8781415873493153955862) (lf 1007709) (lf 1007709))) (node (node (lf 14161240211) (lf 1008892085552283676) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 954865381624414266) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248821471) (lf 1130494775867523092) (lf 17248821471) (lf 17248821471)) (node (lf 3375389) (lf 882806693175001126) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 963886874261880872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182403) (lf 8486529200181396406336) (lf 125908377182403) (lf 125908377182403)) (node (lf 66528037642343) (lf 101166881873968) (lf 66528037642343) (lf 66528037642343)) (lf 3391829)) (node (node (lf 1876131) (lf 8486367059599694495788) (lf 1876131) (lf 1876131)) (node (lf 13758980237) (lf 8412724220483030745172) (lf 13758980237) (lf 13758980237)) (node (lf 1657386792527921200) (lf 7231790286609372577804) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 10469212171))) (node (node (node (lf 1188959098322862084) (lf 837755298638151708) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1499315) (lf 8265096208204882935862) (lf 1499315) (lf 1499315)) (node (lf 52232909905995) (lf 1117024657037197418) (lf 52232909905995) (lf 52232909905995)) (node (lf 17249018049) (lf 8781505945485701529622) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 864785690750451752) (lf 14295408773) (lf 14295408773)) (node (lf 1432179870104240158) (lf 8412724206189379584058) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1035953273856082082) (lf 1130514567211335702) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457321) (lf 882806693846089776) (lf 3457321) (lf 3457321))) (node (node (lf 85837127663781805736280084) (lf 7114276904) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504854511622) (lf 954875278302806092) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175145189) (lf 127555697860712) (lf 16175145189) (lf 16175145189)) (lf 3514795)) (node (node (lf 57727112241161) (lf 954857685043019820) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 14227947604) (lf 5839167571) (lf 5839167571)) (node (lf 974899) (lf 6493947545257412608012) (lf 974899) (lf 974899)) (lf 1080966172666970123))) (node (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (node (lf 65425170161703) (lf 8412724203990356328502) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241820749) (lf 1130496974085505032) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 10805764245) (lf 1035927976698888232) (lf 10805764245) (lf 10805764245)) (node (lf 141300197744801) (lf 8265060184905422045248) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029942616135) (lf 1130496975696117792) (lf 61029942616135) (lf 61029942616135)) (node (lf 3424567) (lf 909831590682116158) (lf 3424567) (lf 3424567))) (node (node (lf 2214846491) (lf 15435874344) (lf 2214846491) (lf 2214846491)) (node (lf 1777861) (lf 13690945612) (lf 1777861) (lf 1777861)) (node (lf 7315742821) (lf 1130534361642156102) (lf 7315742821) (lf 7315742821)) (lf 3162479)) (node (node (lf 33538393350187) (lf 94565114265644) (lf 33538393350187) (lf 33538393350187)) (node (lf 990910679573217476) (lf 8855473100950141190230) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1126035161941164210) (lf 7453340366678639755276) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 15435874315)))) (node (node (node (node (lf 1597573) (lf 6715389547731715719196) (lf 1597573) (lf 1597573)) (node (lf 1450155) (lf 131952938975276) (lf 1450155) (lf 1450155)) (node (lf 9076798001593970114710) (lf 16107044954) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693419988130267224) (lf 7231844335302459260950) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1543675923) (lf 8486466129995403804700) (lf 1543675923) (lf 1543675923)) (node (lf 136902151184567) (lf 8486367067296275890234) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827030) (lf 101164466003980) (lf 1827030) (lf 1827030)) (node (lf 3195157) (lf 1044936279357980704) (lf 3195157) (lf 3195157))) (node (node (lf 972865490509791368) (lf 105560230330408) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 8855401031261475225664) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1130531060959739942) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 8191246185913173721150) (lf 3162439) (lf 3162439))) (node (node (lf 123708011454621) (lf 8412553061706957799468) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663170) (lf 963886874530332756) (lf 1663170) (lf 1663170)) (node (lf 1648379043718709350) (lf 999900281473581064) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 7527091322972686172188) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446953) (lf 8412580088802280210486) (lf 62126769446953) (lf 62126769446953)) (node (lf 16711885015) (lf 126459138850916) (lf 16711885015) (lf 16711885015)) (node (lf 892989) (lf 7305703369191469744150) (lf 892989) (lf 892989))) (node (node (lf 10182981046450943836164) (lf 1026906484061798428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1126004372998078634) (lf 8855392020763685584954) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 17248821409) (lf 1130514567077117972) (lf 17248821409) (lf 17248821409)) (node (lf 3178785) (lf 999900283486847014) (lf 3178785) (lf 3178785))) (node (node (lf 12483526811) (lf 116555346772008) (lf 12483526811) (lf 12483526811)) (node (lf 14295801989) (lf 1035933474525855808) (lf 14295801989) (lf 14295801989)) (node (lf 62129454227497) (lf 1130507971886301232) (lf 62129454227497) (lf 62129454227497)) (lf 3277145)) (node (node (lf 125355869618308) (lf 105564659515436) (lf 125355869618308) (lf 125355869618308)) (node (lf 8707854107422429315212) (lf 123159530176596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194289) (lf 8191020978444014092300) (lf 16175194289) (lf 16175194289)) (lf 864785690750451719))) (node (node (node (lf 1122437) (lf 9150422815860589019164) (lf 1122437) (lf 1122437)) (node (lf 12550856883) (lf 8855392018564662329398) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961290) (lf 137998105485324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1157561459784024256) (lf 8560172038198548529174) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14295474325) (lf 1008900880973791272) (lf 14295474325) (lf 14295474325)) (node (lf 12953575607) (lf 1026922976736215098) (lf 12953575607) (lf 12953575607)) (node (lf 59930162520133) (lf 1130494776270176282) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244331) (lf 999900284157935664) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397525) (lf 123152416636968) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503909063) (lf 963882476483821644) (lf 15503909063) (lf 15503909063)) (node (lf 61030211084331) (lf 1130512370872401982) (lf 61030211084331) (lf 61030211084331)) (lf 3457381)) (node (node (lf 1333122667058085896) (lf 954857686116761644) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 14430150867) (lf 1026938369496268886) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 8560009903114404757516) (lf 679987) (lf 679987)) (lf 12885426187))) (node (node (node (lf 112160656171140) (lf 8412634117704157593628) (lf 112160656171140) (lf 112160656171140)) (node (lf 101717107957911) (lf 8486529194683838267446) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305037) (lf 1130512367248523272) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 8560054946807259938842) (lf 3227913) (lf 3227913))) (node (node (lf 10805764233) (lf 12214255656) (lf 10805764233) (lf 10805764233)) (node (lf 1153027620231119024) (lf 8855355995265201438784) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 61029808365607) (lf 1130511269347491872) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440955) (lf 1071961177267748926) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 16107044904) (lf 2080595991) (lf 2080595991)) (node (lf 1908953) (lf 9150593979034708475980) (lf 1908953) (lf 1908953)) (node (lf 7584194637) (lf 1130534361910591562) (lf 7584194637) (lf 7584194637)) (lf 3342703)) (node (node (lf 59926672416781) (lf 8412724198492798189612) (lf 59926672416781) (lf 59926672416781)) (node (lf 990910679573102740) (lf 1117010363385987158) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023543) (lf 8781695091172493295628) (lf 2023543) (lf 2023543)) (lf 16643981319))))) (node (node (node (node (node (lf 155653) (lf 864776894657396764) (lf 155653) (lf 155653)) (node (lf 11068532865973856059404) (lf 1026915280154820652) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 52232641372183) (lf 1026943867054456922) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7305586274501646270484) (lf 7986667575) (lf 7986667575))) (node (node (lf 253963) (lf 954848888949997596) (lf 253963) (lf 253963)) (node (lf 135801968320663) (lf 126456051843126) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008927826794610844) (lf 666609718516678668) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3195149) (lf 972878684917268506) (lf 3195149) (lf 3195149))) (node (node (lf 14564139159) (lf 1008908577555300392) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 8265096213702441074752) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 1130534359092019232) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 1071965575314260038) (lf 3309887) (lf 3309887))) (node (node (lf 6375858207) (lf 7822239236948668891180) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 9150611993433217990732) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 5460866824533992112136) (lf 16175177957) (lf 16175177957)) (lf 3359091))) (node (node (node (lf 1089541) (lf 7895981168451274506268) (lf 1089541) (lf 1089541)) (node (lf 1564843) (lf 837769592289312822) (lf 1564843) (lf 1564843)) (node (lf 66526963769429) (lf 125359358771296) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058409375531192) (lf 8781370837496880168982) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10403094675) (lf 1008892084881145884) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 7822338323837052616762) (lf 16711688377) (lf 16711688377)) (node (lf 12986944728738600517664) (lf 1130514566540247052) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3277079) (lf 8560262115688654241824) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 963882476215304232) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 1116998268757950528) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076843046387410583718) (lf 1130511270018580522) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 8781650087062056714310) (lf 3342663) (lf 3342663))) (node (node (lf 3422871587) (lf 102266124582956) (lf 3422871587) (lf 3422871587)) (node (lf 12249124504285601153092) (lf 9150548947436481200212) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16108085478) (lf 5682263784414951669772) (lf 16108085478) (lf 16108085478)) (lf 3441021))) (node (node (node (lf 1613957) (lf 8412535038512355262492) (lf 1613957) (lf 1613957)) (node (lf 16174686381) (lf 8265060179407863906358) (lf 16174686381) (lf 16174686381)) (node (lf 16711950553) (lf 131956697071716) (lf 16711950553) (lf 16711950553)) (node (lf 2056413) (lf 855785094336987158) (lf 2056413) (lf 2056413))) (node (node (lf 14295408787) (lf 126454307012636) (lf 14295408787) (lf 14295408787)) (node (lf 4094124061) (lf 8855401027962940342330) (lf 4094124061) (lf 4094124061)) (node (lf 6778806307) (lf 1130491477466808342) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 855785095679164458) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 1026938369496236072) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670172895966150788) (lf 12885770304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789404901) (lf 1044931878828441648) (lf 132506789404901) (lf 132506789404901)) (lf 3490139)) (node (node (lf 10847144912192706764806) (lf 8412634126500250615852) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7449731143) (lf 125358553464916) (lf 7449731143) (lf 7449731143)) (node (lf 17248952497) (lf 6493929530858903093260) (lf 17248952497) (lf 17248952497)) (lf 11543085067))) (node (node (node (lf 1155085) (lf 864776896402423836) (lf 1155085) (lf 1155085)) (node (lf 1466517) (lf 963870382929657910) (lf 1466517) (lf 1466517)) (node (lf 6510321755) (lf 138003608412254) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 8781541974282720559126) (lf 3260675) (lf 3260675))) (node (node (lf 10256777044239291965446) (lf 11543085096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356162593) (lf 126456320278586) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418583777348) (lf 1130511268944838682) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3457325) (lf 8560181059691454447664) (lf 3457325) (lf 3457325))) (node (node (lf 121506840682645) (lf 125351439925288) (lf 121506840682645) (lf 121506840682645)) (node (lf 15637995717) (lf 9150548943038434689100) (lf 15637995717) (lf 15637995717)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (lf 3309929)) (node (node (lf 10994736873683535806474) (lf 963864885371519020) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1744981) (lf 8486511197877514797142) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 8191120057635816423436) (lf 2023603) (lf 2023603)) (lf 14362001419)))) (node (node (node (node (lf 286731) (lf 1008892084880736284) (lf 286731) (lf 286731)) (node (lf 11611234445) (lf 1035922479409578028) (lf 11611234445) (lf 11611234445)) (node (lf 122609976631495) (lf 1080989262411497562) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 5903651740395191353366) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957193) (lf 954848890023739420) (lf 1140957193) (lf 1140957193)) (node (lf 9076626847213796245654) (lf 136351656640566) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 1130488178260787212) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 828753601639006240) (lf 3162383) (lf 3162383))) (node (node (lf 14563844233) (lf 12482723880) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 8855392024062220468288) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 101166210834470) (lf 135805324288167) (lf 135805324288167)) (node (lf 3440961) (lf 1044953873154637912) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293649) (lf 8855256905078282829868) (lf 53330676293649) (lf 53330676293649)) (node (lf 58829979607107) (lf 126457528238156) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 828755799051681800) (lf 15906676909) (lf 15906676909)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 8486276978811053899804) (lf 1409392645) (lf 1409392645)) (node (lf 1958079) (lf 837769593363054646) (lf 1958079) (lf 1958079)) (node (lf 14564384981) (lf 126458870415456) (lf 14564384981) (lf 14564384981)) (node (lf 1007675) (lf 7305676347593705472022) (lf 1007675) (lf 1007675))) (node (node (lf 12013723795) (lf 10469720092) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115739) (lf 918836585679126586) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025212065) (lf 1130485979774369812) (lf 123710025212065) (lf 123710025212065)) (node (lf 3244315) (lf 828759099599880230) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 1080976068271767592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14295802051) (lf 1008911876761583680) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243941) (lf 1130525563669954602) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 1466531) (lf 864785692495446060) (lf 1466531) (lf 1466531)) (node (lf 13758980293) (lf 116555346821204) (lf 13758980293) (lf 13758980293)) (node (lf 1657386792662171752) (lf 6493920523659648335884) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3383707))) (node (node (node (lf 581639) (lf 7527109337371195686940) (lf 581639) (lf 581639)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189259) (lf 9150666050922397696102) (lf 52233044189259) (lf 52233044189259)) (node (lf 140754267504860) (lf 7969849206241004863510) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 1286293) (lf 136349911810076) (lf 1286293) (lf 1286293)) (node (lf 1564735) (lf 1035930175722438714) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 138001058545686) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 1071957877793341482) (lf 3326247) (lf 3326247))) (node (node (lf 33537319477261) (lf 1117010363385823272) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027664488512300269574) (lf 954875277229064268) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 138001998348358) (lf 16175145191) (lf 16175145191)) (lf 3408225)) (node (node (lf 126456052375714) (lf 9150503889449974857772) (lf 126456052375714) (lf 126456052375714)) (node (lf 16175079629) (lf 126458065109076) (lf 16175079629) (lf 16175079629)) (node (lf 1007735) (lf 7453160222693544607756) (lf 1007735) (lf 1007735)) (lf 1080963973643681803))) (node (node (node (lf 81000833945388945089052676) (lf 864776897476165660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307680295) (lf 1008906378532306998) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510321749) (lf 1130488177992351752) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 8781650060673777647638) (lf 3449251) (lf 3449251))) (node (node (lf 14429905047) (lf 963870381587218472) (lf 14429905047) (lf 14429905047)) (node (lf 11806208975238779502624) (lf 136351925076026) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1062977070778040516) (lf 1130531060154433562) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244337) (lf 8781695110963702595632) (lf 3244337) (lf 3244337))) (node (node (lf 990879889489084556) (lf 126450951569448) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1630345) (lf 112157300310092) (lf 1630345) (lf 1630345)) (node (lf 109412288167125515646877738) (lf 1130514570432561222) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441003)) (node (node (lf 102815948431523) (lf 1008900880974168108) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726248130400632852) (lf 8855464093750886432854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1859795) (lf 909828289194442764) (lf 1859795) (lf 1859795)) (lf 15033171979)))) (node (node (node (node (lf 548899) (lf 1080949679992406044) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 1116987273641803820) (lf 130304007577741) (lf 130304007577741)) (node (lf 9076798002144061571222) (lf 131948912394330) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 6493974572352735019030) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3288473609) (lf 963856088204754972) (lf 3288473609) (lf 3288473609)) (node (lf 1515703) (lf 864793389076840506) (lf 1515703) (lf 1515703)) (node (lf 15034212566) (lf 765688910721662988) (lf 15034212566) (lf 15034212566)) (node (lf 3293455) (lf 891813892027105312) (lf 3293455) (lf 3293455))) (node (node (lf 14564139169) (lf 105559156588584) (lf 14564139169) (lf 14564139169)) (node (lf 13624729795) (lf 8412679173491640680512) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 1130514568285077542) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178821) (lf 1071984267011932264) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225552) (lf 7822257251347178405932) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856929895) (lf 891813890416492552) (lf 62129856929895) (lf 62129856929895)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 94568469331996) (lf 10000343173) (lf 10000343173)) (node (lf 62125695672361) (lf 7822284278442500816950) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 136354475212896) (lf 15101272279) (lf 15101272279)) (node (lf 1007677) (lf 828759098526138390) (lf 1007677) (lf 1007677))) (node (node (lf 7748434236364146507923) (lf 8855446047466539712540) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 8265096210403906191418) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321377) (lf 1130496974890811412) (lf 15101321377) (lf 15101321377)) (node (lf 3391773) (lf 891813892429758502) (lf 3391773) (lf 3391773))) (node (node (lf 102814874558611) (lf 1008922871206674472) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295867589) (lf 1026926275271098432) (lf 14295867589) (lf 14295867589)) (node (lf 62129454243881) (lf 101166881923120) (lf 62129454243881) (lf 62129454243881)) (lf 3424597)) (node (node (lf 1417349) (lf 864785693569187884) (lf 1417349) (lf 1417349)) (node (lf 13758931085) (lf 8486511196778003169364) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 7305577262904345001996) (lf 16175194349) (lf 16175194349)) (lf 102258474024971))) (node (node (node (lf 9740061023700435124228) (lf 8264979100320919928860) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1532083) (lf 8412670160794827784246) (lf 1532083) (lf 1532083)) (node (lf 52232909905947) (lf 16107044970) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248952545) (lf 7305793441184017317910) (lf 17248952545) (lf 17248952545))) (node (node (lf 1745045) (lf 918828887084204072) (lf 1745045) (lf 1745045)) (node (lf 1432179320012849182) (lf 1008908578226700346) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 1876069) (lf 1130525562327777302) (lf 1876069) (lf 1876069)) (node (lf 3522857) (lf 891813893100847152) (lf 3522857) (lf 3522857))) (node (node (lf 85837127663781805736280076) (lf 737320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768159698950) (lf 8855392030659290234956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016101) (lf 138004280049768) (lf 16712016101) (lf 16712016101)) (lf 3375461)) (node (node (lf 57727649128457) (lf 8265096202707324796972) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107603027) (lf 9150666041026793046100) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 828747003226963980) (lf 1007715) (lf 1007715)) (lf 12482723851))) (node (node (node (lf 112710479093893) (lf 7822338307344378200092) (lf 112710479093893) (lf 112710479093893)) (node (lf 65425170161687) (lf 8486511180285328752694) (lf 65425170161687) (lf 65425170161687)) (node (lf 6241820701) (lf 1130500272620437512) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 8560009910810986151962) (lf 3383707) (lf 3383707))) (node (node (lf 10134659209) (lf 100062672109608) (lf 10134659209) (lf 10134659209)) (node (lf 106115288670369) (lf 8412634137495366893632) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 1130500274231050272) (lf 61029942616103) (lf 61029942616103)) (node (lf 3522871) (lf 972881985465417790) (lf 3522871) (lf 3522871))) (node (node (lf 2214846487) (lf 131948912394280) (lf 2214846487) (lf 2214846487)) (node (lf 1908933) (lf 8412724216084984234060) (lf 1908933) (lf 1908933)) (node (lf 7315742797) (lf 1130522267282505802) (lf 7315742797) (lf 7315742797)) (lf 3244399)) (node (node (lf 26941055131661) (lf 1080958476085837868) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217428) (lf 9150621006130030886998) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991349) (lf 7969903243938975268876) (lf 991349) (lf 991349)) (lf 131948912394251)))) (node (node (node (node (lf 1335443) (lf 6862963500321660567580) (lf 1335443) (lf 1335443)) (node (lf 1450151) (lf 136350985551916) (lf 1450151) (lf 1450151)) (node (lf 1777753) (lf 16643981402) (lf 1777753) (lf 1777753)) (node (lf 1153058410315186392) (lf 7305631311597431685142) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812111379) (lf 963856089278496796) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 864793390150582330) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1130507969470382092) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 1071957877122252832) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320429716) (lf 1080969471201902632) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 9150548936441364922432) (lf 15235375299) (lf 15235375299)) (node (lf 135805189808295) (lf 1130534359494672422) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211591) (lf 8191327250706466537534) (lf 3211591) (lf 3211591))) (node (node (lf 15101075617) (lf 8486340038001930223660) (lf 15101075617) (lf 15101075617)) (node (lf 1679437) (lf 8412679184486756958292) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995278) (lf 1044936277747367944) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3219847))) (node (node (node (lf 1155205) (lf 7822239228152575868956) (lf 1155205) (lf 1155205)) (node (lf 11215908654132547092496) (lf 8486367065097252634678) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101272277) (lf 1080989262411546724) (lf 15101272277) (lf 15101272277)) (node (lf 761917) (lf 7453277321781414592534) (lf 761917) (lf 761917))) (node (node (lf 1243039678052057092) (lf 8855464061865049227292) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1126004372998078618) (lf 116560715481146) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9445746397716005191840) (lf 1130522263658627092) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211553) (lf 1044936279760633894) (lf 3211553) (lf 3211553))) (node (node (lf 102265051635858) (lf 1080980466318344232) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369543813) (lf 8855473088855513284672) (lf 15369543813) (lf 15369543813)) (node (lf 66527500738601) (lf 1130512369932877872) (lf 66527500738601) (lf 66527500738601)) (lf 3359067)) (node (node (lf 1368103) (lf 7822338316140471222316) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 8486529211176512684116) (lf 5302214727) (lf 5302214727)) (node (lf 16175177961) (lf 8559955859918876213260) (lf 16175177961) (lf 16175177961)) (lf 864785690750451723))) (node (node (node (lf 106507) (lf 102265050841116) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 116560447045686) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961242) (lf 137998776573974) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162371) (lf 8781532967083465801750) (lf 3162371) (lf 3162371))) (node (node (lf 1237015) (lf 1035922479140667432) (lf 1237015) (lf 1237015)) (node (lf 12819325111) (lf 8855464078357723643962) (lf 12819325111) (lf 12819325111)) (node (lf 59930430971973) (lf 1130496975293464602) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260715) (lf 1044936280431722544) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397517) (lf 1080987063388209192) (lf 88521223397517) (lf 88521223397517)) (node (lf 127008023044291) (lf 8265105227498765598796) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930565173291) (lf 1130514569895690302) (lf 59930565173291) (lf 59930565173291)) (lf 3506533)) (node (node (lf 1333122667527872520) (lf 8855392013067104190508) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 14295916739) (lf 117654858448982) (lf 14295916739) (lf 14295916739)) (node (lf 111830139851395718072385586) (lf 828753600296828940) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13690830859))) (node (node (node (lf 112161729912964) (lf 918820093004709916) (lf 112161729912964) (lf 112161729912964)) (node (lf 105015777091735) (lf 1026920777712959542) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 1130514566271811592) (lf 15101304989) (lf 15101304989)) (node (lf 3260681) (lf 828759098794573850) (lf 3260681) (lf 3260681))) (node (node (lf 12416458903) (lf 864793387331960872) (lf 12416458903) (lf 12416458903)) (node (lf 1153027620231119008) (lf 9150503900445091135552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 65428391780391) (lf 1130512368859136032) (lf 65428391780391) (lf 65428391780391)) (node (lf 3522875) (lf 909834889216999492) (lf 3522875) (lf 3522875))) (node (node (lf 4228112411) (lf 16643981352) (lf 4228112411) (lf 4228112411)) (node (lf 1777801) (lf 123158993305676) (lf 1777801) (lf 1777801)) (node (lf 7584194605) (lf 1130534362850115672) (lf 7584194605) (lf 7584194605)) (lf 3408241)) (node (node (lf 11068316686594672508940) (lf 8486511174787770613804) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1761367) (lf 14362165334) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 5903633724897170210836) (lf 8121147495) (lf 8121147495)) (lf 16643981323))))) (node (node (node (node (node (lf 286725) (lf 918820090991149084) (lf 286725) (lf 286725)) (node (lf 11068532865974057410572) (lf 8855464070661142249516) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 122610110881991) (lf 123152416637018) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130791) (lf 8781325800401094754324) (lf 16712130791) (lf 16712130791))) (node (node (lf 647179) (lf 8265096193911231774748) (lf 647179) (lf 647179)) (node (lf 7010591510958326464662) (lf 1080963973644107830) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 666609718919331852) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1044936278955327514) (lf 3244301) (lf 3244301))) (node (node (lf 10805747849) (lf 1035930175722176552) (lf 10805747849) (lf 10805747849)) (node (lf 5033730115) (lf 8412670166292385923136) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 1130496976098770982) (lf 128108608643239) (lf 128108608643239)) (node (lf 3350935) (lf 999910180299456586) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 7896026213243641315372) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 125358016593996) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 828747002958528520) (lf 16175177933) (lf 16175177933)) (lf 3391859))) (node (node (node (lf 872488965) (lf 774704903854850076) (lf 872488965) (lf 872488965)) (node (lf 1958059) (lf 8264979114614571089974) (lf 1958059) (lf 1958059)) (node (lf 1549291054346977364) (lf 1035951066711900256) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2056315) (lf 828753600967917590) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 1026906483659063324) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8265060181606887161914) (lf 1531963) (lf 1531963)) (node (lf 1585320401457348640) (lf 972854493581082636) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3293463) (lf 8781695102167609573408) (lf 3293463) (lf 3293463))) (node (node (lf 32437539397651) (lf 1008918473160097832) (lf 32437539397651) (lf 32437539397651)) (node (lf 11953868503918561476612) (lf 12885639232) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9076870068535266164902) (lf 1130512369530224682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443)) (node (node (lf 6644097059) (lf 7527136367765052981292) (lf 6644097059) (lf 6644097059)) (node (lf 12249124504285601153036) (lf 117661971955796) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385)) (lf 3473789))) (node (node (node (lf 73735) (lf 8486322014807327686684) (lf 73735) (lf 73735)) (node (lf 16174817457) (lf 8412634131997808754742) (lf 16174817457) (lf 16174817457)) (node (lf 1843417) (lf 136354743648356) (lf 1843417) (lf 1843417)) (node (lf 2105581) (lf 1071957876451164182) (lf 2105581) (lf 2105581))) (node (node (lf 10537312403) (lf 1080949679992946716) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 9150548933142830039098) (lf 4362575917) (lf 4362575917)) (node (lf 7181492323) (lf 1130494776001740822) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 909828291207708714) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 1035945568885194792) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9150666030031676768320) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 1130531061630828592) (lf 136904835916005) (lf 136904835916005)) (lf 3539291)) (node (node (lf 10847144912192639614982) (lf 8486421102795223040044) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449862223) (lf 1035944469642133588) (lf 7449862223) (lf 7449862223)) (node (lf 9445818464107210014896) (lf 7010438364923710062604) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 837769590141796359))) (node (node (node (lf 24740152582149) (lf 8265006121918684200988) (lf 24740152582149) (lf 24740152582149)) (node (lf 1515669) (lf 8855401025763917086774) (lf 1515669) (lf 1515669)) (node (lf 6241869909) (lf 1130480481410842632) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 8560199059796312801302) (lf 3285391) (lf 3285391))) (node (node (lf 84023517546408279781031942) (lf 837769590141796392) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738221944865) (lf 1080966172667363386) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676963) (lf 1130512368456482842) (lf 15906676963) (lf 15906676963)) (node (lf 3506477) (lf 8781541988576371720240) (lf 3506477) (lf 3506477))) (node (node (lf 121506840682637) (lf 1080989262411497512) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277897) (lf 117661435084876) (lf 13356277897) (lf 13356277897)) (node (lf 58830516477995) (lf 1130514570298343492) (lf 58830516477995) (lf 58830516477995)) (lf 3342697)) (node (node (lf 10994736881380184383498) (lf 8855401020266358947884) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 51133264076869) (lf 1008923971389489238) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056419) (lf 8560054939110678544396) (lf 2056419) (lf 2056419)) (lf 125351037190155)))) (node (node (node (node (lf 548875) (lf 1026906483658653724) (lf 548875) (lf 548875)) (node (lf 15906218155) (lf 8855473077860397006892) (lf 15906218155) (lf 15906218155)) (node (lf 122609976533143) (lf 15301640282) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 7010456384819777716246) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731789) (lf 8855392004271011168284) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651826838) (lf 7527136375461634375738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756454942) (lf 720652914447876108) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211535) (lf 828759099197227040) (lf 3211535) (lf 3211535))) (node (node (lf 14564139157) (lf 918839882200645672) (lf 14564139157) (lf 14564139157)) (node (lf 13624713411) (lf 9150539929242110165056) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 138001058676774) (lf 128108608413863) (lf 128108608413863)) (node (lf 3473729) (lf 1071975470918910040) (lf 3473729) (lf 3473729))) (node (node (lf 10625612834976808796176) (lf 100067101294636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 99739700883462732043010058) (lf 1080976068272013388) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906480301) (lf 828759097586614280) (lf 15906480301) (lf 15906480301)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 774704904928591900) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176731369638) (lf 8855274924974350483510) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 136903762043093) (lf 1080987063388291168) (lf 136903762043093) (lf 136903762043093)) (node (lf 2056379) (lf 7453250300183650320406) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 8412724189696705167388) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 112162668904506) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321433) (lf 1130488178797658132) (lf 15101321433) (lf 15101321433)) (node (lf 3277083) (lf 8781442903887011250214) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 1117004865827602472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 8855446067257749012544) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 1130531061228175402) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)) (node (node (lf 1859747) (lf 8265006130714777223212) (lf 1859747) (lf 1859747)) (node (lf 14832738507) (lf 1117009263874228308) (lf 14832738507) (lf 14832738507)) (node (lf 13577312605488510992432) (lf 828743704692031500) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 85764591550475))) (node (node (node (lf 1122313) (lf 7822257242551085383708) (lf 1122313) (lf 1122313)) (node (lf 3691405347) (lf 7896161326730020814902) (lf 3691405347) (lf 3691405347)) (node (lf 52233044189211) (lf 131956831289446) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018097) (lf 8191210135125922136086) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295474325) (lf 819749693805658152) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244535) (lf 102261695660090) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1130507970141470742) (lf 15504007363) (lf 15504007363)) (node (lf 3375401) (lf 8781695107665167712298) (lf 3375401) (lf 3375401))) (node (node (lf 51129505521677) (lf 14362001448) (lf 51129505521677) (lf 51129505521677)) (node (lf 12027736546106338197510) (lf 8265096220299510841420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 138002266783818) (lf 16712016103) (lf 16712016103)) (lf 3440993)) (node (node (lf 26940786663433) (lf 112161729380396) (lf 26940786663433) (lf 26940786663433)) (node (lf 1974497) (lf 1080980466318524500) (lf 1974497) (lf 1974497)) (node (lf 974947) (lf 8781325796003048243212) (lf 974947) (lf 974947)) (lf 12214255627))) (node (node (node (lf 81000834017446539126980612) (lf 8855301932278463594524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680279) (lf 1026920777310224438) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510321741) (lf 1130491476527284232) (lf 6510321741) (lf 6510321741)) (node (lf 3482023) (lf 8781695096670051434518) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145171) (lf 1008906378532012072) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187618913386528) (lf 7822338327135587500096) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1892455) (lf 1130534358689366042) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 882809992917844030) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 1080990361923141672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14564253833) (lf 1080976068271882316) (lf 14564253833) (lf 14564253833)) (node (lf 1941613) (lf 1130525565549002822) (lf 1941613) (lf 1941613)) (lf 3457387)) (node (node (lf 102266125508770) (lf 1026915279752085548) (lf 102266125508770) (lf 102266125508770)) (node (lf 102762974726246480931749908) (lf 9150611998930776129622) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 1044936278015803404) (lf 1859763) (lf 1859763)) (lf 15301640199)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548240924) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906218125) (lf 11543593004) (lf 15906218125) (lf 15906218125)) (node (lf 9076770979996205891734) (lf 136347495776346) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264583272) (lf 828750302432985110) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3288604689) (lf 8265105201110486532124) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 8265006138411358617658) (lf 16711622839) (lf 16711622839)) (node (lf 1835231) (lf 1130496974353940492) (lf 1835231) (lf 1835231)) (node (lf 3326223) (lf 972878685319921696) (lf 3326223) (lf 3326223))) (node (node (lf 14564139145) (lf 1008911876090232872) (lf 14564139145) (lf 14564139145)) (node (lf 14161600707) (lf 8486466149786613104704) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 1130522264866586662) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195205) (lf 7969876249829001691198) (lf 3195205) (lf 3195205))) (node (node (lf 12953329821) (lf 837764094731173932) (lf 12953329821) (lf 12953329821)) (node (lf 13691871426) (lf 131955086458956) (lf 13691871426) (lf 13691871426)) (node (lf 62129856929871) (lf 909828288926007304) (lf 62129856929871) (lf 62129856929871)) (lf 3506553))) (node (node (node (lf 1122437) (lf 6863008536317934354460) (lf 1122437) (lf 1122437)) (node (lf 62126769446957) (lf 7896071254737473241142) (lf 62126769446957) (lf 62126769446957)) (node (lf 16711885015) (lf 8855473108646722584676) (lf 16711885015) (lf 16711885015)) (node (lf 958525) (lf 7010555464011580047382) (lf 958525) (lf 958525))) (node (node (lf 1220629) (lf 9150593952646429409308) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 8412670162993851039802) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101304993) (lf 1130500273425743892) (lf 15101304993) (lf 15101304993)) (node (lf 3490077) (lf 909828290939273254) (lf 3490077) (lf 3490077))) (node (node (lf 102265051635858) (lf 1026937269984591912) (lf 102265051635858) (lf 102265051635858)) (node (lf 15369609413) (lf 8855464081656258527296) (lf 15369609413) (lf 15369609413)) (node (lf 66527500754985) (lf 138001058758704) (lf 66527500754985) (lf 66527500754985)) (lf 3473749)) (node (node (lf 1876141) (lf 8855301941074556616748) (lf 1876141) (lf 1876141)) (node (lf 14832738445) (lf 1008922871877861460) (lf 14832738445) (lf 14832738445)) (node (lf 16175194345) (lf 7453151215494289850380) (lf 16175194345) (lf 16175194345)) (lf 125351036780555))) (node (node (node (lf 1188972292462395396) (lf 8412553052910864777244) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1466531) (lf 8486457137089800208438) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 16643981418) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952513) (lf 7453367393773962166294) (lf 17248952513) (lf 17248952513))) (node (node (lf 10537312389) (lf 954857684640038952) (lf 10537312389) (lf 10537312389)) (node (lf 106115691405495) (lf 8855446063959214129210) (lf 106115691405495) (lf 106115691405495)) (node (lf 59930430972003) (lf 1130534358420930582) (lf 59930430972003) (lf 59930430972003)) (node (lf 3162411) (lf 909828291610361904) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663780156267462668) (lf 1026943867054456872) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14430036163) (lf 9150539935839179931724) (lf 14430036163) (lf 14430036163)) (node (lf 16712081641) (lf 138004682702958) (lf 16712081641) (lf 16712081641)) (lf 3391845)) (node (node (lf 1333091880732508168) (lf 8412670155297269645356) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5704933395) (lf 131955623329876) (lf 5704933395) (lf 5704933395)) (node (lf 1007699) (lf 7010456379322219577356) (lf 1007699) (lf 1007699)) (lf 105560230330375))) (node (node (node (lf 112711552966797) (lf 7896125283639350624284) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578662) (lf 8855446061760190873654) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241755165) (lf 138001058430984) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 828753601236353050) (lf 3178761) (lf 3178761))) (node (node (lf 12416376981) (lf 1080963973643681832) (lf 12416376981) (lf 12416376981)) (node (lf 141300197630113) (lf 8486421113790339317824) (lf 141300197630113) (lf 141300197630113)) (node (lf 65427989127207) (lf 138001058627616) (lf 65427989127207) (lf 65427989127207)) (node (lf 3359035) (lf 999903583229689918) (lf 3359035) (lf 3359035))) (node (node (lf 4228128799) (lf 868392) (lf 4228128799) (lf 4228128799)) (node (lf 1613961) (lf 1008918473831350348) (lf 1613961) (lf 1613961)) (node (lf 7315742765) (lf 1130525565817438282) (lf 7315742765) (lf 7315742765)) (lf 3285391)) (node (node (lf 59926672416811) (lf 1116987273641672748) (lf 59926672416811) (lf 59926672416811)) (node (lf 972894631594852500) (lf 126458199326806) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 958565) (lf 8191264172823892541452) (lf 958565) (lf 958565)) (lf 868363)))) (node (node (node (node (lf 1597587) (lf 7084324429206577840156) (lf 1597587) (lf 1597587)) (node (lf 1564849) (lf 7084387493895012302902) (lf 1564849) (lf 1564849)) (node (lf 53332287348821) (lf 8486529217773582450784) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315186360) (lf 7969714098252183502870) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812127763) (lf 8855401011470265925660) (lf 1812127763) (lf 1812127763)) (node (lf 1581241) (lf 8855301948771138011194) (lf 1581241) (lf 1581241)) (node (lf 53332690018337) (lf 1130512367516958732) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 7969885240535582031904) (lf 3162391) (lf 3162391))) (node (node (lf 972878684649324680) (lf 1116998268757737512) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8338874188302428700867) (lf 117660629778496) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394310) (lf 1130500274902138922) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 8781695118660283990078) (lf 3227975) (lf 3227975))) (node (node (lf 123158188531868) (lf 837764095804915756) (lf 123158188531868) (lf 123158188531868)) (node (lf 42336231399437) (lf 8486466160781729382484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648379043718709326) (lf 1071957875511640072) (lf 1648379043718709326) (lf 1648379043718709326)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 7896026204447548293148) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914660876304) (lf 105565330604086) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272277) (lf 1117018059967381604) (lf 15101272277) (lf 15101272277)) (node (lf 14020074998952721350716) (lf 7969786155846221561878) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1243039678521843716) (lf 125354795368476) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1126002723126591642) (lf 963872580879171642) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1859683) (lf 1130525562193559572) (lf 1859683) (lf 1859683)) (node (lf 3244321) (lf 1071957877524906022) (lf 3244321) (lf 3244321))) (node (node (lf 12483518610) (lf 1117009263874179112) (lf 12483518610) (lf 12483518610)) (node (lf 125908377247941) (lf 126456722931776) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642281) (lf 1130514568956166192) (lf 66528037642281) (lf 66528037642281)) (lf 3391835)) (node (node (lf 56628540153895) (lf 7896125292435443646508) (lf 56628540153895) (lf 56628540153895)) (node (lf 6375989323) (lf 1026937270387376212) (lf 6375989323) (lf 6375989323)) (node (lf 16175177905) (lf 8781316788803793485836) (lf 16175177905) (lf 16175177905)) (lf 94565113888779))) (node (node (node (lf 221195) (lf 7527136358968959959068) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 8265105215404137693238) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 137999045009434) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 7969885235038023893014) (lf 3187075) (lf 3187075))) (node (node (lf 10256632915856606773254) (lf 94565113888808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105565935583414) (lf 9150611983537613340730) (lf 105565935583414) (lf 105565935583414)) (node (lf 107598678076773038304280644) (lf 1130500273828397082) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 1071957878195994672) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 1117015860944044072) (lf 86322065875085) (lf 86322065875085)) (node (lf 126458200121538) (lf 8412679180088710447180) (lf 126458200121538) (lf 126458200121538)) (node (lf 59930564976683) (lf 1130522266477199422) (lf 59930564976683) (lf 59930564976683)) (lf 3539301)) (node (node (lf 1400875) (lf 116559775957036) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1117010363385856086) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 8560036924712169029644) (lf 2056439) (lf 2056439)) (lf 1026937269984591883))) (node (node (node (lf 112161730035853) (lf 8855355975473992138780) (lf 112161730035853) (lf 112161730035853)) (node (lf 101717107859607) (lf 8855464076158700388406) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 1130525561388253192) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 855785094605422618) (lf 3293449) (lf 3293449))) (node (node (lf 14563942551) (lf 954865381221548072) (lf 14563942551) (lf 14563942551)) (node (lf 1153027620231053472) (lf 112163071557696) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61029808136231) (lf 1130514567882424352) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162431) (lf 999906881764573252) (lf 3162431) (lf 3162431))) (node (node (lf 6375596059) (lf 6863008545114027376684) (lf 6375596059) (lf 6375596059)) (node (lf 1908873) (lf 8486529206778466173004) (lf 1908873) (lf 1908873)) (node (lf 7315693645) (lf 1130531064717836382) (lf 7315693645) (lf 7315693645)) (lf 3441009)) (node (node (lf 11068532865974057410602) (lf 1008900881645305900) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 52232775721031) (lf 9150666042126304673878) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 6493929535256949604372) (lf 8121147479) (lf 8121147479)) (lf 774704900767809564))))) (node (node (node (node (node (lf 548869) (lf 954848888546983964) (lf 548869) (lf 548869)) (node (lf 11879686315) (lf 9150611975841031946284) (lf 11879686315) (lf 11879686315)) (node (lf 122610110881943) (lf 15033172058) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130775) (lf 828753600833699860) (lf 16712130775) (lf 16712130775))) (node (node (lf 647199) (lf 8412670146501176623132) (lf 647199) (lf 647199)) (node (lf 9076653869361651925158) (lf 12214681654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 1130484879725854732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260685) (lf 1071957876719599642) (lf 3260685) (lf 3260685))) (node (node (lf 14563942549) (lf 102261695397928) (lf 14563942549) (lf 14563942549)) (node (lf 5033746499) (lf 8486457142587358347328) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 1130500274633703462) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375425) (lf 1044946176573243466) (lf 3375425) (lf 3375425))) (node (node (lf 35736342732817) (lf 8264961094718503436332) (lf 35736342732817) (lf 35736342732817)) (node (lf 58829979623499) (lf 1035940071595622476) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 7969714090555602108424) (lf 16175177901) (lf 16175177901)) (lf 3506547))) (node (node (node (lf 1409359877) (lf 8264916049926136627228) (lf 1409359877) (lf 1409359877)) (node (lf 1564839) (lf 8412553067204515938358) (lf 1564839) (lf 1564839)) (node (lf 1549304248956297302) (lf 8855473106447699329120) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1007723) (lf 6494019608349008805910) (lf 1007723) (lf 1007723))) (node (node (lf 14161191059) (lf 85769021243420) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399019) (lf 8412634134196832010298) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401323098144) (lf 1130525561656688652) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3326231) (lf 828755801064947750) (lf 3326231) (lf 3326231))) (node (node (lf 50031738724379) (lf 1026932871938015272) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953940561512599404548) (lf 8412724209487914467392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076870067985174806694) (lf 1130514568553513002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211)) (node (node (lf 1368227) (lf 7822284272944942678060) (lf 1368227) (lf 1368227)) (node (lf 100344827939107644646129676) (lf 1008922871206723668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946225) (lf 6124985642184786214924) (lf 62129856946225) (lf 62129856946225)) (lf 3506557))) (node (node (node (lf 188423) (lf 100066027552796) (lf 188423) (lf 188423)) (node (lf 132504104607917) (lf 8486421108292781178934) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 1080990361923174502) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 7231979443291280621590) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670547) (lf 10469851164) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 117660227125306) (lf 4362575901) (lf 4362575901)) (node (lf 15504023779) (lf 1130496975025029142) (lf 15504023779) (lf 15504023779)) (node (lf 3260711) (lf 999900283755282474) (lf 3260711) (lf 3260711))) (node (node (lf 18143888187405) (lf 117654858416168) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 131954281152576) (lf 56630687883331) (lf 56630687883331)) (node (lf 15638257893) (lf 1130534360165761072) (lf 15638257893) (lf 15638257893)) (lf 3277151)) (node (node (lf 127005875298467) (lf 918828889097732140) (lf 127005875298467) (lf 127005875298467)) (node (lf 1843405) (lf 8855473099850629562452) (lf 1843405) (lf 1843405)) (node (lf 958563) (lf 7231799293808627335180) (lf 958563) (lf 958563)) (lf 918834384642424843))) (node (node (node (lf 42334217805837) (lf 8412580074508629049372) (lf 42334217805837) (lf 42334217805837)) (node (lf 12349489300) (lf 9150548930943806783542) (lf 12349489300) (lf 12349489300)) (node (lf 6241869901) (lf 1130484879457419272) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 8560262110191096102934) (lf 3318163) (lf 3318163))) (node (node (lf 12282159251) (lf 918834384642424872) (lf 12282159251) (lf 12282159251)) (node (lf 1441187619047702576) (lf 12483117114) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 1130514567479771162) (lf 15906709733) (lf 15906709733)) (node (lf 3522861) (lf 8191327243009885143088) (lf 3522861) (lf 3522861))) (node (node (lf 720662262378037388) (lf 1117018059967332392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1777863) (lf 1008918473160212556) (lf 1777863) (lf 1777863)) (node (lf 109412288176133265261609034) (lf 1130525565414785092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359083)) (node (node (lf 10994736881380117200906) (lf 9150548925446248644652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 48933972254741) (lf 8855446079352376918102) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056403) (lf 828759097855049740) (lf 2056403) (lf 2056403)) (lf 737291)))) (node (node (node (node (lf 286739) (lf 1035913683047612444) (lf 286739) (lf 286739)) (node (lf 11879686285) (lf 126455380754476) (lf 11879686285) (lf 11879686285)) (node (lf 9076798002144061571270) (lf 126450951569498) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 8559982887014198624278) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 9150539909450900865052) (lf 3288473613) (lf 3288473613)) (node (lf 9076653868811560468630) (lf 7822284280641524072506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393488019486) (lf 1130491476795719692) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244303) (lf 8560081971703559094304) (lf 3244303) (lf 3244303))) (node (node (lf 12416458889) (lf 954868679756480552) (lf 12416458889) (lf 12416458889)) (node (lf 14161584323) (lf 116561118134336) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 1130507971215212582) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522881) (lf 1044957171689521246) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884652048) (lf 7084387488397454164012) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291179273090748661770) (lf 1117004865827848268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080994217999302828) (lf 855785093397463048) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 8855211860285916020764) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 102266795671606) (lf 1450033) (lf 1450033)) (node (lf 14564384981) (lf 15033253984) (lf 14564384981) (lf 14564384981)) (node (lf 1007725) (lf 8560054944608236683286) (lf 1007725) (lf 1007725))) (node (node (lf 12013756563) (lf 8486511165991677591580) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665770) (lf 7896161328929044070458) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025179297) (lf 1130491477332590612) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467))) (node (node (lf 85232590957989897477251082) (lf 13690830888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 123158187999296) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 1130534359763107882) (lf 57731273498665) (lf 57731273498665)) (lf 3375445)) (node (node (lf 1417379) (lf 8412580083304722071596) (lf 1417379) (lf 1417379)) (node (lf 15906480331) (lf 14227816532) (lf 15906480331) (lf 15906480331)) (node (lf 1657386792662171696) (lf 7010429357724455305228) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1080949679992307723))) (node (node (node (lf 9740061023700435124228) (lf 7896044218846057807900) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691405331) (lf 954863182601158710) (lf 3691405331) (lf 3691405331)) (node (lf 51133398212635) (lf 136354877866086) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249018081) (lf 8560145016600784257046) (lf 17249018081) (lf 17249018081))) (node (node (lf 1220741) (lf 837764092583575592) (lf 1220741) (lf 1220741)) (node (lf 11732417495893935570974) (lf 12482986042) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 15504007331) (lf 1130512368188047382) (lf 15504007331) (lf 15504007331)) (node (lf 3424553) (lf 855785096081817648) (lf 3424553) (lf 3424553))) (node (node (lf 33537050976269) (lf 125351037190184) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504384708614) (lf 8412670172889455689804) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803301) (lf 138003608961118) (lf 136905372803301) (lf 136905372803301)) (lf 3490145)) (node (node (lf 57727649128487) (lf 7896161321232462676012) (lf 57727649128487) (lf 57727649128487)) (node (lf 16107962572) (lf 1117009263874359380) (lf 16107962572) (lf 16107962572)) (node (lf 974931) (lf 6272586616372495335436) (lf 974931) (lf 974931)) (lf 864793387331960839))) (node (node (node (lf 81000834017453136398098442) (lf 9150449837458353291292) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 34638307581975) (lf 12214550582) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321693) (lf 1130494775062216712) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795))) (node (node (lf 117659959222418) (lf 1026920777309929512) (lf 117659959222418) (lf 117659959222418)) (node (lf 106115691389089) (lf 918839883140268096) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273482279) (lf 1130494776672829472) (lf 57731273482279) (lf 57731273482279)) (node (lf 3359031) (lf 891817192172601406) (lf 3359031) (lf 3359031))) (node (node (lf 990879889489035404) (lf 1117019159478976552) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15637995657) (lf 1117004865827717196) (lf 15637995657) (lf 15637995657)) (node (lf 7584194667) (lf 1130531063107223622) (lf 7584194667) (lf 7584194667)) (lf 3506539)) (node (node (lf 1417261) (lf 1035922479141044268) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400518164) (lf 125358687682646) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 1071957875780075532) (lf 1728691) (lf 1728691)) (lf 15301640203)))) (node (node (node (node (lf 1204357) (lf 10469310492) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907596) (lf 9150666019036560490540) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061472918) (lf 868442) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264583256) (lf 7010483406417541988374) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 8412679153700431380508) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 8412580091001303466042) (lf 12953526455) (lf 12953526455)) (node (lf 15034212566) (lf 1130500272888872972) (lf 15034212566) (lf 15034212566)) (node (lf 3178773) (lf 999900283084193824) (lf 3178773) (lf 3178773))) (node (node (lf 828750302433935496) (lf 1035933474257109032) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235342531) (lf 963875880487796800) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 1130525563401519142) (lf 135805726941351) (lf 135805726941351)) (node (lf 3227973) (lf 7969885257028256448574) (lf 3227973) (lf 3227973))) (node (node (lf 15100813469) (lf 8264979109117012951084) (lf 15100813469) (lf 15100813469)) (node (lf 1671371) (lf 136353133035596) (lf 1671371) (lf 1671371)) (node (lf 61030076833871) (lf 972878683709308936) (lf 61030076833871) (lf 61030076833871)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 7084369465202851627036) (lf 13221568645) (lf 13221568645)) (node (lf 35737416572945) (lf 8265006136212335362102) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777879) (lf 9150621013826612281444) (lf 1777879) (lf 1777879)) (node (lf 893021) (lf 7231916392896497319958) (lf 893021) (lf 893021))) (node (node (lf 1243008891726479364) (lf 123155772080156) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015911211163) (lf 954865382698156090) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272225) (lf 1130507970007253012) (lf 15101272225) (lf 15101272225)) (node (lf 3522845) (lf 972878685722574886) (lf 3522845) (lf 3522845))) (node (node (lf 10470252690) (lf 1035944469373550632) (lf 10470252690) (lf 10470252690)) (node (lf 15369674949) (lf 125357211287616) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642341) (lf 855780694075883568) (lf 66528037642341) (lf 66528037642341)) (lf 3490133)) (node (node (lf 1876101) (lf 9150449846254446313516) (lf 1876101) (lf 1876101)) (node (lf 15906480269) (lf 8855446078252865290324) (lf 15906480269) (lf 15906480269)) (node (lf 17248952559) (lf 7969660049559096819724) (lf 17248952559) (lf 17248952559)) (lf 327691))) (node (node (node (lf 1188972292932182022) (lf 837755299711893532) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1466515) (lf 954863183674900534) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 136355548954736) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248821441) (lf 7969876227838769135638) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 963864884028997672) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575611) (lf 123157785346106) (lf 12953575611) (lf 12953575611)) (node (lf 57731139264581) (lf 1130491477735243802) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179))) (node (node (lf 85837127663781805736230924) (lf 1035951066443415592) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15503777987) (lf 116561923440716) (lf 15503777987) (lf 15503777987)) (node (lf 1117024664621465828) (lf 1130511271360757822) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424613)) (node (node (lf 1333122667527872550) (lf 8486457131592242069548) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 6107619411) (lf 136353669906516) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 7453178237092054122508) (lf 811091) (lf 811091)) (lf 1080969471201902603))) (node (node (node (lf 94568470126724) (lf 8265060165114212745244) (lf 94568470126724) (lf 94568470126724)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305045) (lf 1130507969201946632) (lf 15101305045) (lf 15101305045)) (node (lf 3211529) (lf 828755800259641370) (lf 3211529) (lf 3211529))) (node (node (lf 14563860629) (lf 1116992771199516712) (lf 14563860629) (lf 14563860629)) (node (lf 869299194036617376) (lf 918839884214009920) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 1130507970812559392) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391803) (lf 1044939579503476798) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 1117024657037197352) (lf 6375612447) (lf 6375612447)) (node (lf 15637979273) (lf 8855446073854818779212) (lf 15637979273) (lf 15637979273)) (node (lf 7584194661) (lf 1130531063375659082) (lf 7584194661) (lf 7584194661)) (lf 3309935)) (node (node (lf 33538124898317) (lf 11543461932) (lf 33538124898317) (lf 33538124898317)) (node (lf 990909030104334484) (lf 1080981565830152278) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 958549) (lf 8781559983183671934988) (lf 958549) (lf 958549)) (lf 16107044875)))) (node (node (node (node (lf 1597603) (lf 7527046286976412385308) (lf 1597603) (lf 1597603)) (node (lf 1958065) (lf 7527109351664846848054) (lf 1958065) (lf 1958065)) (node (lf 66526426882133) (lf 1026943867457142880) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 8191075027137100775446) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5570256915) (lf 9150548916650155622428) (lf 5570256915) (lf 5570256915)) (node (lf 16711688377) (lf 9150449853951027707962) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800609) (lf 909804098395127820) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 8560181050895361425440) (lf 3211543) (lf 3211543))) (node (node (lf 972878685320429704) (lf 12885426216) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 1026926274868363328) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 138001058709546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 8191264204709729747014) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 8855274919476792344620) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 963886875604074580) (lf 51132458639373) (lf 51132458639373)) (node (lf 1648379043718676558) (lf 7969849198544423469064) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 3391869))) (node (node (node (lf 1220741) (lf 819740900128636956) (lf 1220741) (lf 1220741)) (node (lf 11216124835161333661712) (lf 7822338321638029361206) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1777877) (lf 15301689444) (lf 1777877) (lf 1777877)) (node (lf 2105595) (lf 8560081966206000955414) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 1035913683316555804) (lf 10537312403) (lf 10537312403)) (node (lf 4362575931) (lf 8265105217603160948794) (lf 4362575931) (lf 4362575931)) (node (lf 6913040483) (lf 1130534358286712852) (lf 6913040483) (lf 6913040483)) (node (lf 3277089) (lf 8560262118987189125158) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 14227767336) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 1080969471202246720) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040680) (lf 1130522265537675312) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3440987)) (node (node (lf 10846928731713944436742) (lf 918828888023990316) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7449731147) (lf 8855464092651374805076) (lf 7449731147) (lf 7449731147)) (node (lf 17248952553) (lf 5903633720499123699724) (lf 17248952553) (lf 17248952553)) (lf 1080958476085461003))) (node (node (node (lf 352267) (lf 7822284264148849655836) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 8412679167994082541622) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 138001460928574) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 8191246163922941165590) (lf 3195139) (lf 3195139))) (node (node (lf 10256777031044682629126) (lf 1080958476085461032) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 125356808634426) (lf 1581121) (lf 1581121)) (node (lf 13134604257418583777378) (lf 138001058578458) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3391789) (lf 7969849220534656024624) (lf 3391789) (lf 3391789))) (node (node (lf 121506572230797) (lf 15033172008) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630405) (lf 963882477557563468) (lf 1630405) (lf 1630405)) (node (lf 61030076801099) (lf 1130525565012131902) (lf 61030076801099) (lf 61030076801099)) (lf 3359079)) (node (node (lf 58827831877675) (lf 8265105209906579554348) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 14362034262) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 828755799320117260) (lf 2023651) (lf 2023651)) (lf 14227767307))) (node (node (node (lf 253969) (lf 112160655638556) (lf 253969) (lf 253969)) (node (lf 135802102669463) (lf 125356540198966) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 1130531058946473992) (lf 14832803997) (lf 14832803997)) (node (lf 3326217) (lf 882806692369694746) (lf 3326217) (lf 3326217))) (node (node (lf 12416376969) (lf 963872580610506792) (lf 12416376969) (lf 12416376969)) (node (lf 1153027619828400288) (lf 7896161332227578953792) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 108203214782563847118798886) (lf 1130522264463933472) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 1044942878038360132) (lf 3244351) (lf 3244351))) (node (node (lf 4228112407) (lf 7084369473998944649260) (lf 4228112407) (lf 4228112407)) (node (lf 15638143113) (lf 1026932872340865100) (lf 15638143113) (lf 15638143113)) (node (lf 7315693613) (lf 1130534363252768862) (lf 7315693613) (lf 7315693613)) (lf 3457393)) (node (node (lf 11068532859376786292748) (lf 8855446056262632734764) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232775720983) (lf 131955757547606) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 7010438369321756573716) (lf 8121147447) (lf 8121147447)) (lf 819740897712603164))))))
set_option maxRecDepth 524288 in
private def p32539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ce1328c66a0e333f40b98cd0a0af415c6608171198541ae678817102e6336c7e58cc69fe302247f886d6a0cb1e6436a4fdb8c5a0a4c7ed505f878641741b5900ea007349c7bc8d249fbb0684801900712e93f261cb905d073600940354cbb834213f40e2465d8f121b1213dc093011e319207ac62d04f63f2416e82df044603d407f905881eb3f2c806865d19e23f2c66d80ff01ea040c6388cb31976415465ec6bd0cf31e2433c465d9f96197407f80f518d6417c6568fdd20a9197607f80f50206417c32e86750d7232ec6369055195d32ee0c681930282126c65d8495093a32f282fc0490d161b0404483bf0786417c0e690290b2e25d282fcc7b1ef231e282ac049039a4152177cfd5044e18b4837866120be0bbc7e5827b1f92336416e8cef05be05c407f80f518de32c402281411fd50bbe113905f0cc233141778173030241ac677505f80be088c6824661812a419467742ef844e331482f80471faa41bc31680890d161a3c32e86610d721a841118d0520e233bc17782dd04d20372838d05f008e18b406e80df04d20fec16e82df0326126c2498d170806121c6888c171ef2158c689506f877e0f0c836cd131ef23442835cf5d1a2d41a60cb8494a0cf011c044901501c94196049810f18dd417e04b809d20bd418e1fd84030932345a830c7ab0de935be27984fd1add417e7dc8cd8a0bb3de41cb83b11939416e2788c46a0b302540498c6ca0af05cc0bc8cd6a0ab009c02750539a2613f46b550518f361a0a7dfcfbf0479413e7e88c909ea3336467384fd1ef233923c1c5db0c7a3d443c14fd389be176c7e98752a08700ec03b503fa07e410a826c79b0dad404e80986c4a097066417f5049809240a27bacd1318f640a40498f74a08f022403590458d161e643405043806201da820c62d15c540fe32180f9207b03cc0b4503b8c8600c4019816ca01f0efc1e18d6a8cd31c8c04486690d29199e36086c90cba199c33a8721201d40e633090378d1e022281ac0890d161a3c32e86610cea1c74807d00f00a540ce044834d0d1e40c63c4871ca05f1b243a48720a05b01240258d10a05734047e48d4ea05306840e050278c7e18b42f485dd05160bfc16e50259ffa33ca811c40d093140861df83c3203f34f47bc8d3aa03b3de46b6501b99ca3de46735019809e000c06e423f847e0222332c6650111405e3c486a0a02b1a84809c7890d1d19963328690847f1a4c11f86ed8cce1bb2808c17902fa334a807c0070699403602e805f19b5402e3cc869ca013013c7dec0891f7a19d2356c7750d59401e31681df121540167f986b88ccb199435180dca007012431680891f821a3c16f866105ba1b1413481bea0033f743604fff82f203727fec15b1fd13fee08282669ff31e643604ff78f361aa27fac6410446085a7f9c7990e313fc63cd868c9fdf1ae40c74fed812a3fae0c680891f7a1ae27f4c62d02713f9e10e82fe9fcb197433a804e9fc71a8c3ba86c69fc303740278fdf8d3a3f763cc86749fb70a7416e4fd98d763f5e3cd86989fab3f5414e8d549fab18b416e82931aa93f4e3d587829fa30ec41cb4fcf8cce1b223b4c7a10ed13f3636480890cce1a4a7e5c62d1f853f26316827b05de0b727e3c6610d3602da7e2c1a1037d3f0e054813c9f8308ec7dfc0890dd23ef63cc868a9f770f041de8d711ef235e23bfc5ad0cdb19b43bf4fb98c5a04f2379c33308fa0fc2338c6710de53ede2a6861a8cdf19bc3ca4fb58e0e0ba27d9c0eb05153e2e7c586f48cd71e3c335870b05cd3ec60c282fe9f3b094413344a58c7a12947ce879e9f5f182414a861e8533182432882990c3d3e263268f889f5b03ac20a4fab835a0082339c6730e0d3ea60d4803b037110b61ec842d1f293e9e0658fa09f4b0f647cb4fa385d209dc38386ef8f561bba7d0c2531f3f0a841334f9d8f421d2a7cdc0cd02d13e661ec842f1f2f11fc7cac0cd07e53e4614e8f909f27094c7c8c0d304cd185e2f986168e77181c21c8651053e187a399c7910e651ac639d87ab0d613e3e01f81b88e5f1cbc7c6c7ab0e753e2e3d5878a9f13152430d4f878aaa186a7c2c6131f0712847c0c78f0f221d327bfc4eb0c920fc20d5c1ab03520af27bec2bb04460af2205c40d081602ca7bdc31307293de618983989eef193c3114f75847a1b043cc86e8857b18b415e46fd8f321bf27b9c71f0a131dd435145038a0614242f84f718c7a1d5c3c887a2835b06ac0d685f09edf19443114f6d8c0a18827b5c30f0622098c2f84f698c5a2baa7b3c62d15cd3d960608417835e0082208c4170bc210427b1c4b9096a192a258c4b10952192a7b0cc7b08aa31f27afc35f08213d6e1868f5a9ebb12cc24a4f5b87560e527acc63d05ce1e7c3d087089eaf06dc0d880209eab12043254f5388b218f439d8f518f561e727a7c5f30c2a137c7a6c78d0eab1e843aa4f4b83fa3d2631e86e30f021e927a3c58d1e8b11e43254f438c52119c1c3845e9e83118c22d4f3f8c9e0a6c79ec4470c3d3cee058813697cf17ac2f08523045214725d0cba1176e107c5f34ba18842108c5d04f398be617fc30b4f37858e0b244da4f3590da0b144174f3387b60f740104f318aea25ca797c57b1e5b08d42d84f2b8c56092c16682bf055d3ca62318629090e0f5c22c4f27846a15ec0fe4f25837a075a309c5f30c25) (ReplayFast.packedGroup 6 0xb4416290ea9afb13bc22a8fbb02fa01740228223044208646ad8d131a7a024c04486910eea1c048a682d305a209bc1718d7ca29b13bc7dd805d02fa011422a82191a7a024c1108d13039a35e41118d5b18c21134229862505560aa40d284f320a60da46bb41a581121a4c3a487770d1e1e243628fcd0386167c0d282710b4e1e0a8a3c093228d40e66bc85e50bba18b481c514b9a2634f48a1c1cd1fb940e6293905315c535f667e8d67a25a03ec6a644ef80ba01148a184ef1afa08941cc8d2b061a359c0148fd1194e022c10f82291a82345c0f981a1039a078402986790db135f6277914300ba01146ba821f045208ac1128d411a2e357c6958093034207340bd8d7d1ada40e41c48f66a0730114044868b0f320d7c33a90811acd35f61dd8fcd09da13dc2d185b51af913be02e817d08aa087c114822b09de449c6ad8d391a1e0e64049910f06021b546b084f589da16d42d144ef844a08a410f844d08a611540be914300ba13bc7bc83971fa20e6418084f521e60f2402285a309da1b546888d3b039a452a36ac045078240e436a50f38126022c64b46d5808a43ca27ac45502fa017402290db1a3a400c682808b004a0f040e6900889df0894114821f008a18946308d271a7a344c04981a1039a452c2da8d77221e35ac1af8d650052014c33a87990d821b5481481bf03c213d4277826b03ea07c43c1510f81260f0427b910ea297068431685a309da0704362878915d21b6437f81e1046a0b428a4c1cd1f99451e10e8d3ca28b07cc8815143a28645141158d5ea28b0ab41128d2aa28745148a1822b224d450e8a28455024e04a402e8045078208ac88391431ab545161569145044a44928a2c2ad08aa049c094805d008a0f041128d2721b6450e1cb808b004a0e6c823514187f6037a89fcd7f08063352891c5e70bba0d1420c9122a27b3f4465351079abe326c22a9106a1b734ac64a845521b544ee8888392a273011489bc00700a143c634887750e8e34946788d2b091a127487851358c5a44ce1568acea2631a54044512f855a18b4889512d99a61154668512b99aa0efc6685129a0060efc6974c9d8286424464e51279ab2357c7bc84551ab5449680184551a55448e6638d2b08062f7a890c62d159e0ab46638d2b0806124288fc39b072d447602280dea23742b488cd07919d90e4e2b18392a1ab4354671511787f6445604e80dea227158c5735111855a004400981310716079a887c1d3206b011481a4273855a2a82136c27304da1e0a886cf791ae9442e1198235123d403e8078d71077635e2884c68b0111441e7e88d5aa20b0014029510385c60ab44c75101a01a336c0d08fcca0370ef41e0901aa1ff35142838d3aa1fb0ef41e08d5b1ef2356287dcfd11951407680e8d74a1f30b8c59250f785c643d622a8b24a1e71c741a650f186ce34a2877cd2708aa3042876c4fd069943ae138826b0f053f367e681c0a1d3158c60b50d1877e0f0c86850cfa19e02223c2c7a10f0a176a344c6890d91439e3168a6f059a2b3a872c04500ad438e15682ce8dd719e437550e1812207347f050df843234ba86ec05f00b6018464a90db9fa2349a86cc293051132c60128027192241f465850d7808a43560148050a1a70b8c1204fe1808a40643a486c9037e003c0028fe0a033011433e86a520313eee1e28fbaa027404c0e150d199fa3de467d50cf8d2243363ba8700a19734e41378cc8a17702740bc805f055a09bc09590bb2193405c35546dd8e921b7238bc7890e2d431e10c8d048e471c143915045a08a0222862c68d0111430e34c80b6a18334741568d38a17f0cb47ab50bd8cf21a1285dc09d01b942e615681e0a16f118c1eb848708b542d62438c22a167017c0f050b18da21e4a62fcc5f011142be162823105d942b685386f10bd218b4856813902b20a4c13350ad8de2429c02682931f9641d408b46f78f421bda855c045012205cc0c680dd202e1af237cc6430bba18fc2f386f8a1531b74344c7490d11429e378829319bd42461079042a11b087466e473d8f1e1c2a378c6f10e7a18fc847908d0596061484850a58c2a427631e878d0f421e7a368c7810da11cf6378908f211a0b2c31f8a870e7a0bf466b8fcb198609bc10d8cee8e7b1bc4847908d0c5a427439e50a18bba179c20c80fd081d424e00b803102de04ea62fc7750d211cf6378908f211a0a7466f466f8cde1cda383cf8109451bc63788f668df312741ff8485082612ec5f242ef85de341a37ac7a10e791bc63788b43053a17a484946f192ea189431682df057e0b7462f8d49150e092c15886f50df21eac3c887070f161bc485082a118a9428e11c82e6a14317fc30a8275039e0b9a84fd0170db13ed637a87ab1f6942760ca81388f1f1e443c7509b8d26022284ccce11f96333284bc0b504cd1cc63d08730a12b032c133509384ce41d466f5091853a0bea847c2df21163d9a846c62d1536422e54382cd168519ce17386730de942260cc82fca10f356c1df8d62a10b18b40f6801b1f71420e051813ca10300a4029507f8a5a3d3a83ec62d20f7028c0ae813a8d331a643cd8676a0ef41dc471507999b6158c6735077844e3f6c68681cd039e31d41be8d529ec33d84635506d87820ef4836507581463ee2657ccaf20ea321c0a08c8aa0eb051c0a18cac995f32bc66b8145191d)) (q (ReplayFast.packedGroup 6 0x8a46bc46938d26068c156862d08ae344c69e81cd12151a4e22b821f1af1115e0d1805d02f60114044868f0f121c74346879b0dae1aa403791110da9068e03781a3089f1254170c3c7072d068e0bd806f09de40440d183c3201e0efc8949023044244ac7ae906f04de33f487082191a79068e0bd806f00ba0114044868f0f121c7435081a30442349c6318d252046069466341a3a02201740bd804501121a3c3c486a100de40ac10c869304da068c6b590231f9233420d1c06f02f6017402280890d1e1e24350826d08ae113c0d1426d808a34448118cc5034b445c24c41a3808a022434787890d8a1a8434587990dd20b2c2f485dd0c4a18b424c83fb04da408c147904f039a06a40f681ef047608f4170908f0b263f340e181a304de316c0d2504f808a432c0718cc884db1a2c3cc86e90c5a34ec0e6826d04760b8c7ae8cfa8d2701740bd804501121a3c3c486c50d161e6433a83450d26344c8298d3d039a44140e0469380ba0114044868f0f121c741838692a05701740bd804501121a3c3c4871d1a4e34148158d2520463f24663502b808a0c1c27e85a706a5404603784ef059617a42ee862d1a5e35e41108d1b2022403c1c49023051e33547ae908f013a09bc6818a2b024e42aa808cd2f0442346c0bd805d008a022434787890e3a318c6b8902319aa3f2624c809d04de3d9e1fd906698c70c1c36ac0450d270d2c2d3c3fb093113be114817b043e13bc27c9023044a341468e8cc70abf073427dc26f1fc113e627c82ab87760aaa277c17b00ba0114044868f0f121c7427784f909320fec0bd805d2046089468282a9198d13e61128d2489df12641fd804505560c1c1a542ab844a349a154c09d04de419a037c4ef00de0aa47bc8d6d09f6169c2af8d5f055640440b8902a855735fc27c83c300ba01140d0821d09fa0aac7e6455f8b4e01740bd855e8b4f022c89e455f9afe3de46b683c3008a022434587990d02157c6a08fd10ac2329a2afcf791afe35b41e1804501121a2c3cc86750d1e1e2438e821b1afe35b41e180451a2e13f489b834c89f713bc0378d7f05523de46b683c300ba34ac1108d1709fa157c1118d5f02f613ea2afc06f1a56024c10c8d4089f7088468b8f791ada086481a82ab839a3502154c4ef00de35fc6ba82a90126350410e8d5f04320aaa226c4fd15c10aa6277806f1afe35d41548d5f044634ac2b1844d09f3089c68b444d80de08746a081cd12e90aa6277806f1afe0aa411082aba25e34aa154c4ef00de35fc1df805d02f60114044868d0f361b5c68b82a91a56158c15681a103cd0aa60378d1709de35fc1df805d02f6011404486910eea1c04227845718c6189410c8d41039a11342d382a905a60b447b3827104d60b842af87828553169c02e817b05560aa40d284fb09f21e0a226c62d1f7e09b60f7822d835207b2037c4ef04da01bc116844d0d26022c11391068d2701bc277826d045a11347dd817d00ba0114044868b0f321a0434982271a7215848834693843608b2226c17d00ba0ab410d844d07320c0400f821b03ba3de47dd80450c8218b404486d50d1e1a4434987890eea1d2438e87010eee0b4c1688fd1042e268c827859f1f9208d469d504f84d213b40e54fc9808a0d32691c19b15ad1b567dd804501121a2c3cc86811a8e43ec2b0c1f3223e359a116c06f04da13bc11685610116441c10e844c8ac313bc136806f045a31641cc83011ef23eec0be805d008a022434787890e3a158410e8d230daa13f46b1456189de3164022912721da343a116c5dd1ef2179429381dd1f7605f402e80450c5a0b2c156822d0ac20224045905d21f62b8c27e904e8ac317742f2852702fa18b434887750e0215841698ae315ce164c574890b037a344427885c11a31158634887750e0217742f285270ac2346a6b1c2ef1a19348e6ac8d11228634ea2b0c62d15c60b4c0de890a80df01bc2b08221044e34822b0c4ef00de31647dd817d00ba15841118219224e343c69c84fd0126073481a4c599faa358a037c26d09de3eec0be805d008a19041cb83990736007c00c8301061a01bc110821b1a463474014809321b60224031868b042e1e64389832708a7134c0dc406f84da0e6400f862d0ac208640f6806f089b3f44879406f83de13bc2ee826d1ef217942938399061a0e5c22684531f7605f402e8123008a190c31685e701121a2c3cc86751afa3f440378ae715c6164c57483cb15ae121c5638419081e03f407b816b195e216a037c05d008a022434587990d020e5c1cd8625024e0aac154806f1f92324462c8c9709fa07340d24d7d808a346c6a38d69039a42022b0c4ef1a5e158404590da9acf0094036456189de3eec02e817d008a022434587990d0217741368f790bca149c31691251a0a13f4571812721b6009488f806a84db11542778fbb02fa01746be8d2704da356c113821d228e452a136c4551afa349c2778d7918c211342298fbb02fa017402286250c5a0ab457385590ac2359c10d8d3d0126022434887750e020b4c16882e305c233f46a6826d01f644b26b3c4ef08aa35e46be8d27055a3eec0be805d008a344c8758089012233f48a6826f1acd453616585e90bba18b4517828f01f60a1a875c4551a26068431682ad15ce15842ac8c61089a114c0be805d0c4a1a34348879b0eea1b5c38081e105a6) (ReplayFast.packedGroup 6 0x9a427684f70b4616942da824121ce358282ecfdb044a34840bd90aa9fb709b482e8fdb1a6927be1138d071a8e17942ee86410c5a0d1427e8527181e2b2c87681dd0ac6077c69e89ef1fa2085a876c2231a394176136806f00ba011469c817b20ae351c044868d0f361aa436b872720ba34ec80f90ed044244ec68e50ed9a8e01bc31f864121d743ac1b485c4a1d7305c2f285dd1832164c1b4851f18214176136905700de4304110905ca0af09b4037862d20ad43a6156826f1445358e0e68d62a0af089482b50c1868a17742f285271a0e068c6a350ab80ba0114044868f0f121b14346879b0d521a2c3cc86e90cea01bc6828d21039a404402984ed000600142d18131037e16941668240a0bb18b482bd0c1159d413e6a08403199140ae391834aa02744d469c426d843609b27c3c3070725352e3168ace9a53100c06f4c9d82f605f46af490580de44d2136c21d04d91246809808884db09b4037821f18b20e346ac8f791ab608646a5438d98b20bbc687426d80de17a42ee817b04da0e3424a821f093612441708f7920460a3c89590e7120a41bc62dc26f14dd241662d8f5d0d3a340c3cc8fdc85c30b8424a4491892a0d14170c2e1201d0e3610f8fbb1afe0f0c1df910d202909b60bd805d008a0e3410f80890d1e1e2438e86a1091a1b54136838d02f60174022806f043e022434787890e3a1a8424686d50d161e6435c8495093612641fd85e90bba0aa47ae849120460a3c66190e70325124667d818f027e3272246c49907f601144828c5a871b01bc316838d159e0ab4863438d82f60174022821f01121a443ba87470d1a1e6c393868b0f3219d4037862d205644cc1a2848d071a0864801448d843234aa1c6c17b00de12442468219093601bc02e85dd0c7e44e41c6839b06ce0f3c6948f870842306a815c06f0bca1774293902b202934562488c1107fa13c468a83791a3140ae0d1806f0c5a44cc86f42ef8bca17741a282eea04f1e6c39350158c5a2b3c15682191a4940460228fc981121a2c3cc867500a600147e64d4ba1d23482482c34506960d4418083070732414c6bc42ef8a4e068e27e8c1081eb0864690406f80de068c07a80910126318c10e81e481eb03d411380f5120a068c6ac8f790452421c7e440f5920a01bc24a849b09320fec091862d2022164480a902b1eba12b407a8f792046415c81382ef1a964344810912b013a438488e82690d3a0b743cc82df1fbb1ae40c94d4b80ba0114044868b0d1e1e643c486750d42088c6a581cd1fba013c663800301bd352e664809d223903d62ee85e71a2233ec69d841502e203d46a5502b843a40568088591120a068c6ac8fc91ef2421a808c1a318b240441158c58a02301bc0d18499092a241424d83fb00ba343c6ac8c631ef2408c11281711ab633346908fc9071202740d0911d0d3a1a8c3cc87750d721b6c0c7812703cd3f26482806f09320fec0d1805d008a35648118ccd013a05e47a9c089202a037a482c06f09320fec0d1805d008a24141148c59044e0f0c631817118c30224345868f0f321e2433a871d00a2001c1a5490598c20d140d1806f00ba01142f285dd0c5a3d4c62c852707861b5438e87890d1e02240b8812903ca3d7467784fd039a24127a9cf53077601bc24a81a304560b846ad4f5398c201bc24c83fb00ba01147a980890d161a3c3cc87890cea1c741a58301000e0c1c1cc80531a7a07346894f53834601bc0b8822b18c73d7467b4c618436068c037805d008a087c62c83c30daa1c743c4868f011205c47ae821d19ed1b561e1834509320fec02286d506020c1c1cc905306a11b561e186d4834b07344b841a380de17a42ee862d0596068c0488093011607940d282ad18c2086c82e8f5d19fa33ec6779023043e0a3c6618d0304de158c5154c6180de068c048808b18c6024c0f281a5055a086c7e88c6098c73d746474c61868a17942ee862d043e149c7ae8cfd1a0633bc2b1844c83cb3d7467941a59eba086467841a38346113c03741a383460ab40bd806f008a069424c849507f6126c18481e51ad6408c668809d01be1a743cc86b918c23d7467e819305c6086c69e4c6199a20b2c2f485dd0c5a344c147838584de28ba0f2c06f03460694184849509360ab40bd805d0c5a0efc1c28389155631841148c5b0d3a1a8c7ae83cb0f321dd46818ae50d721b6c10d819303ca08d46a34c618c5a125416585e90bba318410f900f08ae346c811826f051e28aa630c2cb0bd2177431f862d18c2408c147908f1536066c17e4c61859618fc3168d3b1eba33ec17e869385c62a6a184c495093605ec02283450776403c7ae8cfd043e08a469e8d13039a0b8c02b8cbd032506960d1817b00de017402280890d1e1e2435083090d2644bc6b59023034a3342349c30900ba05ec02280890d1e1e24350806f09320fec62d822904da1a4c1548d6b2046334262dc49907f6011488a84568d2701bc24a849907f6068c02e817b008a022434787890d421a343cd86d7055a18b413681a103ce0e1c1548457043e15642d183cb1559156602284ed1f9a07340e890fe88af35c48118cd4855305ec02e82a88613068c02e817b008a022434787890e3a1a343cd82ad00de12143128457225e318424c83fb06961b5c354805d0022004c184812b03ce078423482c90ab23d4a22bc69308ae))) (q (q (ReplayFast.packedGroup 6 0x184316813d012e3f2c02280890d161a3434787990f361e2433a865f0d421b1427a87191917331483180de8e3318b409e80a3012e3f2c02281a1002a009c65a8cab039a09bc7e244f58c5a04f40518d1d1966415468242718932322c24a405780de339c1148307077603d40378cdd012633640e6827109320fec022834b0e321e6433a805684e301bc66c81cd044a336c0d083bb00c2024c022812f19d2443c7e684f519d503d603790ad0c5a087c1388ce118b204f400e80f50ac6244e1cc8d5a81eb03d4138c21b00de18b413889131ef232ee1cc8ce5003a04f2489c271043e01bc85680450bd2177431689131f963fa409e828f027e025c0518219197612641fd8d031a2a158c6898d6b19a232e40d0840504de009c6b980e10d3a1a8c3cc87750d2e1b1c05c81c507ce13cc6b283631aed34567e58d27198e05fc4f74d038932011466a8cbf1a5e346c6b8817f04de009c20289051af61a7435187990eea1a5c36380b91f8a0f9c0e88d6906c6360265dc2190c5a04f404b8fcb00de42b4022812f0d5227bc8018d1319a206841378a2f01ba077c351898d0eea090c3638a890b2607124f7c62d027a025c7e5806f215a011403083bf0ac63414663826f01ba1a8c3ba8691011202440458cf11ffa3252354c06f025e18b409e80971f9601146978d7f120a017c7dd86a30eea1a44354808887ab164c4bc4271843e01bc02289ef09320fec6818383072e0e641cd801d06020c347dc8ce319da33647a8802907860d4c38c871b0e421e643cd87490e26197c3648327064a086403790ad0ae2130462e80450c4a403466d81a1205232ec00a81d104e209ac1ea8fd29a0727bc24c8495068a087c2ee85e712263f2c645c433082927be2ee821f0bca0d14293806f008a04bc4f78383073200741808fb919da3d441e1834d0fe21c743c4868f0112022c7e88c8a93df177410f85e5068a149c03790ad0bd2179c80789131f960a3c20c821904da017c64d856320a635d44f78cd0993718b409e80971f9601bc0978cd5227e346c13790670d53024404586a8981f01bc88d4abd80be419a4f7c40317e909b62ee85e5068a149c227826c922701bc8568ced043241e2482c04519aa1b5468d490182fe335466887278ac6331a36ac26f01b91aa66818ffd1951113e69784fd1a0909b66828cc704de2a0a0f2c34b03473fcc33a412f82fe060c6698fcb19d101be037812f0126068c0f290f31fa2451c1158fd5044e27bc6838d3b044634742b1826d12a1079610e81a3825e024c03781e52026086c0f2806f025e022c0d1844f193631646878fd11ab6158c2b0895103a20da46b045619a1e31642f285dd0a4e356427e8c0e889f24140f242ab81f60a3a0f2c06f025e024c0d181e51a3a088468390c11a760aac4a941e581ea086c86381a321be01bc17790150432254c0e883691a59068e097809300de18b410f81a31a720ab41148d0703ca34ec48082ab825e024c136c1d106d235120f2c21f025e024c0d18d39055a0d140978093012233cc0f2806f0c5a34d485080fb209e2af2097c06f04da04bc155844f1faa089c1c886d520dd113e11582aa85c334f41de8d40855701bc31682ab22660b82184c2e315250b8609783091f76421c6af8f7905c10c261149057025e021c0228309089e43f46878d5f1ab2073424c840d07f6333404e911d0d3a1e6433a9080889f0c2482b82ab04da01bc2f485dd0c7e18b4156844f1eba0bf42778a93051e0b8c8118cfa889f113c316806f05560ab482b8d17039a2402227c12f20ae41b40e682ab055a18b403789008613415c155812f07760f041848d5f089e356a184c12f07820eec136806f055a158422783088ac30774320862d1aea3f4410b8ca703e62652277d0e716490aae097826d00de18fc1558fbb07220e4c1e183bf203a3d7417082fd21a23de487c8d5a872718fc62c8d2f1afe08847ae8d1b05fa340c0e682e312250e468108d46855704bc1128d210556400c1c183bd09de34aa155c3c10556113c69541a3844a3472097c26d00de3f6c09781a3044e358c4a941a3845604be7ed806f00ba011482180890d1a1e6c35486d70e4e068c0978561226a31646ac8f791ab6158c1c983910022004c1cd812d03c604fc0f781f300fa326a2b0c12f0346410c02e80451fb60224346879b0e4e1a2c3cc868100de345462c8f871ab63f442b08c9a9a2b2414097c1a31fb609b4097822100de18fc3208d2f1a3e345469283690b8a34b42d48c189a2b04bc1108d2120860174022826d01121a443ba874700de18fc68a90e7164a0bf47ae80fb22413456110805d04d209f48918cc7093202747b341a3845204be0d1812f04da01bc31f86411a2a346c8758d109a2b3f6c03786d5839a254a246c1ed03de3efa0d1c06f025e17742f283450a4e410c02e804501121a443ba87470d1e1e2438e81a31a361b5468a8d16834704bc82185dd0bca0d14293806f034609b402e804501121a3c3c486a10e3a1a2c3cc86751fb612346be8d7f221e0dcc6c0412fa0863f6c02e8045025e4174044868b0f3219d44828d591a1e0734840c35f2102355a821c17b02e2318c64e412fa0ba3f6c037805d008a0224346879b0d521b5c8558d0f055a04c4097800f027e07840f781f320863242855c68f0f121b1434587990dd201140e68fc52052) (ReplayFast.packedGroup 6 0x694113812e834b09b4029412f825e18b41c8812f00ae3de4029806f008a33646728cdd039a06947ea83c309fa088c880412f80a6089c029812f04db09b410e871884db024c029806f211904be0298223025e015c029806f215a0114026862d03ca3f5413583c3077e41bc2cb85952006073448581df1ee907961158052825f014c111812f00be0184693412f80de42b402b805301ea088c115826b1faa0114044868b0f3219d427a85632286344a07ac053044608ac6074057843a014e037862d00a6338409e801d122601bc02990ad00ae343c1108d210ac608a462c405780de014c84c8057030205cc6318d5e80af03d40298d3900de4264670862d027a028c65b871920aa19d43cc869d0d16018404b80450112037c1de83fb0932357a029c0f500de015c7bc8053044208a40f28175025e12546558fcb0966335a0f2cf7900de18b465d862d03ca0e44037804519ba33048068ced01260f0c044868f0f121c741cc830106960fec201849919d1079603780451f9633748068ced01260f0c044868b0f3219d41cc830d21a9014e02b8f7901ea01bc022826d00fe021c0978499073232ac1fd8301061a3f2c6718cdd19ca336401481cd03ca014a136c0f500ae3de41c1806f04da407c6728d1101263f2c2ae426d81ea015c316826d072304f4185c01d073109b60d2838300de01146768cdd19b23d441e18093039a4044333800b038106967bc806f008a08941cc801d061a3ee46718cdd19ca336466d80290126073402986750f321b0481484ed09ee168c2da8cea80af01bc856805704da08846078fcb1202015c1368221181e18b409e80a301ea1c647e581a5008a01341858d6b1972349c013805f072602247dd83911ae90e4e02284508617015c1368221181e18b409e80a301ea1c647e58045009a01841858089201e0ef41df8d7f072312647ae840502310c2e03790ad0442011434587990cea0e442b1830b19650e4634587990cea011465f830b804e0142136c1a500ae03d4037826d1f963fa4185817f02ea04bc8348cc2861703d402b81a504da1c647e5830b196a407a185c05701ea06941368fcb0bd21774147806f215a0c2c0ee844b07220ef41df83890725112e84281ef00c218b409e80971fd204fc38c8fcb008a0224345868f0f321e2434086a1120a112c2468cb100d2082c648448d80c20114044868f0f121b1434587990dd21a040f7806f215a073411e8fc10b26439c7e681c3070e0014137806d04163222225c04519921b54683430b8c5a04f405180971fd204fc7e589ef1a061aa2136c06f19da303c66e8ce719ca336403083bf04da05fc0979023198109b60e6809300de42b4022862d01121a2c34787990f1219d4362826d198209bc24881bf0b26067c246426d839a024c037826d01424154656426d80de01140278023005206a4010830b19c5069602b80f500de42b40d28221181e3f2c38c8901181e18b409e80a3068a403c022826d0896349c65c805f004e0224228c68b0f3219d4028444b8c5a04f404b8fcb00de42b4022806105c2022434787890d42450424c441385c60632136cc0f0c5a04f404b8fcb068a403c03790ad008a09b403080890d1e1e2435082e10826158c89f80de882701146948d2a85c31c9c66a426d808a349c6688d7500be100c7a9426b9a7a34742b18d46834b0d1402b80f5034a3f2c65580f500ae06942ee8fcb068a179c138805701ea06947e587190c5a04f404b8345201e011420980890d1e1e243508c8b00ae03d40d28fcb082618b409e80970bd217741478719068a403c135826d210a07bc17044138bce17741a284190bca149c0308d7919a235d482984030fc10b860e683450bba1794293804519363f0427e9041059a1242136cd3d21963324827806120cd09ae0d28fcb0e320d1480780450cbe09b43548d3d00be06848299148834b0d142ee85e50a4e01bc6768cd909fa01bc0d28cdc80af08a402b80f500de09ac7e582e102fe05d40978f5d19850b8607a805704d63f2c38c862d027a089404b804505c212641fd84131a0a3314689805f01be1a8c3ba869108960222209c2e1092a104c1e685a288270b8424c83fb01ea015c1358fcb0e3218b409e8225012e01142768413039a1144814805f03421b242ac87490d4a112c668850784de0392225c5e90bba0a3c07a806f215a18fc1c484ef1eba0bf2209c0f52196332487f81d11fc10b8607a805704d63f2c38c862d027a089400e804505c2341c6828d111962345c02f841320da141c0448d190d16074c7f242e181ea015c1358fcb0e3218b409e8225012e007417081cd08a2157c209844b09f633422afc4fb199d104e2ee85e706ba0d9c209444b8342017c02284ed0ab240a41de86c919a61d24137901885c303d469e8d3b21963324170806120ce112c1fd835c8abb157c667445189f6331a225cd1d05c206842ac426b80de33746738ce519b2024c0e6826b09321034660817f09f509ae037822519b60684856855d0aca018466e81cd0126317402286250c5a04bc674901b1f9a02242ac868f0b461e242d286c51f7e3f140f881df0c0209ac567845108961e0a02bc229068a015c7e58cab01ea1c64112865f1a7a32d6689855f19a132ae03785dd0bce05fc0ba812f1986126424a84af08291c660488093204a43ca32fc3070776)) (q (ReplayFast.packedGroup 6 0x12541c686bf0eea1a4482f808885df33f43218ca302d60bba1c2ccfd02f601743168fbb01122c94550868b024e1e6435c818c8613008c0328053070a0c241c98c6d19ea125424c836b00a631b421985dd0bce03fc20a439382f6017417180950726346c8378495071a1afc3ba86910112011c816902319890e4e04a82e302f601740248393077e061e0c380888727012404a82e302f6017424a849907f60e3435e86bf0f121dd4350869101120eec22b809d0a0d0e3624d8192861318fc01182fd00ca0e3420283930612345a202c63f05fa17a42ee844b1a010e4e31f82fd072618fc17e830905c60dac2f285dd0a4e35b427e8b3c872743dc6bf438d80a631b47b090f8870b18fc17e805318e60c246a08495093210cc1b585dd0bce10540298c7301fe34d2184c5e90bba112a177c14310e109c6029862d190231c46368563055a1a4a0c8c27118f50196112802300a6019463d819104e3043c6a641919a4e0ab469e863f05fa33f41718190834b17942ee836b06fa0f3417741918c5a2a82032c02300ca06440d282711eba1154154c10f1a9d078631f810f05f106967ae802300a606947b080fb04d906467ae8d2b08aa09b4029810f18e10196011817b00ba18fc31682fd00ca34146838cef055a0b8c04a87cf15362a4c1c484550112345c0c3c68b092a1e6424d8fdc80cb18fc01182fd0c5a012403284950932126c1fd830903220ab40c3838d070a0e4c15481e108a208dc48542a98bd2177431683bb0712113467d41e183420ab4024817b00ba0224154868d03c2330a1c9c62d05c60e4a1c6c0530c5a31b41718a9b071a2a4a0c3c0230092019431f82fd0932125424d830903220ab41fd805318e633cc1c2844f080a11440c38d35217603fc66444518c5a0e4a227c5e90bba18b41dd83891a76113654d9023051e423a202c05318e60684156804902f6017404482a90d1a33240f0c79b0dae07840f7903e8323125424d84990c7e0bf43168d1d19e20b8c04a838503220e4e54d838d870e0f1c54643858bd2177427780eb051d06460bd805d0bd2177409381910d7e1dd43488089071213e48459023051d0c261fd804902f6017432186410c5a085c0b58309055a06841c28393071a323c0f9808f133a07841c48ff0871b0e3415683930c8605ac31682e3012a440c54d884903e60e2465782a901e632221c6c0530c5a31b48a28c64870b0ab43168cf3192e050c42d430982f6017468e8c9519e2050c04782e3032221ac43186bf0712317a097c69101110196024863f00460bf40bd805d0c5a0c241c28405055a11341c684551a020b8c04a8a9b0712022434887750e02438c0978064871b18fc17e85e90bba0e32226c5e90bba3504225c455071b09b41c684ee880b018c31f82fd1a3a33c486d90f8871b03fc14743858c861904316821702d60e14156838d072611546809145194d0e4e3168a93132a0b8c0f98c8e871b18b46798c971a82050c22a8850870b347464a8cf11a56050c171845510c50c26029862d18e231cc6368f61055a0c22177c5230b4509c6087826d8bd2177431f828705f213ba094c05318ee043c6a440f580a631bc6348f6118b5008e10c802280df13cc626406da08a01b2011c5e50bba18b4011821f03ca05ec0bc8c9d1ab6343c6908c59199a408c2b185271ab2158427e812915c1008e806805300de087c0f2826d01ea008c1b58c76804717a42ee828f0c5a0ab40118d13070a3342011c5e90bba0a3c01182ef04de44bc66a406588aa44b41378d1680470ab431687c5144628ac1c4845505c2158c1c5809d1a3635fc0d0849907f60aa407286a30d421dd43c486630db61aac00a81e10256008c03281ef027e01dc65440f584da087c0f285dd00de014c2f380f518ee356c62c85630ac211546af8d49022a105424c40f58bba087c2f2852704da07942f4806f051e18b415680f51a2633446bc905304de28a207ac26d043e079403780f50bba179c13842efa25e346a136c21f0bd21774037828f00a631c46908d05198e09bc1b585e50bba3494293844f150506962f485dd051e014c3168c6f18d231dc7b090e880df01bc10f81e504da0dac0d2426d834a03e42ee85e50a4e0694321862d04da356c6878d5918b20e3427e856315c2049c81e88be84db0ab481c82ad0bba1794293862d01ea12541be826d0ac62b846b78d1109e23462136c5dd0bca149c3168d1b1ae2360427b8acb15c20e1c1e38aa881eb0ab4316911301ea35fa0f2d119214d069602985e50bba18b46378c7718f632041568563159a3d848118527089a31e2097c0ff1a9d03d615684551a9501be0298c7101f2349c10f8d2f077e3414024805318e2336c80686430bca1774678806f0112023464a803106fa0dac28f8d6f21de34ac24a83c7207a01e2037cd2f077e3414024868f0f121c740379023093234941fd8307089e0d4a037cd2f077e3414695845505de43c202bcd4d08aa353a029c053044e18b407a839100a601bc02b822319b5015e02b806f19ba33640e680f51ef20e0c02990ad0bca17740f28fd50a4e3d4480388db1fa23fd207ac053044603d47e5805700a601bc85681e51faa09ac0d28ffd1fea41dc097856303e6328a097c62d027a025c7f4813f20ea015c097807f196613d401390c2834b04bc03790ad20d6158c838412f80a6) (q (ReplayFast.packedGroup 6 0x8e02b8d4d0046015c6a4402380463f2c02b81230bd2177414486f1006e08841148190806f008c09185e90bba3f2c02b82890de218fc01b82f9025202247fe86430c8201bc0f280f48253015c6a48023006e015c11f81e1024617a42ee8fcb05121bc431f82f902523ee47e585e50bba006c05181cb023608a41bf818683c3008c02b8fcb04d641f40f0426b8c8619040f2c3750771015e01b802300a6015c0878c7b18ee02260308fe902b204fc7fe8fcb00a631cc634827b18ca319c023817f0056079403486830f361a3404483bd1eba31f20f2c05303de07cc8428c7080af014c02b81e518ee04546ae80230246426467b80371a7202546ad806100a631dc0b9804706ea0dac1388d571ab20224182840120561a520f2c0370046014c0f28c7b1a7a33f4084809505c604546b98fcb19a232e404c804719fa41c47f4813f031a1af43c486a101be0fec1ff84991ae9079601b8057044218fc17e802303ca045401180370c7e0bf411081e504da05fc023862d027a025c138826b051e037c35187750e3e0dd41b58cf919f60c141a5428f99fe0fec1ff84991a0109c6114836b201d09ae0118fe9027e00dc31f82fd04420794136817f008e0184135809505c63faa135c023006e08847e585dd0bce34fc114826b0df2350424c836b082909b603080370c7e0bf40118fcb19863324171826d04e208a4895426d84421f5411482e083cb3f2c0298c7320b231a4636817f05c60794633809900a63f2c634804700c23fa409f818d0d7a1afc3c487750d421a4406f808907f60ef424c8c7c83cb014c6388c730c8241f4632821703e626e202bc0231f96048c0298057213231dc08481150c86179c1f98d5d196e343c0298c770bca17741ba837d06d6355c6b08d590a4610541f384f708022e7202bc0231f9617a42ee828f0c7e00dc17e80530c86179c02b8c7b1a2634f467e8cd1021209bc1718cb9022a0fcc6b98a3307ce0dd46b24057804600dc7e585e90bba0a3c31f82fd04da042427781230de20e241be86410bca07941ba84eb1f96015c030827102fe190c3168fe9027a0aa40b7801b011206e403a80f504de198468342a99f96015c3168fe9027a04fc04b817f0d161a3c3cc87890d721a8406e826f1a0e33bc330841284e33f2c6618cc902ea025417180890d161e6435c818d027e3fa2136c4ef02461bc41c480611f96015c0298c6f18e64164634826f02fe022434787890d4241cc04c80dc83c30dec08d40378436086401180371f9617a42ee828f1fd2056409186f10bd2078413340f581ea13ba037c06f199508fe0298c7483c3043c0298c7b18e2158c10f8c80806f008c01b8d5b0432048c7e585e90bba0a3c3788d210ac6087c62c4129825213ba0c8cd1f0ac6355201bc21900463f2c2f485dd051e087c31f803705f6048c3788fcb03c20f240c841e5806607920c8c1911a990786316908303c10796321862d212500de01b81150212048c3788fcb0bca17742f3837d06d6147c20a829d03c20f241e684930322344c6bc8cd120a635ac6ba826f080629820c8c4ef05c20e1c0c88a4a83c3190c124820f02de3fa20c8c26f1a0a158c68d4129870e332c0378a4a81eb0e1c525406f84de343202bc0470092331201bc1230de2014c63d821f1902158c10c8c708047008c11080370452079201bc0571a92015c07a803680af00dc094806f021e03e42f485dd051213bc7ae805680df00dc094806f03c1061e1b6851c825300dc01182211eba0bba01bc023044201bc01b8d5b1a4208a462c856318b234e40298c770bca177431f864106fa0dac2e28d610a3a35642d4905a806f18fc03782fd0046088431680371a7a33f469382e304e500de31f806f05fa008c094836b004601bc31f82fd025206440c38129055a00dc2f285dd0c82179c1ba831d06fa147427585e90bce069c0d281cb00423d9407380b2834b069c0dc41878c7e0bf41108d2f06d6088468e8cf105c643d46958095077e05ec8068d250096061a0c8c229004500de32186410c5a00cc018903b006e32bc1dc885110ae0e1c42541298442014c639822904e101be10d802280cb0d6420a40238046019466f8053021e31aa011c06519b2012467380610046338466e90a70c7e18b417e8cd702ea0b8c04a812903ca33b41df80890d161e64374806f1f82434c0f7859303da067c7e6412999c233648538129071243e2094c09502ea01840c885a500de04a20c8c09502ea012404486910eea1c0434587990dd20b8c869823f0322089466d4191839e33ac853862d03be0b3c54e81bd0a962a62094c0490b460894276910080df014c63581cf06fa33aa032c065025201ba07ac053021e31da037c0650046356c07a806f00a60df463b406f98b234e468785e50bba18fc32085c50a3e35842d4806e81eb343c0298c7701ea069424a40f599ee05c402e8d5f077a08940298c771a72025402480890d1e1e243628d2101ea16d46b081cf205213dc1b58d5881eb34840298c771a7201242d184ed2052073c1be8d6080cb01947ae806501ea014c0c840f581ea0194011805304da0aa463e426d8bd2177422a826d055613ba177c05318e23d8489a40f58c7e008c17c8065021e0a4407d80f480cb18fc01182fd00ca05ec02e8053061231ec6898d3d1af233f402482e3012a0e146ba82ef00c6) (ReplayFast.packedGroup 6 0x15d40ef839320c20aba645c05f213512be257849699130efc18384fd06a5320604e8c5c98ff01841de868a8413082403d45c18b820bcc124445383de114a63ec57718b131ee2608f4e98f3138c63bcf4d0c2931d616282e898e711ec21483d91f2931c626084e098df17cc636cf39058a4272635c2c5046a3d62634c5ad18cf19b43c947478e8e0d2a632c1f300d242a48594c638ac60e3a62fc62508591b8e01786e28d330f9c0288699017131760238f5298b7010c0104c0f899a2b8630685f095970f0c278834c958302a40774a8d85aa0964155472d890201d40b741078bc6041c7cf4635888e3dda083ca8d0c12181c2fc85e314c2034c083872d057e0b0c160885f106e218440e824b07a206d440188670a5e18d2396c85b058e2a82083cacb05920b0c4d18607151a0a8406985e30ca22b2c1618ae11576298405a863b0c7206d456082ff020e1cb42948c0f173a2b7c62d8734981f181c5634ac1816a18e41238c5d11fe2b042978c0f18b1317631d8639173a2ba44858adf0e6a14e462dc50718b312fc26f4c0f8c761d6c2cb8ac7173b0f4420e83ea95c32b2c16182a11a4619445664acb8ca20a845658acd9fce0bea565c5e314c20a8454681070e5a14a442d85e301a6298444885e314c2182430385f911420b041e88833108e06d412588bd0c6b18e431a8633097e3f4a546c6050bc62a341618a6111852a363028ae294c30a8484a454f8c12153c515c64d0c3928a605181349447178c7cf49ef8d2a1daa4cac64d0c95244e1c6866d0b6124162cb842c9203193c32548bf88c6128a3bac5710ee9218e398875509ba175c1f448518aa213aa425c60f05111f8619b87d587b20fd23e7c33707f11f161c6855f0ad51eae1ec83f28f53183c07582888f4f195c0cc82fa8f4b158421647a3866e3dfa3a5c74b0e9a1cc43d0c78f07d6173c30b479f8af20e923cec4cb099200823b8c46f0ee113e627c83928f37108c1f580b502de0614253475f88ca1d7a39ec73d05d11e663c78f388f2308d410047898ada192a086c10d02d11e1e84e86128f0315643a0477984a60aaa3bbc06100b60e923bac06100be1d8a3b8c05d00b61db6163818902a51d9e170873f0ecb1e3c30b4763898215aa3b0c6570c951d7e1e9845e8d7701841df868a831b063435d80688eb300f403c4757869a068c02742cf85c60b3a3a8c0290126074c027405785c6426c02b82ce8e9f11ec0b7474980520d343a3c1a300a11d0e01880788e7302a409a43b98b1a0ee2254c4a909291cde03486bb031d1cb67b78f7703391cae0bf826f01b91ca60518159026914560dc825504cd143e28785150be1170e23f864a876f0c5c18a85f085eb05941db82f50c950ede0b2864b1ec6170c1248075079d084e10983b68e4f427c0f34725890e063a38ec0510e3342f403545bd8b8616f4325471589660672388c12b1f8e1aaa387c5851ea91bce21583d90de51c16181834a8e07028407746bba0a21aea380c01306951bee04d80b68b7f037c7f181c48b7716fc2dd864a8df3085432546e988060392373c68b1fdd1b8e1f380b88dbf037c864812c8daf12342ce46d587f613b41ae46d386060d320c3c079030e06721dbc3b700f51b3e34b80b68d9319e487246c5876601ea187c44b0cc60ba2146c311061e17c2142c2850bc60a32037c18300dd01b602d806c8d8301247e646678096199a35fc0cf1ec91ade02f90b88d6b18b47be46b382e64382354c05b1acd013e022804e80ab011402a4051808a01422b5c6270ad515a631385688acf189c2b3445d8c52117222cc62908b113862fa84e08257017409541bf809206fa0f1c05f03c504b602e812c82630174098434f80960d3a1a6c04b069901a602d8068871f01841c7434b80960d2a1a9c04b06a50d460258350838b01240e241c1809207020e1c0490385039602380e481bf011c06f40e1808e0382071c04701c5037602380dc80d7016c03543ef8bee0fba1f6c5f707d90fae2fb83ea83cf017c0f346158be61852157c62b055d117e314845e88b718a422d46a38c523d02159c62b05650ac631582b08c3317cc30c43e98bee0fa2350cf371e691a761628f2689c717d427144dd8bea137226fc5f509bd1a6e3c886ce8d2b1e443ab44058f421012349c7a10e511a463d086de8d1f1e84359468d8f121a6a345c799221100563cc80148d071e643b846818f321c92331c7110e1d198638886fa8cbf1c44373465b8e221b4a31ec7110d6d18963a8874e8bb71d443a145978ea21cda2b2c7510e5915863a886b48abf1e043b6455d8f021d822acc7810e55141e3c0875889f31eac3b344f58f561d7a277c7050ef112463828764891b1d243bb448b8e921d8a22bc7750e8d11463ba8738889f1dd435f444d8f361c52225c7a90c7910b63d3863c880b1e7c31e43938f3a18f21c6c7a50c790e163d1863c86ff1e1c2ed40158cb60052184c0491f890bbe04e80471ffd07960b881e485c318a485b42bb88fe10b215cc62d05750aae31682b8806f0e0c01b42a98c0a3e22147c05318f509ee0298c7284e3014c638426d80a63192135c05318ed08ee0298c7e83cb017404d81410255078632c864a83231e043714187876e3d8a094c6571e8903d604a82e3047501be03780e501131a9402b82d280df122c86782d280af1d243814037843a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d5a83ec5730ae22d3a4e8c9d108c6274a83cd07908c611a44425079974e11bc441466b8cd6185263bc57118ee33f283ac57f080941ce67e8cd399a61d6a835c47320d51e0e246872089af135c3c1507188ca11ac602506f8afa41b61908904a0d7119423588a2a0d318b47aa506388ca11c45b8505f8d2a1c2a82ec3d31209416e1908862a0b30b142164b6788ca11c42358b66a0af11942358c06a0ab19342aa8622a0a7108c538504f826e0af23b1c1dd0ec541162aa90438892188a820c471071940fe235884089eb13d43c5503d897e17ec83f503b8a7624fa81cc5ed0d6924162fb8904a05b018c102502b8a921872814c60b06b2103a67bc3a719ee1382812c5730bee4086810838486370c6418d5023883e108c5f0501b8ae2406a810c69519e9407e12c82d50571407680e857f0afa271a80eca030b022dfa80dc5750ae6270a80cc067085a15941d35015a02a4064439846d11094066237847516994056238846b08e621da809c03b00f1403e576847510bd40360c4830ea00f15cc2b88af2a00715cc2b88b829fff182c28e4895883e22527fec627098215c47f8cf7109bd34f62fe8d3c9f4715dc7d14fef88461e6c30c4fe58bfe42927f0c3df00411d8e2b887629fbb14ec4ba4fdb8bfe18523cdc4810f1a1e5439886250f353f56305840e8baf0fb42e4c5970eb5171e2eb85c70b9215ac681845e8baf0e4c3e28f8d0bad3f4e1f080209f9b14d449d4fcb866a33827e3c2891f8b02a409b4fc1883e33027dfc625094d3eee3c686149f4714dc7cac4050f1a18627c4c7690ef616aa7c3c02104c23e061f085f08e5f0f4c3af872f07d10fbe21183ee8ccf199c08f4f7f8ae231ea7bec4a71f0218627bbc59317953dd639e8f388f8b189c3e24c5f8312317a7b3c56f18813d963c6861282a306240a84f61844a171279ac37906ce14826b9c56f0ae23082628cc510aee30f269ec421198134463168d10875311d41d44737811a1cda358c52d0d613466048818e99eb15c46b947778af21dda676c09521a5332e23b8cca99cf00ac69e4ce58caa3462638c57118e1336e2b78cf498fb14ac63e4b9d88d62e7266cc05d00c2339c7bc8ce500be336c1108cd9044a33b42f285dd1e69335e3278cd69ea7032c67d4f5180320e527a0c4c50ad53cde27e80048baf175c22f4f3589fa149c3f84f27856e0bf2788cf4904013c1621583f098c310dc20847478a5e15fc62c400d98c20004006874685e70bcc0ce4ed1834e072a6c0c5ed0a4535fe2d88c670c3135f62f7828a9af7094c15c470386060d3a333c7030241001600286669af306840e24d77857e0b0c4304d759e0e3c4c2b18ec89ae70c846384d719ae235cc2bc857716fd35ce6b88c3b0afa2e326b8c56f0ae615c45c04d6f93b215ec5e64d6d88ee0fca6b5c60d098e14726b4c81f10520c844104d67835206e26b2c4cf0041358e235842319350a3e23d8653051d0a0e290851d0506182c0774d618afa1372358c5fb097e1ac430a4d5f8afa3d3a6adc4fd03813566240816e9aaf11f41fb4d5582b601e205dc0df0d3e3f5c05d4d4f88ca0f4c1f44c5f98be129a256c4ad092d0636046818c9a9b3dcc1a94d4b8ee6167a6a3d01701bd35167888f050ac63b1a6a0c1810806037a69fc235058a0bb269ec147011a01aa69dc39d00d51ace13786b29a731e4c30c4d3583be3caa20cc5ef0bc61062697c5fd0c2d34b60c484a69a570684360428f8b0e192a01bc037051d32d62328cb49a531c7c8188509206e002406f4d27898215c426f4d258bd6177c20a4d23897e1372292c6551a01148629285df0a4134860e68ed099030fec24b475782f23202002c013000a1d5a68fc58309d534760148051064f0c9c22686769a3715fc2714d19848e0bfa68bc3d107d1345611c82ec8e930c0c3a446eb8dd608f2689c4c70a450b3e0ba82ce8ccf199c0e04c6582f205ec7d146dd912e108445646b78032007c79983f48d5f0c341ca412b855a07cc357812b0006003c63246af8d5e1ab436e86870d6e00140344d1180ee3d5403d4d0f82f20274072431b863617c2683c17f01c934160bc809d02821b7a681c55f0e811ac63c6875509b9054e35881529a0318b43254cff8c1e17c267ec4c109b933ee1498f9c99f3191484443a985920ea2670c4c719c133de2b2875a87531604033838d0ab20ea267ac593098a159a679c58d00ea085a678c32d06760082677c57f058a08c41024ceb9d4e3ad42b18ebc8efb1a543be4ce98c0a194430e4ce39d9237b40f98eda99c3151c2754cdf816a0faa66ec6050c39128e62f84a299af10c46534cd583360bfa17dc19b05f50dfe1bf8cd38b2e0fa2668c4711981333e2c1864a999b0e1c7944ccb88760fc2664c5ff1e9d331e3248216998b182c032442988ee10a43d54cc3877e167c246909a99831d941c24cbb8be632ea65fc4c109bd32ee84e8cb98a7a18523d0c46b0be6108c21683850b2e1e8265bc38708b132d61e983ea99670e1c2b54cb1871a19b42d54caf8b0e085a3bfc77f071915a61c6850709b913e60ef84f90ad1323e31582c1191d16be1c6866d0b5d32b62ff82770c2e19c43cb4cab8b2e1e5479c46a9804a014485e86a8995319bc1f54ca78c0e187a64ec66d0719241648283e8993717cc309878d192f1d5420285d309bd324601e807a991f) (ReplayFast.packedGroup 6 0x16be2d7902d9f4e098462245af9f4e16bc61950258d221c222d7c2531fb216ba796c3df099a42622d7cfa70b5e1a8e2bf8571142516be7d38a1b1f4e3cb462a90f10b5e35ec3bc812303ba11ac2fa813f0ff21fec5a48c1b058a416481285c708960e342ed83890cbe141c3518489040607f4638808f005a411a2d7c2cb08d62d2460d82c5204a2e5c2d783c918ad3cb67d38bd69ab30b142bf85f5080a1dec29b8f2c8cd714dc11a866a8b5f17d4314857f08d60b142028709046a0bac24082350afe11ac2fa82c5071a06441c2873307a606146ac818508d641642ed83d3093a1a8c22c85af0246158c8ab816a9ab315fc1f580b5205a356269cc5071a7145a62608cc8997f32fc30c50218bea189c81051678afe15c44ec4f4d8c2632fe7a68cbea2cb1d5465f4cf58b9233d21d1c781074540963139024a2ab0a542a68f6ca0af415c5dc50e3a2aa438a06ac0d500e701cc6ac51638d2a31f2891d123186145862358463175d26562408994a05719343048295205516b611c85ac886b10d431045ad8a7216b28afc2c50bea112c32f869d0ac616ba8abc06322ad430e861856f0aea15c4502515d88d627424cac5851329456e3138f7119f94566101865f0eb9455e16282351e212ea623584631751455634a8cbe8efb1df42d851538c52189c6095151847228428a7c4c50c02164c27fc1bd09fd453619990e8a21b2c7c16289ec8ec70e1c1d1472f9f1a0b822afc3870642353c39787350246157c3b182bca0bb0c84886501d8642417280dd01b2039452e7c68752a2930edc1ae4ffd8bea3ff28a3c2c51ff94166313857520b145162fb846b1f291d9e2fe8766a2870b2c3bc51418462112c7ac865f22430b2c53581fca22f0f7c7ab50d1846a08cc48750bf859629ae0ee877884c309841e48a6b04c342fc8828b4d222e098412985f3177230c48688fd9165d43465008c2f222a437c11a82c507263e34890812321a235ea88bd1170792445c535ca6b04c218441298fd90cb144be1ef83550639445e1309105169a445c85f825321be271c5e88a15084644bc7ec8b42a25f17cc6368f53150d445e85f9105169a098412990df138e445c5d789f7084644bc7ec8b24a25f17cc8975117938e44145a6826104a6437c88b89dd17aa45047ec8b0ea28317cc11a82c5122614f449f511784a63f6421189c704a617cc88b9141139a2bf46368f531495450621182531ea61ad40918ba70e7e1e3c3b286190bfe14f447c5117938e2e5450c8b47058a0e4c7c69135174d0986130913c8b5f08d416285ae84c3098487ccfa718650986130903984a63f6614e909484c3098419a8a6b0b123f641e486589fb3154c81c84eb026613247ab426188c6437c8828f9b1f4e2d2450d8bd7058a17dc1c9844b1f1a198c88b81231af609841658fd918ad42fe0db90f904c2214409990bea27f08cc2d6513d9f4e306a89dc3df0be144e629e82331afd44de7eb871aa26b048c35a51339ea6296a897cc6d1ea629ba3bfc2350efd44b614a8f9c88b73e3422d512b964a0b144fb42a388920a8c7b7429b85361882894cba71649449e11a85ac821b044c086512588e22dda891c593185544865bd8ba7180d447e2d18edca23b189c202511b898e3f0286dc12321b521462c1885084c315442c186b52072097c1308cf09f830d647ff4b678bfa3f025a6cb6716993e0e7c18616a23344642c0857313b144665a8857513751a8e1e986a2a22f1d7c5cb838718a92e9e1e98f42969b2d34236846316952d365a68467174d2b862638ae0a1bf189c86f5115a22a15cc2ba89c0a22b2dd42c089fca1f3132c26490f89adf35bc2b7857513b5444e2ff85fb14a9444611981fca21f08c4173510d87a224121f7c46b07dd1cbe232872ea21343d415551078bfe17ec5415105866e43fa881c5f31981440632284eaa1ff11fc06683f707b643f61ee8f56a1f743d415c50f9a1ea43de01081330d69279e4fa82e113cd43d612f8261004143ce2ff85fd146943c6314862718292c863148627164143be236846314813f6611a82e6817302e47ec818ea1db0e4c7c68f429f373e6c2b990cf8aea27327cdca150b022e424e4d0cf0aea15bc50c44a38c520e4c7c6847f090e0b842518123030a3e6a4e3c9c70ae615d42b789c8a1d715d42b7898aa1d311fc066843f07f140e681c84eaa0d315bc2ba89fe9f9716247e54a6b8b1241a2521ca6b08ce290a873c12308bd438e370870b05ce0bb41658185055605bc0ee806304014386165818505d5437e3148c16a1b706140b450d588923db282ec62920b9434e202870905d90e9603383a4a1a30b2c7ac50cf98a615ec50a50cb88d6118c5d549c7938e2e342c08a10a19311bc236887a938f15e42bd89c6a187430c2bd85771405431e2ff8a86a18730ec2bf8a1080ef00e403b50c188da118c5b550bd88de118c45350bb942a15fc61f415188de054285cc48714d142de236846316d142b6856846308da2dc2856cb7b08ce301a855cb7308ce300a3c3c5f30f0d42a629d8816a14f3d3430950a18b06131c2a184eaa133182c2f850938ae215d4414508f887e0fca842d08508da11bc43c508da11a2bc423a8864a11b11b4237885ca11714ec48f508788ea202a842cb7308ea22b2841d08316f611d445b508388da11bc43f508184623d6283fcbaf08ce)) (q (ReplayFast.packedGroup 6 0x17128bbc58322eb0cdc6704151858e05421dcc075077141e6835907899fb15c467e477788da1dda79fc6091e7d01be023806e84bf097c1554cc380c2330a332c0470cc931960b88c6480af05d402b4d29808e34a28b9c17321751d5e02e8756a2e300d47d550758bea41d264bc5f5192d44f623383849adb10f46b6473d8e7a1852175c2c5046a0baa7d9c25b1f652c0616682e695df17842f180b2817f43d401080bf02660f8489e433189920cc4275427184e22bbc2388b00a2df059c5608116a2db17b42ef82888a2f145c2f8516b83321d3a8b0c60d0a45457e2b9915788da34f282cd0591691451e1cb8022a28b0f7c18e513d81d202ca89dc60f2275303e1288c0e84f7077c0fe427188ca119c576426d84f609c413651338c5218ac5674aab8b0215d4555512b8b0215d457b4f818c163e02887c4c90729031609980c502d9443623584a6a1f3094c84a50ed8462076a871c2c520ef0afc4d14271844641dc0f98270a1c3094c13350bb8132037a845c5e91fb141fe2b181e2a0db0e640114fe1815a3f840774cff99fe418e7d99116a0bb0b148874d979b2e3b5c0e68eb6909703ac668822710953ede7db8a1aa0b32bac1668a8a9f2b17cc7ca4cff84a233fa773cf5305b93a867508f1b05c63b9a82bc2c1058a2a8281dc2cd15cd40b62c08204a04323e448582cd123d40768b090569fcb0a2c05685f09f6f31540ef8aea9f67183c7c04fa384aa095c0104cc18be6441c660425b84b63e8a362c03d0d893e8e12e80209eeb11b42534d8d8a6a25d26b2c57315e1356616682bf1ee934e66cd8edb039a3aea67cc13d02d933463078fb299933bcc76b82e31d290036025800c982b3bd422a8e7c982705943254bdd857e0aca053c47b1201029605280a70be12f3e5e78eab03a236321dcc48107712f3e0e781d31b112ea62f9841f19a11d8623d8760971b418c83f4b5586860e025a0c3af0c9527ce56081188d9f17fc544461b8bc20fc215cc2b91ea6186c12980d90d6a09346398ac108f60fe40cb83750231186e21e824c8573094c7ec82b88b7b11942388a408573094c15c458f88ca11c45b542b985720f34126455f8ae211c481044318c4e2f4215cd0c305722e8c2c790630b7a10c42af8b8d14222f3c609455f8c36157c5ca461b96da27cc16290208863437c2188d5913ee157c4e645bd964a2d0c2af8afc8b1f437c5d1907f0b1d10c650a90df086116ee29d891a8b1f27745878bd508630b142fa8fa28573094c126847b0c5a0ae45d1901b086216ec30d8a13182a0f4c36786570b7a163a367d0f116aa2d022dec65708f618b432585bd05ae33e230dc2b9174610c436785bb85722e8c2188bd68b1f163c3254431849a11ec32784310c5a24042c786070b76186a5d1c3c704991b3e60d855f172d0ae615c901b1f4e3f648788bd716aa1b3c5d190f1172e157c5a08a128d9f1b3c5d44bcf858a407215ccfa71fb20ae222dc45b07251c3e3988cde85730ae462a46a3849a194c35142b9849a18b46008bd707a20ae4329870e8d4711ec68042b994362d2416290f10d4617d4126847b18ae08d460d846520b210142cb85db0e120fac05a82b90246457c22f4bad982e11945e84b6f8c0a193c2218fb696ab2dbc232846716a92dbe5d6847116dd2d065e78b41171e0b148364ba997ba41745b742b9857243840b44ba387a60f5c5d1426188fe0fca126c24d04c2308c130824d187e094c7ec82531a7233247cc824d04c22ea2664ccc91f3234e2664ccc9049a09843138a090aea3d4c6b28a7f0bfe17cc66084231785359659b82c5141134e612682611a72118c6064d399992189c12682610d6a048c69c8d651a7a2fba6b2c57514112e6e2108b9a9a7b17cc69e4d39a21a1d9c58982c513c13326816824d84a60932636c46716e92fe6313846721d92c8e30585f1130b13346b24323883e2fa2126c24d185e26141268f5314ee17fc191895e94c714ec4af49cf865e0fda4c2c24d21f10c8e26085710645251e69c84de8717108421189ce849b093406c8267053a0e2a251c5711e990e2e25186b502460e2c31484630ece3d4c7cc894713c6235c4c289e78ae2130429d8cc8928f17d42bf89e7128e2c5c531853b058a3f924f3c57f0982279c2ff8f4f13eb14ec4a649e78bea23ac51a853b228d1d9e21087668717128c06c847f04c2254c1c589f7164a44ac60b82310a76438a22ecc71070e1d4c7c6845c8f3310ac3d544a381b2099c14e8fa70d6a43c435181230bea128c60a8b411426118c16283931f1a0b847cc8bf889473e9c251846318351b3e59182c513e9128e7d380d90d6a048c89e84c121e21a8c23f85f51f321b3c251841b07f20c7c27087530a0e3e341c682e1058a2c6a367cf9913ce1cfc34a84e10b5f0c7c87444a39f3217d45a48c01058a128a1c5c571217509367ec824c864714ec7a7424d8b5e098481d91611ea60932127c53b11c5093621190df0be6093450a8b43150e42ec636424d8846437c2f98571049a0e148a2853720421e6452583c91511093635a81230982108c86f85f3027e44ac1e9908b058a1f043e1898d0bfe3ce43b2878d0e7e1cc43c2875f07d6353c126824f07160c8c00a86cea117108c2b88a3d0bfe422c7a650478456089c290503b961e17cc8b390df22c2277416284050f1a44cc2ff903b0c29) (ReplayFast.packedGroup 6 0x46b40548da300ba02b4055801d21361bb47e7851b1b5e004c6c192231b4a33b42d4837d1b75004e8d680490152368c02e9037003a356c0098db29ab710341ae84ed2021146e1118da90342356c28d8db2a35b02a46d180ad0156007403f817d02e205ec6dc8da51b5e08ac911821d044e36f46c18dab1b4e073428d8c4b1b65146e64384ef081a36ec281835c8a2f0e646da440b815602a41e283c3077e36e46d98db5081646b2289c5130a3617c2288c5110a2d461e0e69186a05f0c0c1e184ed069a1c8c33f80290b8236948178da7040e48846d5502f80520c0c1e184ed069a1c8c33f821b1b56024c02845c181220142103c4ed068a16446d385211b5a08742e082071b5e36a40d080fb06e636846d8826f080207148178352a47308846d34d299a520d2a91bcfcf1af148d61b58db2a46748546c1523186d236ca917c3791b6d19ce15f8672a45b19d4872448f812a024c6d292231b05115e1fe918d091e115c38f522b844236a26a6c5a9048113be1118227043a36a46d384ef1b550dbe1b78dba81c73534071470384de0c24365872308021c0a1a8c4ed044236a410d8dab045236f40238c8b04f21234818859f0b5236ec28683511b6516fe1718192801705fc023826f001640dc833865d001e0712005c009001616fa140c17302ea36841408daea45305d4345427980be40da0dfc279037e09fe07d8dac84f3040c6d64101820203e40dfc0eb04d2020464392151b06048413e827f04f2369c0df8db3229213b41af83691b6236ec86b81d10cea3fe40e141bf81020f0c6de8225043e36a46d581a1039a06fc800d00121c9316e1468c5aa44f03f46db4d2b80be34aa912c2231b51488e0878dac9a970df46dd85a9078613f491080131a9548860e781cd1b760df46c1401389fa0f0c818865d069a004c6ad4599822a36b2277c4f3039e412436584ef0b32158c90fcf791b6916662d484f30b3148761b58d82a4370d6490cc4b3092d13ee27d8da0a42f024407d8da4a42b03fc6d6435389fa0c0c1e18352a427083c362521182823a0a907c57f0afa2732582cb2708462c12906c4231305482e59e8ae3059a2a0a904ca7f166e0b3456f52079372263416689a2a40b2c3c59784231691480e50d8a0108462772392c8e30a6a283a356c30315951aa604586a8825b05e428486ad089e037c392812c98bf0b1c62f4d3998ba34a4008834a979f2f3c69c5201815e04d28ffca5b15760b3458751fd958e29a41668b1ca3f705346774bf98ae62fe26f9c38700ce37ca8fcc5f31eb12ea62fe8ba8a3ef0f4420f83ea9f173ce47c58f2aa3eb0cdc73c51f388ee10ec3e751f1854210d261bc58d1ea915062f185ed0a3912460128541186e124433f4c6b8af631aa772c46f058618ac0c490d2945718245154c5f88de317a756cead09ee3b926c0c5e31b010a6e3048449053547be0a1818e8257050c09551ed8b1213aa8f5c0c301d210bc08e48538c4e15cc23a8404909b47ac429846b109947ae2378473156547a6581846f10bd429e8538cfca3cf11bc2358886a3cb22ac2378c069e4f3c9c10b4c6da18231b460250bda17a22c42348c04a3c7189c2b79102a3c30b242378404a3bf0c8467e51dd83d20aaa0d1c1a32315476e0d180548eb30ecc3ac51d982fe42ea2b4c4bf0ad1456e2b8915a8e7b17fc39e51d78b4217128c4c02f231113fe30084fe8a9f0a542a751d5814604da8e9c4cd0be1474631582bf1eb109ee160827a90c7218c7b251cf8c561e1a8e6c2c505cd472e23e833d07e13ece7d980208efb1df42714275837a09d28e4c045012604ba7d6c60f1f593e162fe84871f0902e604c81730171471e23d8136a38b00c403d51c3807601ea8e0d06d061a008a8dfc3d7196d3cde2ff8cb89e0b11fc1fb4e7987b23c12633c05f00ba39e2625c3c31e6d0c9e0148305073a0c9c61bc08b009d30d630081bd22f519ce79582cd0ce525be23e83f892c317dc23984048a57258461b896712ee14ac4b7496d98ce16c24b0cc3512da2594298896092db14b429b896c986b14d429d853d186930de6258c410a6630da625c52f0a72312a8dec26505fd46ee012806888bb119c22e51b9813a037a8dbc53b102546d604e812c8a0b14142f84e0d82ea38328d9c401084946c601280508563092c15851af84321de26e7c05f00ba373a2c5c58b09d53076420880b037a22ba5ddcc1d1776108c61b51ad86260d728d5c251052200fc13347838f06166a8d4c3c50941469e16b877904320be245fc487117d469633887971a5d19be3378d2e886b181c21a51a39f4600840608266a0870a84326904294570a5451551a184a2212a64dc5370aee17d464d85cd0b963fc28cfc0d3087e0fd28cec0d91f39466e16581bb050d46661488f9c9f130b0c20242fd848e195417e45679f12159a425c2931095465e1d883cea32b15e44944b8f987a15f45c7519383d209328c8c15d026d40260229008a31f06041ff90baa31b0f04382518b87760c1c1a5471d873a1c7268cc49d02ee346234cc0270d310bc6178864a8dd30604374518986060f9c19251878126013a8c2c67b00a1460e23684a0a303049c170508f88fe03348474275849609d265eccbd00a145fe19b88509ee33dc46b04c6798ce18528becd8909fa364a654cca90c2545ee12582cd04e945e62c38655048e))) (q (q (ReplayFast.packedGroup 6 0x1c0c0f382f683e3012407040af815e01261be8dbb009213c491a404986d636cc1e183751b620c0c1a687211f9e01246d381f11a9636ac90a8da104de08746d741f186fa36ec0e18d79039e36a410c8daa809307c43f8836b1b660f0c1ba8db106060d34391804b244636947688281009244c20f8c36b1b660f0c1be83751b620c0c1a69031009616449118da50002148401a81a7004213341418da1043608840b98dab1b52123c13c41e781fe3682080c10101dd07460e6848f0d9107066d0817f09f503d61e1848f01ea36a402f81c11b4e488462541c19b6e089c7688daf04fa3684200817f1a7103d624780f5044207020c9cda902ea09e207acc4b247103766dd922f1b7636b410f8dab03a20df46c180dd1b4a123c872867b0cfa113c376848f0b22320c642822b044a36bc6d4817501ea33b417181f503e2064c24f8cb083a308a40e0d2211b4d03769118d8301ba07340e840dd891e08940e08da90cea03740e8c2291b4d070691190e51b0503767fc830901f6368413780b1845636ba04bcd830122369413f8da1091e36ac10d8da7043a36bc13781d1043e36f427982191b5241247fc86750d8e142403f80dd00060152037c49d0b7d002e10f8da5001636aa009c6bd0cf21702005cd83045208ac6d386b31b5d000600e80011b66002c1e083bb1b7236d41ca83c70929002e03781c11b4e00046d980131b42025c0f38dbd09fa002c6d7821d044636ac6d4922120921b2c3918c8906a636d47ad8db0812f01bc0e08da7000236cc0098da1012e01fc2478dab0162087c10c80e51b7a36a435284fd246d079e03781c11b4e004c6d08097045608946d78da902fe09bc55e406f87f601bc24c8db8838301bc6dc82211b52017c10d8dab091e004c6d082271b5e05fc04b85a718b901be0008db3012e004c6d081c10dd2405c0378da70302011c0248279245507060378da7043636ac2478269002636840c080011b66100c00d8351039501be0e08dab000236cc0f38dbd09fa00046d980131b42025c10c821d1b5236bc137806f0dd1079e0e0821f1b550706247801d0382018428b41c1802636840c080011b66100c04b8c5c81c3087c6de40af845236f2024c48f043636aa000c36b1b06000427680af002636840248da704de36bc070807f044608746d48dab0342073480081c081c3004c6d080af0092369c1378daf06d6360c070800109da08741118dab1b52123c0e68d2a80930dac6c180e1000202bc0098da1008e1464286821b044236f46dd8dab1b52089c2d4848f03a636bc0bf804919160b34376824081c348740708001015e004c6d081e71b76074c0e880891b55079e2868da704de07346d7821d1b550386070808121c9038605783691b7602c46d581d30cfa1bb433a8ff90102000405780e11b4e146411382211b7a36bc6d48d4d059a0122070c00109da02bc0098da104de41249128dae8163004c0708da08003004c6d08097003a0d741fd836b1b060004043808101be3f7c0584131843607446d34001815e004c6d080011b56038610e8daf043609bc6d3400186d6360c1b48dbb00263684247800102fe36bc11584ef1b79000600e835d07f6004c6d0809701be31742848001230902be05785090cf60dac6c181311b56123c058c35f21ae36c2057c0131b42007464381e71b5e081c0bc8da3015e02c4070835d0a1e36f41b484ef1b7503860098da1012e0fec07042078026368404b80dc83cf004c6d0809702fe0372098c0131b42025c10f821b043a08646de8da71b5e36a41b48dbb09e635e47e786a50e5501be7f18d78809301246d5806f0113086c6d340498092368c05880af003a006c643806f1b4e144c1ae83fb040e004c6d0817f012e0224683406f802636840bf8097003a09bc03786ff05a501be80b865d01ca1b546bc4049a43e025c0098da102fe0124098805f03ce369c137806f1b72068400e82cf06ba0fec8338d0f07121c9a167c4ed1af21b1c90d90cd059e36920f3c05f002636840bf804703ce322c24682291b7a0dbc276850d1ef236ec6da85a90ac6166a1b7c0131b4205fc04b801d00360d741fd9067040f09a40e541e7845236f41df921e80931aac33c835f06d60da46d88d830ea236ea009c0131b7a087c6d582291b4e01240548da3045636bc1128da9055a123c8d68dad01fe360c07d90e51b4a19d417186fd05a101260e69232802746b40548da300ba02b40558c87002636ac10c821b1b52369c0f386c306de13b482492151b0607446dd80490a0636ca024cda700920f0c86280911b4a081c913436f83ce004c6d5821b1b4e01240548da3235a017420590c5242a36b490b8d8283cf02a46d180131b5608746d782191b520ab410d8da70342007482681e70ac6145a009c0ad0156007400d8c870026369c1b78db30a260d7407681ca86df004c6d3848f242a360c1e1801b015602b41b78dad0152368c8d6805d003609f40e584ed20690dbe64381d31b7636b413e81cb0a161412009d221091e46b40548da300ba004c6dc83c508a6360c6a58db3091613cc1b7448b9a9636cc9118da50092123c84d86ed1a5636a41118daf19da16a41b74453a35a01240548da300ba1b2481b4013891e005c00d80130786102c6d984ed06be0dac1b48db11b0636ec2d487510cfa1bb4245823d08a614fa009c049091e) (ReplayFast.packedGroup 6 0x218e06180d100411b260b886c8909315ec89345998afa1662032c60b00c9004e014801284f715d413d481b88ce46fa3f0c05f23910ae626982b88edb11bc3b645bf887e16fa13ec60b04f91ea61058fa88f4f00d40d2479f88fa273a136cff504d91e1604591b08ee70ff48c6472b88561f82393c161067d1c860ac91d48e2b016c6e7470784a2418a381c5f716cd0dfe2fb837e8b8f18a42e3425d84ba3f921d2c46f07491bfe2c091388ddb15c483946e98afa33da02bc09500ad1b56236879e8da7126c8ae46cb807e3eaa364c08d23dd19960bc91b88397072c13486648d8f07cc8dd46c38bc235f2360c0d7018e2612359c46d0642108c431469981a61e62341c43f0f9d0b961728f7c8b87161c2e146018726418415842758c0209d233ec7071a5d19a62fe842308d63e0a32ec54d19d116fe068833907e9169e2bc85aa8b3f195c7f387a68b3b0cac1f8459b98d218522ccc47120b514fe2c68d008a370b242bd83848a2f0c7c85045138a9a43520f3c65503cd143e2bd91108a1b313c62b859318a9142e14991a3019e3e72282c2c900ce11d47a48204866b0cd44284503898e426227dc533229d13be144822705150ab675382ad1d5d12361288cfe8917123424589dd11c60a84277854d141e169420d8ca70ca209248d0898d037a3b4475544ef883a27a212cc2d504b21ea2246c9dd091a122a24cc62b04961e12246c41d13d21234247c23911c5123639d89b88917126c90144538872329a20ac04b0611102e2108f4c88130f442fe8ca887d305cc0c743d587aa207415f881a87ab0b14160884887470b2416389ac86df0b2416189a080930efc024435d8c563e221a9c29d21c1020638d86770696020402840bd87ce02f2009c0131a310d4604d8698869f00fc01d816c869b15f42b98c3e867f00e403c43339f4641b42f84065886e0192197c4230f0d0c2635683c30cd10b4e00d801703710b3e2c286531e890a0e29e8cb921620762140c3211ac109fe19f8d5684f3174c7a7426f980e09062fd8c110bfe29bc2fe8bdf0bf203ac2198241038e09bc1ef835b082909be149827904dd09f6266835b0a3909e601f8035023909be01080c119f50906128829319a108f61ac8d12840f121c5ff41f18bc217bc14441e7848e0be20e8c4670ae60e1c1d191be83870f648e541c18592160480c41bf866625ba0c9c33707ea17ac42841318a76250206ec41f01b903d618f84e281c711fc1f983711e0903761e8832108e20fa2058c2c520e902be5318c22812f0084799832f1e090226051919080df025481b4049860a318a005c3b100f900160d38c5a800710842118afe800300040018db3011201246c1848f008a001406e82251b52017c00590370cf21d441af8db0801700140018db3045636bc0bf818302ea36846dc8da5081a4862002cdbd000636cc0008089012e369c0248d8306d207446dd87730b5213cc2cf4001800636cc04480971b4e01246c181cd091e00040e08daf044636a40028dbd06be36c4014804f06d219d46dd8ff909e64122002c089012e369c24780491b06073400081c10161000604380031b6601246c18089012e369c2478001037e03bc204840d1b6e36e41e28dbd045607446d786bd1b5a03ec0378da48007000400280870006002c1fd81bf01dd001604b8da7015e02240248d83039a123c00240af89fa13dc06e8dbc8017022404b8da70092360c0e6848f189636f406e822509ee36a482486cb1ff21c8c33a834f000e461a001c089012e369c0248d831b4236b405784ed01c636f400580f50162073413781c30d8e3fe428486751a0e000c8c340f58802044c6db40e38092360c04480971b4e07342478c4a815f022404b8da70092360c0e6848f008a02bc6de84fd07861fc47e440af8112025c6d380491b06073424780dd09ee08940578da881c30f241ca4097845236f404480491b06025c0e98dbb1b5a0da41bc83731b6636dc6d8902f01e9025e1108da900be089c6d782291b7a123c0248d83012e16a46dd836906e636cc6d883c3060600a402790090cea060c0ba8ff31b7236941a584b31901025e1148dbd044236a41138daf012e123c0248d8301c248b4341859c81c308a46de82271b5e01246c183c3078a36cc6dc836906be36ec6d887510cfa1bb46768f5d1b49025e0248d83091e017c02285631b6a3d6c6d88029009e19d433e8ff30dda025c11e8ced048207bc0ef8dad1b4a0b7c07d8da102fe1a2c1e183c51b6636e47bd84b30e2a0f241268908812f16a42ca85931b760da43698db2811336ac04b8dbb06d202246d980971b760dcc6d8830301ba36f41e180e10092360c022834d206208740718daf1b4a0864048819281c736cc04b80dd1b7a0f0c6dd80e1043a36b46d7837906e603ec6db8db11b421004181826f02fe038a070c21b1b4e025c070410187aa25d2070cdbb01ba36f427e9230812f022404b84f301c1025e0248d83026201246c1821b1b4e08646d48097015f40048244049809207c46d54049815e13b41b58db3009236f41be8dbb24463694000848f06ea36c4114822504560c0c6d38da91b5e16640e7805f034241240ba8db70d821b2c38187231b420d3c1fd8100815f0dac6d9837d1b7602bc6d384f7009236f49118da503e236ac0e783751b6208941158da91b5e16641718db7122e)) (q (ReplayFast.packedGroup 6 0x1846f04603847208d43fe42a98876078623b83f8821f3ccc1fb40ab8156069c1ba8227021e001c06d8035022a0a4c14e82a10442086c3bc8e091c160dac0f090a107920f3424b8603169230045458aeb059a0aa2301c603161e2cbc48f90f315fa31a459b853b0d65180e301894d16ca2b1c5d28be917de14ec1a682bf14c6358a301c2a923fe107c75084031d3a0b8c77041e186d600d40d3837506fa02ac1498e0b000e036c704822704421de410d82a1053a04540dd804d03c20f1c53381d5191217f4366828315122ba45ea917b083e4692141c5fd0506242c301892e8d9b2d1c141891e83ab15040ea8a8915d2315c5ea8b47059a107c76f41d583aa242c497891f12f6180e49f862b057e15e45d441d583aa14f43668a8b1692180c48d8aea94cf08843bc81bb076a2ffc4a68a69180217fc0ea82830d9a299c5628b1b12371bbc8bd4757898e06d428e85f917fe1d5c48f823511ad1d5e11c828316350ed65ff8b1d047225320f0c0ab006a089c110821b05420a741e78fcb034a163410b9197076a008c0f045419dd21004771436da2763eca055c37d01550aa6154840307fe3c5a154cf1908023c6a139c4010ead02ae01a826704520db2003c1a7006a0df400380f301fe38ec13380ab04a2468c114827d01dd001e1be82a9000e086c7688221044e08a46de829b123604140848f531452391417b8b0d1c9e38bc707854104e52c3617b8b0d082a38ca586ce1d1c29246e00387d799f63b422a0ce211c9e0b8c71f44a9978e3f345e944158b522cec48d8b44800f0df401a8229000e043c082826706db150405ec3571f45001e01a81a706ea0df41138e091c1608843bc821b04520db427682a91b720dac5f38007021203040658a2912ee2614010817f0a3a0c0418e85dd19860f1c19f8dbf017a370c71140bd8e2a391420a8e0d1c71001e0d3837506fa089c184836b06da086c6dc80351c12382c1108779045213b4154804d02360a846748007095202f420a8e691cb639b47288e0507ce0b8c5858b0d0a7a243a05ece3f1c7238f471b8dfd1b9e0c0c1f3802f0e3611347eb8325017a0e6c09f8742882b025420a82e30fae16a472c8e611c5e0c0c02f8e0c8faf1f5c62b8b191616107c6db44159c9e392472384151c5112a60ba8e4f1c9639447238e351bfe16a41f38bd4800f12a40034ce98236388470b8ce91c2637ec7118e190b520f9c52c8b0b059a2ae2254c1751c9a393c7258e511c8e38d46ff8dc5095216a41f3814702de2232003c0071c4638c46e68e511c823814015814703e60b8c0c640079b8236fc6e180071ca6392471c8e2b1c063724171802f028e36ca003c0071c1a0c0c71b4dc180be016c6e040078786012c706806f000e0044181868d1b8e38040a380b69b8738847088e1b1c32105602f84149b7f370c709808f1b7d370e04a808d1b85383602583c3206536de7338e5d082a395a661c3cf0cb22d061d68b4086db0df41b6810b022a330a154c37b0551330e1338caf84521502154c1a7006a0aa470491a11da10aa6113821b04520aa2184c60d1c850aa61ba8caf21420dac1be85411b6e00d40d291790b0e069c15483cd0792169402685c51c16191c11082170e86125c065909502d2048c66183970611330e6748dfb1c36386470f83fd07ce2e92657c37506fa0f2401a821b1da2088411382931ea645b43a18d1f195e0692184ce0d1c9a0c247178e271c5638b427880950096330a726c17502ee3932706ce631cd239047288e6b07fa12741718b1086130c2472e8e391c92397c24e82e3165d0c26744804b00be38342b180951cca0c2472a4e8997f630bc62a8767182d39c643183f49c87094486c4e3b9da203cc67d4e1d9c860b8c719440b8bfa102a706ce271c82158c71d4e0b9e66467a704c06507be3f4a6fcc19708f605a2607c42312750c6618c8c0e9b9f390471c86ad1c6d36f611382210ef1246e29a891a9b77107c21189409b730a7417b4db7821e3fea6dac41f17a925de7b6829b1da124764bb88e1046a24722ddcb350b762d126d8c09d1d111e9e1138db11e3a3824789810f1d4a0a4c0ba87a70442086c7688ecd1dd63f2c17191c51bf2051c0158db383e606326d8c2651e2536be23690869b5b18ac5754dab8342078a0bfcdab02f205cc0bf8e709b5736ac0b8817b1c2d36ae7068e0a9b53154c21a4c8b991621f42378b769b4f17cc85247518a8e35aa375c3ff0cc90ad615a920083a7024c0e986eb0ea1369601a85149b470b7487a86b49b4304f40b348f7a1c23e7416e48ed91da23dc21188e88f4b1c1401491da82a3054423787a49b0f452c7a14d839b062e0c2c08a069b0715fc2be89ca9afb15e41c94d79887e06fa6adc5f50aee0d726a6c5f522b5352e1668fb5190d34e62118cb49a5710dc08c4d0f8bf614d430a4d07979a15cc5a94cffa15222f227fc4c509fd33b667686bc99ef200c29e886c83e307c411386c299db405c3324ce99b0e03fc70e4cd188de4032645c46d08ea22ca644cc5712f608e45a44c87859a0ac2552d1e908e611ac4324aa39546108c5524c8596a215bc5a94c83924e15dc495406d8056023c0364c69966e15c45a14c6398a615c46214c4b8aee15bc61f4b67966a15c459f42af85620abc3328fe320912af605580ee94c717fc53446038c062a2a4e7c5fd17bd) (q (ReplayFast.packedGroup 6 0x38ce5e58535127d38a671480e70f39388e2c18ce1065a388a557caaf08422aca718c365000e344a717cbb908422e92001c0031622107c581411d814a0472716d1150846446244ac895110938ae8098216899714a419884eb0bd6132c7384e298bda177c2774e27890e30aa711c1b10a1538862948e1fa2f208ac0f3426d8996218a0e1c42f038500de01b826c9c3b189c5d44e1b858a0b1c4144e198c5a0b3a701c9af05822a5a54cc9b105822a621eac423126d007e1ea8e0305860b244c74019803e00640dc4b4f88ea2d3a571ca0f05822b8a6e8c62b1ba137be6f7852d8a5a25a429a8c389c2f03c4142452d8a5a14ec4b84e0b8caa14a412291d69bff11ac23889249bdf36cc6f7484f858e213a266c5290a3e14842f584cf099a218c6ff46c18bd61b040714dff9e6a0d7c1fa4def9b9a37fc7a98e171c160f341e490150c2e1e3439889f51bde385270bc3cd0261385649f853b178504c60988e130a762e6e5cd8bb09c2724c421089328263408c20f8423026138460d98984849f093c5044e0f858a265a706c91f0a762cda705c5fd13eb27d45f74e0588fe17ac36083f29003200429d88549c070b1c1ea4ac988ca11ac56445c58c92191c2e246cb8d960fda700c46716b537366e6853b0a6e25e26dfc62b1b7d37fe075852900ca0d642f58dfd839245826fdc5810a0937be8fb80b519f537a60e391609bb3048c3b38c0a9baf189c61f4dd18c4e2b626e7c0e702393736621853d12d137268f384731159371e5df853d12693716163896087bf0f7c5914dc385ae44226e0c32109c532be1e98cae9b4b0654065829d19ca36940904117832a032c14e8ce51b4a045a6dfc2c120e905ae03a848102d536e632c8f549b6f195c8444cd58cae33522cfc1990b3d0ee624083b89a07340c40d4db588de369a674cce90d6936ce1498db082a7054c22f4db181a63e72059c0b304fe00826b1c3f71ac30f741ed81b3082d34a623f83f307ba33e204bc47f00ea05b409981b3035e025a691c4631f0919ce0ef867299d30b4c09b4cd38bfa369a3b2c1891a7d19f6243867c8a7f17f420f876489b314fc5d144d78ae62ea226ac1df0a1d0dfe2fe83d10496136426b84d509b60dfa26cc5fd07a21e1c309878d0e62126426c8d169993032c3964cc388e20c8433785cd0b9e334c6b045998b323d921dcc075077205b41c190e6815702ac6934caf893213646a74cab83be1a72157c2bf04960b342ff917b0e060abc13b4c9b8bfe369a055c0ab0eb91bb61e886ec85f70a7432b82fa990f16240944c698cae412a5f4c3d109312f061618c9a959708cc4b64a678a5e348a424c593109125de12986b4909714c442549058aae0e02425c5fb0ade164c2cd47a78c5244f228ec46b0846147430b475780fe0142366cfdf0cc91ace3ca81891f7d0fbe2118cab07dd19be2be86b28717107c33784730715135e26b89048b5715f425f8f708b2b0afc6434541859a0ba228ecfbf0f2912a6302861e882b15c48b241cb8ade072a1c5c41f1a2d0c2616082c310610bbe2f685e3195e148a141c3650a4509ce7c885ef053a09cc14142e392fa0b2441a42838b7e468c1958e0a84e709547c841f18b2a16aa0eac47f07f1072e2c985aa831b10fc0c9417f8716277c20f89d28257158c76a40ab8cbe09ea003c37d000d023e02d80611bad001e0d381d5006a02ac1ba8ed10212001c06d822722da030401081f10442086c1b5831d011e47b41d783b1042e0692047c36b0506069c0ea8227000e036c05581051da204240608dbd019604d40bf803500420c04131884b01a6086c134822904422f044bb87430e2a023c0c68edd1d36025477c8def1d9604ac743418d81b605fc0e58ed3031a3a320e5c50d05ee0ed42d484150952107c664418d808e0f0c56584f10e3e40c4706850900de02341778dd0811f0dd400380ab020a2f04084897703aa069c10d822704523b4406d80c11b7a032c09a828304421c54047817f006a0084180826310960bdc3d3818d1e020f0c0e583b51a5202346f441cb8a8202541e184011b62072a0c6ce8f1d3e3a8c20083b4811f07bc0da852b1e2606347478e9f1ce63764751808f078609ca0c6cef7031a0b8c76d428381560dd40ea8ed10212001c06d822722da032c110821b006a347c0d283c90b0e0a0a0eac035061206940ea85870156032c1e4822104360a0e3a18216831b3a1477f8e991bda05e40c641d5839200d405581a706ea03040698109178225dc082800701b6013410d822704520bdc704898500420d5c28e8be70bba17e418e8cc3078e25dc10d822705ee08843bc81bb14ce075464486cd050636d466443098156069c1ba80c101a604245e08105000e036c01a804d19c2191410d82ff06123824010835717d208a4263851d0bf242847e58977044e08843bc81bb18d21d5c64482830d9931a64bb81d5844e06ec0ea8a6697d32f04055810506ea338432290a11f96069c18480c1006a00841ab800701b6382411082270ef2086c08482ff01a625dc0dd804d17fe07541ba90a1015604146708645036a086c08482ff0ea325e450c8231168d0c2600380db06120dac11587509783042c055418d805a050c0c647d7883e2fc2055c0ab0fad2c6e61d8c0b177e2e9c5c04b0d846208e450b4ac58bea17dc5e04a638bfa298a48dc05f00b6) (ReplayFast.packedGroup 6 0x45fc198826d03250fde2f283f695eb189c2188423185d29ce5e5842318552956392824f100128767328803058a1ff2392c24f1c8238dc23783c90e4920ae4d8882b058a21a24d8c2c7059226c24e2ca7308462952392ce41138a0b2439249c59f36373c8838cc11c7e3634714497d9a6a2b5a479ca0b1389200671b84231c651ffe16489a286b7093c29642b5856a28a4133424f879a1ffc1ad824d049e106c1e480d90f3307546488d28849f1ffc126835b08fe45dc6e7880101b21e6453188f30c2e1e3437b901b226625f4057824f1552383447691031a6a4302472c2c1152920063ff914d06b70f344008fcb169a0d6a400c3cd06b602bc2358e1486b70f341ad45d194ee108c52d435b91e620043ff824d1b9e44cc2e88e2d11ca0d6c0018dbb02fe0b1411891f91d4a3a7a2e8cdcf0ffe093447988010ba20d6c50e8abda0ae41dc4dc4a1d9b9e298c30b878d226617cc7cd84048ba344cc80d8e9b0ba217fc4be910291e723cc2c18e0a9313133c291497d849e0b0447648f39b9e1ffc08bcfd9022e369421b8abc91cb2bd405748cd919a0b1415f897c919b2874160897e90033b847e587ff049a20044668e5b05822622466c2c5057e3a72400c7ff049a3b847e58e9b0ba2383475180ae8ba317cc47988cd11ca323c16085d110013a8e70a84231d453b862c287ff0caa422c7aa4e619cc22244238887e9cc311cc23a8b569cbf403c239847110b936be72f8a5108de20ea3ffc7ff1cc245dc1e483cd1b5d3a2667f84731c2936be842853b124b36bc492846f100939863ff83c9079a405271ac47308e221e23ffcdcf0c2217cc3ff8fcb21420c7c19d832d1f463b841ad8e350c66007c35a8123079a3a247668afd10e226e47308b249d9b0b1c7664e359b9e1ffc770835b14c63f2c8bb86111f36437c1e69103240638bc6dd8003046238d2770c7ff21420cec196829d0362468a766c2c510653a9616691ff08462b5a751c5ff2266440c79c878d1caa02c42b88a149d3f47fc2118a769d37373c904853b1c1a23b416688f88fff33fc3ff8ce984a633a23ffc3cd0ffe007c53d8dcf0be63834057824f11da3a6c0c4830f1dca0b3411888f89d3715fc74cc575187d396e47d853b152d23b6485853b15bd200653d8dcf0c2223cc466857514fe440c29d88ec8fff0a7413983cd1d361ffc12283c91d3e406c4008e991cb60b0429d88288fff373c3ff853b10853a6e1398e9b05920b0c74e8ea1848a0a7474fc65505ae0be274ec8cf0a76266274dce9b0792406a74dc3cd1552091414e8e998a5217fc53d865505f2089c2d0852106b204c488148e59b9e239429d8a269553373c5544e8fa19222c270ec627150d37268b389d50aea2ef2506ce1d08e6283211ec60b047926be8f38dc9176126264d7853b11a123366e789890a762332743c52907b20d642df80651d0b0bbc0748b2295eb108c70a4aa991f214ec53f4a7b8c4e3f746eb48f39b9e29ec29d88f2948f062485745e581921792505c5810ae6282a4e2cb87138a291a27cc59109f127164e28af51c922aa271fc5f30c2e38fc3c64e7388d6440a59ccb390aea26c25b6c4770d3122a623f80d90f9d21f65b6887d08ce22a25b6c47508d22db2738c92b11be0ea44094a4188ea11a45204e6d914a119c43c4b69859226ba4fcc46916d1270e4e1846d13f139ae568846d154d2a7654e82bf058a267a54ec9b505822a72734c24d185a2cb453a89ff1c922b5272ec62b0c4e2b92527c47308e221f251fca4f08ce28fa1adc1b12142010c263860b06b6397416e91c10be20f8462d4e5d8c5a428402184c70c163972405c47308d6202a733d0470ef1399616482c711a1398e1af85209cc30e1c0e04e5f88e640fa72ec28d1f0d396e16182c10ff9396615f82c51331395659b8c3f14122b7c724c1df1f1527ae32a824505f10d6e29482ef06b63e8a4e8c62b0c4e2672369c6d313a211944f54937926e14d45e34d079c8614d42988e48990b32142bc8d069c9f00ec01f816e9c8f0b1415f88cf0a7a267a721ce431c8d2cee31586271535245e48b853d0a6a2cea721c56f0af6282a714c627189137be6f78bb708da2d4a6f7c46b22491b2e79986ca9b9f38a46e78e551c9d142e00e850a9b9f37bc30682510a520a4c0d881b71b9e190457091a3062a35ac1148d129b9f37bc29484c7036e06c4149860d1c8613ac2228e391c6203046e74e578596417249bc9370a6224ea4a2ce510a6224dc20f89449ca324ec20f89489c3b248423a8806941b11c4402490d923224344878e1d1221255e29a8a0c87ab3944607853107aa255a607cc0f12b5394629e8535184e108c5e34e439c8638a47288e558a7a394e29a8c4c9ca3390c7148e4e922f25e429889169c9f25e429889709c9b189c4ba4e4b9c9614f429a8bc708d6309a725ce4b0a62255c23589369c97256c235893a9c933cc446f4e47988e15d45064e4585822342709cba10a7a36ee6dd8e129c8737bc7148fcb079d390640b853511851b2e4318d6c8683005c1a085e58a520cc427585eb0bca177c3654e3f8c4e101442990ce9c7b031c7824b5b8846107c5ad4e299c5237ba71dc817058e247a71cc5291c7138a62948293036e06c47148d1f065a468a71cccf10f3a13aa71bcc2b0a6a257a265c337087e132a71ac5f30846107c44a850516b5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c1e3829d0b3e0bfc8a980e30a5608bc00285f3036a197c29a87d70a0a1e8a27cc4f9000a1b044bc44f99b9e001436784450cbe13e4065819708f622a43a78e4f0a4222767e581b500f514860028a4d126e19c43138ba9078e14d227cc0050be6197c1fb80e30a421f5c49b86710c2e11cc313909c84fb001432f81b5049a397488180051cba373c29485f30b9a17fc13e8a85131628b427c911a911b083c03d4315862a2f9a29ac92b0a6a2e223d1c95711bd19864ad8535184d0fde0028337036206dc7998ccb07ee373c2948703085609f420d865f0cc2440c313867087ef1184645858907ed1c0e19b83f50f4613244314671800a25cc29a8c468cc30cdc0db81b11e66332c32f80050a52131c7e587a31916106c53e465f800a197c0da8d068cbf3f2c157c1b5138d0806495853b170103fe4a4853b17d5038e27680051b9e17cc18e80ff036a3f2c4e381170e16038c29e8e4d141a112c32f8661121a0abc40388e91272248446a806721a231ac69a8201059629ac47e42af8be6112c33086710cbe1c0c475880911ae248c157823518d6019c47f87338596148e535820081c7373c002831d01fe1c2c08b81b51f961b3c8a980e3138e17cc22591030cc6197c33085228e1714a44604523938e3944291841f111a2f3452c8b0b16a6276c033905d046234d410082cb14d62ae2291c9c7113a29945fb8b1916c22794033905d046234d410082cb14d62b0a07fc0ff099b14f429b896880b31ccc02c40ff800a0c7408b80ff11ea11cc1d4cbbf0a7624ea08bc29d05f6087466a40ff800a0c748a9874d09da18442f985bb099a1c2c22586710cc203fc02c8c430a7633a449d82af12110166294835905de111408b826700b206bc0798e0881ff0d643058005088a454c2948733075203fc6928fff0452148a1d4c0050be614a41c083c7063e39c429d83a88e67111408b805901fe0a360d78e08822f14a46e7835905de182c1c083c7022e3a6c16e826b051a06cc1a1470b878e35c2266cdcf000a1b3c38584cd22051c2e0028c62874b276c69a8ab8863b14a445988c1116606dc48c8a810a7a3f2c0028529036a271c26388af0be61c2c14e8267016a03040d88f5719e20d5c5f3831d070639341c2842d0e6615941d291f7127d0e96404892312820e9446b49198a5202f23b2c5f3070a1e3c69791030bfe23aa385c0051166384c540853d1f9606d44e388af0be62a6438583850c4e256440889190eca237254ccdcf0f1e34bc79c88ea950322cc29488c11b9e001413e8ba111663f2c0da89c7115e29f68a99102916722bc0028dcf101e14f429b895512c6371c47784231165203e45780050e9a17fc528862714f6203c8814a7b8262303c211853b177d04c60988c2094a3001461d853b12e5203e002874d0bfe22bc294880f1b8e3084528842306b210dc5f38fd5090a3e0a528c0050e9a203c6108dc7218622bc2948ba117d63ce43c687950e6218945ce80b50c362d9c14e8267036602f605e82ee901f001429d857112e51f5e3eb85310a7a203a527ce6d13f311d44fc4a4d97e214d44a44929949a24a45284a4d88461084526494594ea108c52c48f5a36e22ea457c005202a22bc2ce8fcb0a6e26ba457c59d0a6223d42358473115d23d65d9846f111123b6476888b08e221ea476c47308ea2d42071ca4f01c5230688d8229047922ce2ff91e287532e0445d83a91409204e2b791948faf204c29a88c083a7373c0e988f48e9b373c53e853b11e91336728853b09991b0629d8c428b8b171429d895b0842252230dcc211a5a22ea2e2cc2108422faa2cec59d111a11bc5db459d88d611cc4594521928a14d43eb8bc6899b2efc20f8bea871717f42ff8a5e84fb17f42ff8a6483a714d4540419396c215cc5fb41318a76256a08bc52905de14a482391dc81c72d4c23a888c800b00141c58192815f3ccc08b4005815e064c294813108fe1b0406c8d6301c60d7c2f085e70bde0f7400285228263064c0578529026216e410d84cd1cc617848cf41318792161c71582210b4214a42e281310bbe1332098c5211e6a147c1af861a822f10fc1f9843f0b3a218a057c3c9032606d42968193036a02bc6e781170326090c0c980af079a29ec0d98529036a07bc2d0874d03a6106c098835904f9074e29485a10e9a3a6c6e782dd03a614a44768359086e09f613e8b5491db06ec6e78a630c2e1e2c3778aa91c1a45ec47641d39e6a074c76f4a7b8a5206cc12981af14f2411c35a83570266008253cd1930ef129762fd8a7893eb13145f44929883e2972191ce2f08460c8a3a6c36b000e14821c5c1b50a5902be0c981b5079a24a40988193153229ec67f8e891c2a27d470680af0a7e0e2c16381890e9a34f445f84db1819074e2d285290a423cd41af836b1e2a074c6cf4a99853a3882494c193036a064c494852c93371afc87049298a520d645f3806501d216847088ffe86b70d6c408480195320b1415f899a86b7019c49443419cb2380a198ce350661093e8118b9a83270f340c9835b06820f247cd8b4d0b061a8c899824f1b9e20046608ae30a6a238c160890a8683160c23f917f066e0d042f58e3d0f392d3e2ba8b8694ab17b412a82570e4b33c442845e587a632da0c9c3cd03250cc65a78886832729541ad819308361c92136ce1b16d2219a0c9c5290b06) (ReplayFast.packedGroup 6 0x200c48a88af11a1035e15f82c5119d031e06b80c70f3924862c3864b05ba48246a449198c4e41f455a82bf1935245e0e68ece8e3b1c742ca490d88de3e52484c01d07bd23fe2ba856f136923f6234846710fd23d62ba8573134923c6126897d140123be3138005136a39a42ba832e91d7369c8f18575136923a654781df134d0d0600283411b4d239e5be884b1701237e5a887a71755236e2b98a4891af15d42b98980916711b464d4821858e0b14410483f948220e43d3883e906b0b1c15f883490330b1c162881890c326a44308b11115f15d48f048ad93ca34d4561489d9556267244ac74d1c32007a38ec1411ab11c1e045871c8bcf179c38342558bde095204bc0d9012d22062118cc289b3120426c46c781161b1a13cc5cb04f121f62108d2290cf151c88d423d8a8e08f2047c05d011d21962f98ac48f3f0f6c3cf485f88d63fba42ec2d7235d1e6e235879a85cb18ec17241c188ea0702197c46b065d04b604e812c8acf15bc2b3471d805a1c72383c5eb0e0d09e6317827888af0f0422b4855912a108c2108880909f0b244ec4837906e0b241608856908b0b0c40c4837933a0b0c41647d79aee213c3eb48299052269c1608a8e90530b1415f8992902720dc164897e901f0e8c43247fd93520b2443047d79aee2a423e7c7a313660b0454d47a3858a0afc4ce46ed8e9a1bb487985990ecb269c164885e8ddb134c31d82c5058e208c6b486ed10411d363a6885d059226923a6c2c5058e207a39fcecd10e21c2e16489b88e071c0c4d982c910d51c0e16282c710591b0655b82bf161119f616382bf10ad19c645e82c7166d19866368cfd216e42aa32fc283199517865258475108d16762ce865f1742178232fc24d0b39185e53a846b14b11786734846b161629645e689db1c922ae22e2c8bd08d230322ddcbb508de222a29fcbc308e622f2298cbc308d6308a296d1e508c611a445b44f9910211a45cc44dd908611a453643f194a611ac538427fa0e20fc212ac25510c609fc7d144cd8da6133483881df159113361f881df1562118c55943f1a1962ed21d4c3a9114e119c43d43a988d211d45b54315a1923a3c23a8b7485070ce419586ca83a7298c6d341cf8be60e146d386950b9a17f42ff84dd14bd03fe23083f107f20f6c431400581fe06d400240e3839e3b5a002c1d301fe038c0028283062a0b2429687d6850703fc7e581d3000a080608b83ce83a703fc0da80ff01c60014100828303a6245c16283158f4614c429e88da8507038c002820107ee093429e8e471c8a23ea100c6a10a7a39943fe82c519ed059e51d82c7108903fe0b38059822e373c0b38005099a1b3c07185290c2214ac2dd82c5058e0afc47a847b019611140cb81690246016407f8ac10232001c14183a9083e14fc30b873f0f1a1cc418a84f905720374396820089f328143968b1a862b242429d8ada85073e5c8748e050bc20a0a02cc005099a038c30885bb058e23d40b3819708f614ac294835918e6016454e8e671c9e359a0b3c00502ce1d3427c8167800a184429584cd062a059a1dcc31f07710c5629d800512f10bbe46282c91421059e26680051842038c31d8dcf0a520bbc56d8253062a22ec065824d036606bc32f85c514f603fc6ec82bd0f52059c0c2867d18150c56129862d0c7614a416482c7140a2cd40d98273053a29ec1d490e113363ce405a80c1062a1e34591873123ee03fa177c2bf05862cd417788ba8cbf3ccc84745c58c5a0d6430580bf17ce474a29ac53510aa0b244cc453585820b0c4144131826221541638a9689970b8460643f7849a2a721a0c24d06810f5645682c7164d04c615f82c310cd038e6e781310a6214f407188f11b9e038c70e84cb0a5204c4298853d07aa0fdc7e588c111d2239c5d488ea8997132c1ea44f98a7a14dc6e788ee81c7038c1eac4cd0261038e098853d1c9a13e41ea91750c9247d429483371f9604c4298853d07ee038c0db90ff03623ccc381841b124a14f46e7876489f313e4098853d1c9914162388b5a89f30f547e581310a7a038c27c8dff126611b449044f987aa14a409885310a7a0fdc07185ff0be610143c68617118236ea1eac3d50997132c21f80d30c921f3a1eac1310a7a001429883f701c625ac31385ff07a90fde2b7896b1f96204a18ecbd115762c3c69a89dc81c7038c13ec33723e6332c064c0c907b63d5a071c1310a7a14c4071897103a711ec0cb80cb0e9e393c44e40e3826214f429880e312e104c600281310e9a373c00284f90262074c18e9105128a29d47e58a4908da09f218ec4f907ee0c72098c5350a0a13e40028a510c4e318c09885ff0b8a03347cc8d7901fe455c10045c5826229ec73983a885df032c294829d1fb20654177891906b200d401d916e8a6b14142ff84f9000a14a432f91050a6a3f2c6f7827d11822e8229ac4f9000a19c431383d59c960f54881452d853a3f640ca825504ae06dc71c85218c8a2b32282c5ff09f200142f985050a42203c0698d7922a621f46b884050f1a185c2e286990c863a1a290c52d0a0b13e41fb831d0be6197c3388627000a1f5c27c866108de10143c685ff07aa185a27cc4f916da13e400285290c22141429a819708f61484295860b06b2016472781b9034a2622290c00509f21c2c290453581c60014290ce5312f1141600286110cae)) (q (ReplayFast.packedGroup 6 0x15bc62141d98bfe18543c6862703b1045623c8653059e3864334920905ba24846ae811504d507f603981490bfe001430a878d0c4e0f346b881d99b4e105433840738292065c23d80cb02d22b043dd8149032e032c0ec83cb00e61cb4001800507b607f44cd8e5483fb17fc00286150f2e198c15c8d670ef20b2c0fe823708ca27b482e894e846f275482e893483fb430c3138c6f141107660a48197019611ec0b48ac10f7605240cb80cb08f605a409183db0bfe001430a878d0dea128c5c28c0d174e2f0a0a4c00307b607f40a4906b094e00140da85ff0c2a1e342f989dd112221b45dc4149800a000c1ed814903fa129c0da85ff0c4e1cfc6d391e30aea277411b81d9105e156c83442378bfe18543ca8625104634b44ef41d98bfe189c6d3857509a60e6c30a87930aba1b443c687311a2e0c7c85088330ab623644fd84c5037a3c9428081d9046e0d1c68e455b8bfe1acc30a453193ce202a24cc5ff0be61262253c5ff000a129c25189ae899b0b1c44844a78bfe00142518c230bfe18543ca86251a5a22f20fec14907b617fc00180050c2a1e3434884a7049a14c41e4859d0c6e18ec36984cd046a07f2298c00500060f6c0a484a7049a17fc30a878d0dee189c2f9870b1b4e478c2ba83c91ade267c2ad88ac894f032c2ff86150f2a18943c686f50e62128c0da85310e5a06142538bb117c2300c1e883b91a2d05261ed80030c4e17fc00281490dda40540da8919003e255c6d3491980060f6c0a486ed036a40542ff80050c2a1e3437a86271232263e7cd8da69233094c16382c5104e263c41146ed87b6000c00286270dda093448c895712fb2d3464d49578bfe001430a878d0be615d42b99119137a26442adc3d109333e2c2ad849892331bb4001870b858a0afc12689a28ddb06d40a443dd93861bb46d34341a036189c2ff8005049a266c3858340829305241ed85ff0006001430a878d0dee189c2f980cb13ca0f744be89570b2a35647c58123030a05a42308c9b123215cc2ad8be916b9255e3138e6b12ae2a9a4f2c3dd00060afc2ff897315bd135e31c82e487bb0f6c2ff80050c2a1e3437a84a304a644d41ee84cb97622dcc5d38c0287bb132c5f743db8006135c0698d79000a17fc0698477087a0fe418f8c771ada0f741ed86271eae276e069816f149e0a0c4e1c0052036386c6d3416f88ee10f4069819702de05a414189b1a38a27ca26bc0d309ae0cf44d849b5859a428a4d8c0030bfe001430a878d0dea135c88289a9036a1e5431286272106369c2ba857313574454696881e935306d416382c5003e208c4138253131f1ad409182e11049135e33084d69317395c3bc48eb8246165456f44d789ae05260018005029217fc0028627133642146d385731709052616381491179135e26b866181a635e226bc5ff0087001430a878d0eaa189c874908f063e0cac02183dd18ee198401081af09ad233e00286271cc2326a451c5ff0c2a1e3c3c686270be615cc42987a7193611b445148619b2a36742b18d8a8f73145c68b42e585ca25b23a6cb7308422d72385ce6b1c92270a26bd01b0681000e2ff84d700061ee43a6827d0c4e001430a878d036a23fc4388b0f0e162582401c80311fe189c43089610d42399427d89b090c32c2c58384fb121d1d361e68002867b0cf43cf90fd1aad052631c8cbe80071ee426b86270bfe00142f986150f1a262c001898f029206d44304149954a17fc30a87950c4a1e4c2ae878d0c4e06d44758731036a1a843b2880f173a233c27d882b1f961d3437f8f75029220724c7caa50bfe001431381b5131e269639f8da6931f0f2447a498b8f721ade069843f066e0fd435b90fc931317fc49bc0051efd22be30a878d0dea1d540698d791a4e2622436c627115d21a65ce81491ee9200e401886d09f621a2068c18d22fe0344061879c8f77032c23d819702de11143dd4283855206bc14144d789ae1ee4477c47b032e1114065816f02d22b043ddc119036a0f1c8e2468388f6033434147b98bfe001430a878d082a2cda334c5ff1efd07c631c80050c261e5431287930cda04fc313824d11de07c42d888d1221a025411987b90f7624da26bc9a5000a17fc4c580030c261e342f9866916062c441e884d715e23f2c59484c5093226a454a44d7931e189c26b49a9836a09324c7c1b5049a239647289ac8cd3269400285ff1316000c30987950c4a1e3431385f313563f2c33480cb161e0cbc4da8575167209344d489f5131d26d63968185221926ae4d280050bfe262c313866913560cbc0da88f49357189c57f915f15d919a64d2898b13b606d412689b5036a0934334848715260b044d549db836a0934414485f80ea217a4daca91058226a24d2c0051316000c59b899b8bfe128a4c5c5ff000a3eec874831f0eaa1bd467e898a9327184c3c686f5019a10fc0ea831f214e262e8a6910513132bcc5938b13199a2c7a4c0c97d166d25fe19e90fe92fb17fc4b9c005094525be6a68a7e92d717fc3138da692b7093455940c9a3960cf4064896e92af15cc64d493b927627624a4c8dd2076251682e915105cd237646e8973120e08d4580493ba0ba0b3455b47e9841a1de23d7c7e90ee21eba49bc46b221a3e0c0bb8fea91f73e0459148c18a8e2302468c915121e234447d892585820cba477cb0b07ee23ba467c6270be6) (ReplayFast.packedGroup 6 0x1ce0cb80cb23861d3a038c1b50bfe01cc00286150f1a1d5400180430c4e2db41278d7100e204c464d82c701ae19c48ef887e82632db47304071849e010c0018b6d0bfe01cc00286150f1a1bd43aa8197019637e43a7812300e203fc09885ff0c2a1e3437b81230b2a1d54556862d04a604cc0d78d27017e0f7c18e4131a3be2e9c60640ff9a4e2f0a06bc2c70cd2221a039c1b500e6001406b8271200e25aa06bc1b501fe01cc02180030bfe0014127861515fa1e343aa80d70ed21bd431d8433161e477c0988b1f04a606cc1e98387174e116466d8123090a2cc415e8359205207ac7f08410849f0f3402140ff808601cc0028fdb019637e4091878d0dea2bf48948b0e81af2c2c59a91df15f101ce0218b6d0005010e0018627000a035c021807301fe093c71690151935093e00280d30d32118464d872b203503fe2ff80ff058e0b1430a88270f1a108c3aa882101a61cac6938e1a81ff203c211876507b2034c8cf872b063e31dc13640738086035c00185ff000a09347cc817f00e618543c686f701fe0cc4127826b13810cc64e98d3512b503fe2ff86150f1a1bdc21180ff137609ae69a8aa280e7010c126800501ae000c7cc817f0bfe01ca0bfc8290846053647282bf1c1d010e06b80030c4e0014021814d02fe405464d85710ae609ac0da8b7284d7108c0da907c82ff001420d80d3036a1a643ea846111460c7c6a68b84829b010c06b80030bfe00140a682c70c2a1e343aa817f04d6221443b91df036a0f52135c2c7084619a40da888682ff001420d80d3036a1f5418f8c770ce105362ff814d0cd206d4582414d8836034c3ea831f036a31dc59b40438006035c0028f99029a06d42ff86150f1a1d540bf826b0086093c5b9426b9a4e2ec20bfc423068d05360da814d057e18e42ff80050c2a1e343b486f50eaa035c001861102fe09ac1988d2716e50cc67cc91df15a218b412981b31806132c0d78387024602fc15e801d07be07747a08bba84d73e6449b8bb082ff035c21185ff00063e6449b8bc2829b035c0018f99036a262458240ff8c4e15cc45940738c4e1854039878d0846359407f40d78006189c2ff8005029a09ac06b873f02fe40547cd878682ff3ce43ca86250c4e17fc002869908c2228c3c385751355035e135814d0006189c002824d1f320d0406b897d000a0534135824d00063e641a080d702fe3ce43c586ef07f615d488a9119138e2644469824b186a0cc4479851707dd05fe3138573049e326c23689d31c922aca06bc5ff057e0b1406b899709ae05fc54e43319e721e3437b85752232264416685951ab2126465683d31a0909ae0da826b000a0cc44cd88a317090cc6135814d000a0b1c4cd88bc84d706d400280031f3209ac19885ff12e62e121a3c62720fa25f2198c6270bfe15cc1278c9b08da128c5d8426b800605342ff897304d50c764938b810472239a135c2bf0c7609ac5c2813f1e721e3437a8731181a0ae61e98cb51a9e2e9c1c38459005e026c0be871084d73e645e1424f8c4e15cc2388c9a829b189c2ff8005029a23d4127908d0e7e1e1a127c14d11ea000c31385ff000a3e64309878d049e1e1c07f8aed08da2c0a127c0050bfe0534126862700063e6447a898111a2184c3c9855d02fe0fdc27d88c1100105fe21b88c10aa220040de8ed11d7d05360da898081ff17cc202832f08e22bc2039c62716062bb42b9846d1b4d010e313857118ee0f946d34003800601cc02183c701fd05264ee841f13d104560cb8cc881ff106c2ff80050c2a1e5c331878d0dee1a4431380ff036a03240bf82c50aea34d46dd8c9b20ba08c485782cb093e045442a884d029a148a08ac24d12b6107c55f40ff8bfe03fc7bf824e81ff106c06981be808701cc08a804301fe09f40a485750ae6446420f89bc8293000c0398115083603fc0a4804304fa233c0c6c2c7058a208420f882281ff045403985ff0006001430a878d0dee189c07f817f1c5a0b1469a8c9b0a0a40541268aae81ff010c08a8073083617fc00180050c2a1e3437a862701a622a44d481b1066e063407f89c71b4d05260cb847b01961d3c4d88168822b06d4021c0730bfe000c00286150f1a1d540a48d71008609ac15c88cf058e133420f811510e90ae6313800518f6276a135c04302de01cc2ff80050c2a1e343aa8d27046f2f0c20f8bee82930f340214115a3be225a021c0730bfe000c00286150f1a010c7bf85f30dba0b1c429874c808701cc2ff80051efe17fc021824e80e7000c0028073022a052411b826b08e617fc30a87930cda20cc79788c884d70454039823702920f6c2ff8003000a18543cb86630f1a1a440fec89113ba2f5431b863b1a7e08d40a6820483b317fc00286150f1a1bdc18e414983b20454039814907b6000c11b83c70bfe001430a878d0c4e271c0fe8da71b8a1a8422282490c063ba44258547105508de1e6814883fb001488c88211b4d07660a483c7000a000c1ed8073022a07648618e610c4e17fc6d386691c3507660a483cb00e60f6c0ec85ff000a128c19841d9822a01cc0a483db0bfe000c00286150f1a1cc437b862703b20e6c70c8895193615c42ba8dc9212627844cc871d23ed0766313800520360f7208ac1b500e60f6c2ff8005022a076423984a3117907662ff84a3178504560398149000a07f408a81d90ae2))) (q (q (ReplayFast.packedGroup 6 0x165486d8c7483fb17fc00286150f2e198c49d893883e300144fe832f13b1040e001809d008609343d185ff016618bc08140b3800a02ca086c0cb01ae120412685ff000a18543c686f70d221d543cf8255212a0b4c13c81030c6e138c18f8cf907f2018c08681230b2a07664ce8cef120d040e2ff80050c2a1e340588a1481af406c12687a318da00148998c9a816709e46d3409d836a035c1e3809c813f000c463409d81ae027c0f78003008602cc33e8661013a07642ff80050c2a1e5c331878b0dde1e3439886f702062ed4569824b059a1654795917b04ee0ba463281251b56050436c91f71a8d040e002818920761cf204ec67d0bfe001430a878b0dde1e3437b85f31172222c4588857084611ac315824b059a1654795917b06fe09dc632809d1b56427c06f40b38086000c04f80b30206231a0ecc47308de2ed2081cc2f0bfe062400286150f2a18940a68bd08167094c0d98003000a010c06b809f08fa034c3798f930f3e06bc79983f30836040c0598123217a07642ad8c2e83b322c444d8767114d03763988cae81af06d406b80031721035e1a680031722035c0028003013e17fc30a878d01ba076416388ed1936174c3aa8c3f05022f420ecc75510f622e4445817f8afa370206ec0dd038606d40bf834d172105fe16385ff000a18543c6817f16ea2dfc2378c9682ff0b1c2ff80050c2a1e343c785f308ea1e9c64b8c0881bb17fc00286150f1a1d5443d81b5117215f406e40d7836a000c57b8b330afa05fc06b8b6d16120c842ff800518f1035e0bf800315ee2ccc2ff8005162e035c0e1c0d3050505fe0018af7166615f42ff8005165619bc584817f162e10bc06987d5063e31e20bfc003000a17fc595866f161215f421086130f1a1d5406ec1b3035e138c79980cd863e467a04fc0030bfe001402186150f1a1bdc06580cd090201d4396816d030a048c3788595013e18e439e82cb15ce1cb40cb8a78813f06d4330872d032e06143ca86250f1a1d54002809f01ba05fc0a68ad282ff06d43968197030a120403a816d000a06cc0998253035e00841ef814d183e3164612414d8846443204fc72d030a1e54312817f036a01d43c686f50eaa001413f809f00e20f4c1dc814c813f301404f8bda82ff2e7c5da8bab084222fa066c00317220334001817f0af20f34629417f836a03340e18005000617fc02186150f1a1d5406586f71bf2048c2ca817f01bb3e645de80dd156d070e2ff80050c2a0334001816f17a21e343aa800502ff370461f40cd836a000c5c880cd1f32000c2ff80050c2a1e343aa817f183e2ed42be8321029905fe001817f0afa30fa0bfc46d019a3e6400185ff000a18543c6875502fe108c5de84311b4e0374360417f88da033400185ff000a05fc7cc85ff000a18543c68755177a037455b86c1239d03767cc862d04a606cc0d78c59017e24245e240cd836a000c5c885ff000a18543c68731019a000c0e18be501ba307a0e1c5ff000a05fe3378c3e819b06d400180cd176a2e7c002887d175505362718c1e819b11fc066800317220d346b1831f0bfe001430a878d0eaa138c61f40ff8af2169c7ba91830b6246a40bb8fec81af2c2420f8598813f0f443cd40439686000e2ff80050c4e000c02180d70c2a1e343c9866d04d603fc12781c3013e05340bf856f1b8a3cbc419417f8006035c13580ff049e010c0e1809f029a17fc00286150f1a189c46489c91b8905362ff80050c2a1e5c331878d0d22189c4108d6f03fa326a04fc043078e010c001824f038603fc13585ff01ae001430a878d0dee0fec313824d03b2027c2b783310ade17fc0bf82e50299076612681d8813f093409f85ff000a18543c586ef0f1a07c42ba9069133e108c04f424f849e0f1c021424f8006010c06b826b01fe0d0437990c3000a189c1278347193614c44d7434781ae03fc766834180860f1c001804301ae17fc00286150f1a09ac07f8ba31f32430c37b862703b2438c198c32f11e107c62ff80050c2a1e3437b862707ee0e941978ad51a6a27fa07fc1b501fd04c665a8d4f016a0ee207fc131008609ac06b800501fe0f1c1f185ff0c2a1e54312862703e20cc483c8da6866318dc2b8856f1ae6108c30d40ff8086000c2ff80050c2a1e343aa86f301fd04c6021826b0bfe035c00286150f1a1bdc2408f7f00ea04c42c686110c5a04546dc431d8312150204fc6f7059a16546ac81710dee17fc1258595093209dc04f83d30dbd09ae1e48042849f17fc30a878d0eaa189c4108c9b1a4e26ba0f8c6690ce104c606588eb02d9035e02180030de604c40f880d7049e23fc00f86270bfe00146d38b0f08e621c2127c0050bfe000c02186f3026207c406b83cb154a007c313824e81af07c402180d70262000c379800504d6094c31685ff0c2a1e343c9855d100609c630584c71f02445c2f8426b83e204c40018043000a17fc3798e19154a189c39f824f9b4e15d44dc41f180860f1c0988043079223fc0018ba30de6189c2ff800511a218543c68691049e07c419789ad152a135459641f18006010c379813117460f2400286270bfe23fc46886150f1a1a44127817f03e20532127c9a7161620a4474850e826306d406bc043078e00140018043166e17fc30886f3240a128a038c3d310bd010e001804300e201cc1278131138e189c2ff80051349) (ReplayFast.packedGroup 6 0x70c0814043813e01c40218003000a035c6d781b5049a0f2430b80b30dc21e3c30c80f50c2902ce059846b146e261c6558a248167260c5198cab1441027e0028003008601c404f86610ba1027e3308637197e0fc2038c0430006189c002807101ae06d4059809f1f9627142fd8da70aea02fa04fc003000a010c03881b50166189c7ca83c921d501c60b380710006189c00280fb021a15c404f40fb80e2000c31380051f2a15c453f40718086000c00280b302ce01c4086892903b2108c51b82c7057e210451280cb0e5a3dfc0d990e101f617ec0d78e091389076651982c7057e20ec51080cb0e5a3dfc0d990e101f60a3488940718c321e343aa80711a4e29c2038c6190f1a1d540ec8071147a0b1c20a884280e3217c03885cf1efe29b20eccd2714a507562fe8f7e816702cc08141678cc2010a07ac5fb1f962712021c00301ea075402180030ba1010e00280030086059c3138f95036a235a0eac1670086000c313800501a606d446b872b03a5059e021800302ce06860da810282cf000c0da80b28087000c02180f5a1de290a05fd20d130d010e3138003013a00140218f950ba2001400180430c4e02747ca841b01a6074c3ea831f12dd010e0218003000a03d405f81039032204a07ac0f5058e210441c8843110220ea07aca37146228e44408a32817f010c001809d000a034c05f842f0d320f643ea8643063e28f441a82c704a6210c0d78c770d6217e40b38c5b01d2019205fc003000a02fc163883d1082102c42140bf800a43cc45740438086001400180cb013a189c7ca85d11f2a106c7cc81d5063e073a021c003008602ce12688cc808700140018043057e027405981a10c5a06cc12981af020602fc00e83df01ea043481e89c481eb000c00286190f1a1d5439886f51a4e297407a4103800a04fc08141a1944228945138881143d04368298a5281eb04fc001800512e603d45224103925218643c687550e621bd407a8415148903d66938a53057229b2059c0cb08fe358c18f8f99000600145318c7714fd010e51880431471027e2e88f94813b15c42b98a44808728dc4408a331f3228d487984211325000e04e809f0086035c0018bac80870274021809f000617fc00285f30c2a1e3c1d486830c6e18ec2c788de813b02741e38042813b02747cd809d000602cc38185ff000a1854068c78f0be6437c1c240b3808602740394043813e000c0598043062a035c2dd846b08e622c2021c09d000602cc381809f0bfe001406880430c2a1e343cb86f70cc6035c0d080f51936040c56989fd059a043479541038bfe001430a87970cc607640818423118e06248578d59120d07664ce831d10590686617825301ae17fc00286150f2e198c3c6868f02061ad409181a103b2231c0c4876d03f20bb20ecc5ff000a18543cb8663193618a44638189215e25420d0c5ff000a18543ca8625105a062e0c4814c8207222c4ec8a471271035e069833c81a3027400180b30e0617fc00280d70c2a1e343cb86f70cc6034407a8c9b113a44541668f2b05d20b9c0c481f5105903d62ff80050c2a1e5c331862b13a2215c5698189215e241a068c5ff0006001406b86150f2e198c3ca86250f1a1a3c059809d04a6040c88a80d1223238b435a812301ea20b4096c1892219034604e89c701a2027a07ac58101ea21ea081c5ff0006001406b86150f2e198c3c68691013a02cc3818a15020622c44ac8b7520ba08c403387328207094c2ff80050c2a1e5c331878d0d1e1ad4463812301eb06243b690af06b5035e0598003013a26cc89587030bfe00145908da68167000c04f809d0bfe001412687cf0166035c30a87930f2e19b43318c6d079223744a282cd133a3cbc57240d7965611ac2368b0912fe2bda059c09d000609343e780cb0bfe001405986150f2e198c06b83c91291035e2ff80050c2a1e5c33187950c4a1e2c377878d0dee093409f80d71936227488a824b059a1654795917b05d20b9c13b8123034206140c581f503c605a436d847f025a38b425040d7849a44ca059c09d000609343e785ff000a26cc59d8da7225615ec1e48b3e813f027400185ff000a17cc02186150f1a1e5c37b866301ae040c381809f1172280c07a80b315b20b34795835d021b07d417340f588d23022059c1d9000a375c64d409f813a000c08180d70bfe010c00286150f1a1d54059810d03e2118407a81fd08e6027a0f8c003013a040c0f840b38e0617fc00286150f2e198c3c686910eaa07640598461049e03d412a905d0462448212ac81108e624e207ac0d3087a03d41fc424f905a11a44f841d9a0363864861410381ae17fc02180050c2a1e5c331878d0dee0274001819708f6032c3a78169024616540818a0315b2258c3d4898a8207010c2ff80050c2a1e3437b80cb01ae065c23d8169024616543a780630d22027400181d9174601ca06bc5ff0086001430a87970cc6027400180d7020622e45018c1f031242bc4b141f18e0602ce2ff80b282071c0c2ff80050c2a1e3408690bd020504362bf8a148207001464b40d78bfe010c00286150f2e198c3c686f7013a000c065824d0f46035c56c8dd114060b342ca8f2b18ea0b9c09181f5030a369c230816881af02740018043049a1e8c06585ff000a18543cb86630f1a1bdc06b8481021a040c31b863103e207f42358ad3059a)) (q (ReplayFast.packedGroup 6 0x1824326861f01ee145a291c4490531145e12884ee8a2b19342aa861c8a1f0c6c1ca44f399ea0fb21fbc5f508e20fda271cb9706422f5a0e3c14105c1019607580651c12071c361425f800e08ea0f5c1eb04bd0fae00180dd800a037432a805909a609fe06a82fe81bb016413f80dd04ab195c17f40dd84e609fc06e825507d5037613f86190f1a1d5469380dc89bb032c14e819505fe14543238e4e87d703748b485d084ff016426980d581960a740ca80d50e5a1452135c7950c4a1e4c336878d0d261ddc07f40dd89e62e42059c57f04d5016600184d300b2138c6e6405980b2037413f85cf0bfe441c53188470de602cc52d83c70ba218643c6873107d602d414e90e109f628bc5e086ce84ff3dfc13986150f1a1cc426e8059185e231c5e8827f0792314c6ad8ae7182e34e4280c0b506a5138e1e4805881bb13742718f7f01b9138e2e685cb0bfe263453b88470a0215fc237826a81bb09cc28784dd09a641e467486150f1a18442fa91331b4e41d44ee9203131a268c06e89f689bb0f1c02cc4d309ba148c26984dd00b218e4271405989a6016428b84d309ba15c45c845238a7624ba26ec00509ba000a28bd0830639137602c827309ba1304279450f942a0b2446344dd8afa357c4a385ff0ba1016602c84dd0a6e14ec1e6892a89bb137402c84e3949617fc7a784c1172113761e684dc80b3016400142e391220b1c587405980b20b8c2ff857d1abe1854260878d0eaa138c19083a9063a143c0d781b304ee2f42287cce9106d1416427888a85c715f481e85e1063a0b8c0d781b3150e211c54184c10586357c5178a630c5a094c14e890923450b8e67482e28a03211c164898c89f7152c70f43ed86420fb227bc475063909562be857704a90bfe81c82fe82a30b1c0a8415388d2054a1bbc3771c6113d61198dfa89e730bc4408bd089bb15f42bb8b94863b09e418e44d7846616c2254c2d7095103b607684ee8327064c20f8c8489ab189c5fd4193832615bc2bc8b5e818f17ac0638f04850b2a3480f82210509064e642841f03250a167e28284899b11b448944cb8c56242a254c85d1b6d129e1608a188817102c4c644a38dae1a92250c4a10ffe216a18ec31d1b4d128616082c31065105620a891c893f14e46934499858e334220acb0d168a2c3420a447d8182033c0104477846607fa1eec57b07b911ae06c8d6306720cac20b42ff9fb2032c0ca829d04ae0bfc6d0845980762232220c2bf1a950be617c8f948823400c5c743f387e610444b2443d870e1ba217cc2f91b4d0b8e17182c1108910be20d8c5e882b08cc4db44118af2320a05ec1b70a8e02f2205cf3709ea13ea1fcc57d16a50fde19085aa87e715f464143f183620f921f7cdbb12ba252c20e893c87cb1e7439243df916a223c20e889e87bb08cc2cd436f86de272c2bc8a1686ff0dfc43782c3153d0f6e62885711ecd0f562e48b9c8797458c1c243b9870e171a197c32f18790e965f98bc9083a30a21bfc2c7057e21621b7c5810af62e4a1aec57f103d0d6e5fd841f17a1063630882b9031a107c3fe434d963a107c587431d8b9a09aa04ec09d08e60c7217cc5fb0bfe2712146c28d05f226da1a3c5f50ad10be614682f885030c842eb8280868311c4837433d88ea019c788431d88ca22aa0f1c1e3142e15dc50342ed863a0bb2198c46508e6224a197cadd03be281a18ec2c1058a2a7a176c9a1057e26da141c28305da310218acad7165e0b3453b430997aa3ddc5e841ed83da30aa0c6c18d058a0be6163883085ef0f0c1a542ed8aee15f45c942e9993629fa172c44107e6191c30f42b990421d92146c2c9058a21ba141c5790aee2e0a13bcf330cbd09ae2fa8ff084ab2ddc2118b52849f42d460642079c2e0bda0fec2c115cd07e61aa838083eb17d42fb8bbe83e3222416489d683db30442438bf483c715ec2bf8c4083b330cc60d84871801074e8838614839f0c241b7885881eb03d467541c18c16261429341a18592019c816416f9f020f7c01040bb813202ea08dc0ef023505a6357802320263fd20b3d1a703d904ae32884a8821b043427984f71e05043675984f11d79040e10582bc81eb03d40e6886081eb3b040958edc81af431c3c340258436089c17c4001804e009400040bf9862081c60c409f96b211a443a409d912211a45d7407180e211d4233882480e3207c23489be808717f4700826e8007010c0018a868087000c04f8043021a02ca021c043078e000c06b809d021a02fc0388627000a17cc07a81031b4e1b3c8838a3d131a219c2c8877e821b010c03881b500e503ee18f81c081eb06d403840bf817e027c00180b3017e01c43138003000a06d408180d721d6074a06bc3cd008502fe03888ef0085027e03880430c4e000c00286830342035c0da8b6d11ae17840e9409d8ade236a038c003008601c404f80b3013a01ce1e38072813b045404e40b394b611cc423409f88c218dc31d80050be610f406983f9063e027c26e8cfd0d2a35e441f409f96da0f1c0b7409d8b7a28fa038c0710086000c00280b3013a027c52d409d94fe027451e82c7108d02760cb847b019602740b485cf14b6048c52591df0ea63e347a1824081670f1c021409d898202747a7409f92de29fc1908a4a80e3010c0698003000a35e421e847701a60fe418f8b6d0c4e02740e78b6d02de) (q (ReplayFast.packedGroup 6 0x3adc0198e25021604fc24d8d89096e3a2c1f486bd0cf21e12019c015009100b673a800d09361e1433d844f0d9219a200ac0151c4a04fc016839b073a0e5c75a402d805a004c33740158836005420083ff1d663ae400680db06d612cc08f4015801a00b409f80330e3e1a1c00a806b1d660e6c1ce8f7b1d6900ce09f800d09361424227866507d239d40ac8e8a802b0c0c016849b0ee60d2c75c8087078612cc75e8e8b0e6e087c75581f3044a3a9a009c78501161c62006c0cb002600341d8833e801b00546c480d3020a3a2c1b58eb302163adc0798e2508020df475d8033001a343402683cf01be0384709812517fa14e42998bed1f960e92092c5131ede18842ef91ed024a050c5f181891131050e29785330b39049658a852f1625038640483ef12823dbc0c4891081bf10d469291ed0a5636045f388fa809b004c1e48396802b376c0068eb10f0a19d47f9804d0a520de41b48eb71d661dcc1818eb9002a037c1e785b51d7a0f0c640870481bf00fc3c2867720a2022c0068eb1005a034c80e8d091a160e6c354806b1a3a07bc16484d30afe359c75381f303ae1a6c1c24015809a376c0068eb106d23acc18187850cea3fcc1bc8eb70ee6034c00a83cf0aaa16d41f78ebd07f60bda00ac03f0f0a19dc8288675011601140068eb1005a016c069901d1a12342c1cd86a900d634740f782c909a615fc16981b9026e067c0d58e75002a050c09284a5120501360608ebb1bb61e1433a8ff3011601340068eb101be2f3c01f80e102960f3c10c839b0ba23a9c3548d1d03de0c0412482a31b860014197414b802600340a58eb081c301345e78ebb0f0a19d47f98013001a3ac429d853901c2052e1e485b91d7a1ab4077cf7b1d6503861e7839b0d5207bc12482a318ad037e75d804d1bb6004c0068eb101a602d46848d0b007e037c26984db01de1aa40f780191ace3a9c0f98eab01c2001412482a312f503be1cd8321079e24cc403806711aa1afc70f8313121e10bc1c040df9d761e1433b844d01163ac4016901d1a16037c1cd83a1079e16942d58491101a255449a84230e9605340a587a081bf3474194830106063d5c759895506ce3adc20e8423128610d44b3401381be004c024c0f71d6d004e0248ddb07be034c06f80f3001a106c1c08d0d01de0f7c06f80f3001a106c1c080491bb63624758813f02c23a2c009840d1d7103be07980a100ee424435f8263179e0d541db83ef0c1203ba024c0df01e600346c48eb11d6a0c143c2808b073a19d43548d1d0d0207bc269803f1ace3a9c0f980491d56087c75e43df9d6a0da475983bb001a3ac406f80f31b1200a40788e8b0b8219d47f987730e0a320475c40df9d6a389406f837906d20df475b8eb31b1210040d1918b1bb61c7c2848665011239d206fce251d6a037c1ef8eb681bf0034758810b06ce362475983bb0d06068c8c587a51bb61c7c5e7850901be4242341c3671d660fec20184ad1d71197e10f8eaa87bf389432f83fb07fe0f7a32fce251d6a0034758865f06d63acc8c5871b0e3e414428486651cea1a0c09f815902ba3a2c6ed802d011a34ea341c36b1d66462c38f85090cca19f68ea8e748cbf106c7128eb5001a3ac46c480290cbe19c433a900b0cca39d4390811e8ce3362402a8785179e42446ed465f801a3ac4014813f0e0e376c0b0815d1d1639d436685c0801b0dc41ba835f1d6e3624759800d1c4a10047ad8eb50346462c6ed871f0eb2142406fc15d0cbd00367ad80f11d160d7c75983751b120dc475b8eb5001a19c409f815d01be376c75c8c81034519c63ac8ddb03460fec1fe83df892e3ae2006ceb501a60dcc0788e8b06be3acc1ba8d8906e23adc73a800d0eb2376c0d1814307f60f7c14d8666801b03c47458e7502e20d7c7598eb507760dd46c4809106e23adc09f80df1d72320400640df87fa19c468c40119fe6402c1a5801101bd103620684968ce340148c5466f81e63622334c0f11d15197e3328e748cbb10040d1c1a30f09194e0828e8a8c7303c4712417382ee05cc75c8e25080e12b2318c5f50aee0e4a317c64d19b9187682f87468c3709947674617836a0352307c29f0cb9180e2248fae82f705d40bd8e6e806f00dc01145f98af631ac85f8f4a820711fc06c8d62818b094c0998103018917ae69b91d08bc307a410b40c78aa2031a2ebc3c704a9055e0338581089637ec31e822f1f62055a103c22123320a4410c8223040d0b5616a8a8d23320a441108219040d0aae12982aa8ba70ff43b9871f08a2109a2e8c79d23d902fe63e80be850b0b5414882848b973a6450442e581a616ec17245c98c9e3cf22e3c0f71b2d16f61508db08a2f181428b43dd8a7a0f722ddc5ef1f3d12c623384b08003000402843df90aa0f7a2d5d10f10a1169e1bb8ce08b3b2cd445d81891841166e16290808b333d4c1f545919b2a366422a8d848b1f373c18e424f849e2fba1e5c577079512c62b78f430e8215643b1439f8bee4102102c5f50b021d5434884051a360e7c10241bf887606fa10ad1c3042a12c22b4c3fd1d2d0846108824885570874155455b8bea17dc49a4545808a012c6c9448d9d660f0475c40ed9f3a00fc0d880ed0919145e2a2861c8993145c7ce40c7866e031c27540ed8992183c12d80ed004115062a9829a8a6315ec64e913e8a4f168c2868eea8a2f) (ReplayFast.packedGroup 6 0x3c025c04b008d003e0008eb500c200ac75b802d1d5e05d40278d89001e023404a8ddb1d560df475d806f0e263fcc356804680df000475a8305001a381c1f3802f064a0e6c22c400f80023ad40308175009e3624182800d1c0e0f9c0179037218a1aec3468717209a1ae4192839b073a376c0188743238a04fc0f780410dc63aac007820920fe3a9a027c04501223ef4050402d805606140068121005a08ac75e4039813639d2016c02d044608741be8eab1d4e000475a85631d623aec2d480470d5a13c43c1402d809a0034703802704463a9c2e0867720a200b46ed81470d8e0874755402d8cee3f5c33a9065001a381c01382231d4e000475a86c50eb208ac0f7813f1d7a41fc00780b680570dc40008eb506ce3acc1dd804b00c23ac41bd8d890122435c33a81730d15004e2a4862e800300041b380391bb600b4745800d1c0e051c0158eb1005e000406d839b00ee004c6c44039876200b4745800106ce036a016c02b1d620004686802d1bb60ec425b8367079e3acc1bd83790096362475d804f1d7a3cd408686ad07861fc43a4807f0071013e1d885b70b66304c08540399b1240c401c9036805b00b421b8000805b016c000800d1c0e03f47128099095e3ae40c0804f1d661234201802d18b9013e1b380008093350420186a70e461c12015c371000300047e88dda80033adc0068e0700c600ac0008e8b011a051c0278eb9009239d47ad8eb107ce01bc71280b909361252037cfc50e9e1252024c0011d160034703814700de1a34024406f8d7a01ba000c383011600047ae8eb881170dac0198eb701f238947598303001a381c1f381850056342468580990802022c0778705010e02ea077c3e700561c6c38f844d1fae114419286e3084a11b41d0814f0949022e8c78f730ee5013e1c18001001a381c75b808d02ee051c24e818f06ea1af475890310ee6011a000cd890116000201cc09308b23aaa016c08b0059000675a8eb7001a381c6c480270002013c02886751fe63d6c01c8eb6809f003470380271a1a0e6c1d883ad075e376c02880130cea04fc0a381450dfa402c7458e75231e067471282df05e21ce475782a503060b42000c3c71d6e00347038d89004e000402786751fe63d6c01cc0ef1d6100066c4812506e62f3c1af84591d66376c00080391ce9049675b800d1c0e009c75880510cea3fcc077c77301dd038637d8e7480ef0ec403b8ddb0d0a414402d808d202e0dac0068e0701c212b41fd840722e63892070ceb300963ae424681772189036e06d837b1b11036e759800d1c0e036c33a867b1fe6113c070813f028e376c085cf5100f103861b88eb106f23aec3568ebd02e601a206dc091001a381c013805080930034703814101363adc02486e30066362203bc00d1c0e0e6c1d88ce71bb501be0068e070d5607940378eab04320874156406f82e201a475e806f1ef23aca037c17100ba012c1e1806e80d3087c1158eab00823aba024c00d1c0e02441a880488083025420940018782126c0068e0700c600ac0208e8b096e3adc1fe807700fe060c0c08eaf1c4a088c10e80a91d4e3aac0f980db00d204fc09a82a501f23624000867520ca3fcc38090b281b73adc34290310ee6012203bceb708ae01267ad8eb08083016c1e0804b001a381c0bb808d028e1b9a01cc00d1c0e016c1e0804b093605f40a280391d6e12dc745808d0dcd00e60068e0701363d6c7588773226e1b8a016c1111b110036006802d1c4a010475880f31b12028401c8e8a802b178c2e4400d802a00341e3833f1bb619ec227802d1c4a126c024404786d63aca01cc015001a34343c28ddb097201dc7a3833e805b011c0708eb9030200e400a81051b1200340cd802d1d66343425c803f030e376c3c2808b0cea31fc75a831316820e5201cc03901b600b40858eb281c3036c0168eb300720384085c36b023d0386259800c814300a42e0402d805a0f1c006402d802a0cfc6ed834500723adc006849b005a389420080a1091a12cc745867d19da1b22016c01501e636247e2802c8143005419f8ddb00723adc0208eb1001a126c20087050e3e1c8c228867f084e1e146c4837d000a3aea020c0391d6e0054006849b06be3acc02587591bb6016c0208eb507760dd46c487850116068c33a867b07f60ff42278eb909663a2c33386c91cea28a416d92291d5d010601c83751b120c341d580150eb2376c1af8eb300823adc3c286750cf6402c227845101c20f8c1a18f570142028c7128e7508021992070c0391d6e0054006849b23663894024c0a101e204dc73a86c91d1500e6222800c802b012475880151bb60584745815d1cea05c4006813f093600e46c48029012232f40c7403986d6003475983c700923ac40858eb7002a376c0b08e8b02ba39d40b88039027e003403d820f093634347558095031e1af48188773042a3ae2024c0151bb60584745815d1cea05c409f800d06be0124026c3751b11012624d8091031e113c36283b31a1a484c10582151d563a9c24687e0802b005474580491b12013400640df86e23ada026c08b027e126c3c286770cf64144227818f02ea3abc111821d1d4e1b1c7554015802a3ac409f800d02b239d431c8179096612dc75c8eb70dd61a7c7fb91b508aa3d6c75a4049802a00ce1ba8eb0802b0054045808d0ca6362200ac00d002a))))) (q (q (q (ReplayFast.packedGroup 6 0x12546308fc504e6368a04fc365065606bc1ec85bf1f3210ac37986cb015e218c01080e923d6046480982f30446331a011c6f30c8639e47cc86af004608740b4408d83d60932021c4bf0a5e02ca01cc29f0ca2188c2aa808d0ca2188c2a980e1013e010c653803912d231f43ad859704e6050201cc12b05323b4404f8125007229da092c6510c46154c09582991da2027c092865102560a64070809f0086329c63e875b00d2165c5348b9d04e6296a0a0c94d12be2e7449f412594fe00e44b440e181c2027c02186510c4614a413981410aa612fc0928c6317aa0f5426f41418ca2188c2a98c42824b023461840e1813e19440958ca705322994768803912f1027e328861f0bc6099c04f812b01a62f2a04fc6510256329c5fa86510256188c29480430aa604941e88c391856027c3ad859701c20f1c5c54125973a1cd42838c39013f349c624408d833619443118ca705320232021c6510c3e178c84b402782620d6c013812517f6009c04f80031ea6010c002834d11420b1c7fe4027804e08da04fc027046e05041e3804307d6466405a8bfb174a2d9427983d317bd009e0138143028a05041e68193008600142f981b509aa045c0c6809f11422d941da8dfa804f05041e681450326050c021841f0862009c20f8891059206d40a44145878e05020a1c0f902830c8c098c0d304e633ec001409f9b4e17f44f4404380860f1c04f40c99ea6000a04fc043013e3d4c12a8002813f027404f8043083603242fe813100760c7c06981e082630ea406981be824b00140ea40c9813e010c31b8005024a1304450846904823d3a04fc41b026205040a18893112e119c064809e8287050423a846916b203245ec4141866213e2098c0430836107c0a0847508d204c41e38b4a826304c413e89f882830504452827d110505062338141078e21ca0a0c13104fa293a098c0c90b89049644d846917b5010e296901d024a40748a6910521d231b4021831f007642aa092c46d08c610848a68b588243448c6124111858a15fc34891fb192d04360e388be8217373c30a40b9847202e207ec61d20b903e67a988ee81df119c2f2404182ea0102070c47107d9037e23f846a816f119c05b40a1858a028206dc4cf1bd1035e14b8258818f001406b40bb883e102205cc5790b6102de2b98762814315ec3c8409b836e0fc204cc4710501024e31a84471e7e02361be8666811715e42664087852a1322040c12715ad00d639886f5006901fe8fb8bb880f315cc659407784861782037c29d000101a6768803880ab0a8417240518b06031a026c46d04d5012e02583bd078a3c82025cf1f077e3c8a024c9171b1d011e10c8f60808b2d246198189119500f60d8800d19e207e47ab403b800a31da01cc1bd000100d61e9813080672a245418593150d00c623c8900805f36740e68edc805b45f46ce402b9da20002013c00519a5006e83489fd0af630b2008c00d047e03b2006c011065a00347ab4011801a00d43ce85d106d63d5c1cb9144801f0a74007400d86ea003401a800f803a006c8d1400d886e0dac1f08007047a47c40748fad1a4a347c0da85a3053a09240018c4f082a1434756852680030044016800d1c0e00bc6c480270022003c7458d0d06d2000433b878500aa19c46ed8bcf007600aa000c00d1c0e00c475b83e7005e36240008eb5060a009c0078e8b089a3f5c192839b073a376c809813f02b600e4371403186ce0042017c36b0023003c745801101f236240068e07004e00c409f802f00023ad47598307001e3a2c0d180811bb63f5c0ad80e0806300bc0078e8b0022000475a8eb3060e003470380f91b1203f40138eb70346376c0408759089a3ac48c4839b202500be75983fb005e3adc1fe8eb9092e3acc0178eb707fa3ae400784b31d1500be0078e8b01fa0046759800f1d16389401780110802044475b401180023ad47598e250022462c0068e0700023ad418383bb0e361c7c8138509071e4764757822b044633aa017ce251d66000475a800d1c0e3624013802f0062462a017ce251d660fec20184011d723adc00784af1d1500460068e071c4a02640008eb51d660eec0078e8b073600cc758839d1bb600446c480491d7212cc640802f0e0a00c638f87230a1219fc3ab90ba80230034703809900023ad41dd800f1d1600c43a18d55022204fc73a8eb702f2100437180110d2d00ce7128eb30066376c02680011d6a0dc432e8eb6806738940008eb51d660eec0078e8b001a381c686875902b639d40bc80331d560dd46c480270126037c2008051002219d2019c759007a00ae10982f4801f000475a800f07763acc015802d86be3ac2015c02b00023ad400783bf1d7a3adc0068e07005a362401385c10cf6113c33b844d010e0f9c182832507360e746ed8069027e404a016c0011d6a003c1dd8046801f00b4757817500023ad4030800d1c0e00cc0078ebd00de012c022406f812a197a022c00f1d7a00b4757817500563adc0008eb500c2003470390370d161c5c35c80451bb600c4037813f00f20e6c1b583751d664624758406f82ea000475a80610d161ae40228ddb206e1c5c0208eab06ea01bc758404582ea003470381470082197a007c02d1d5e05d40008eb500c20034703800f00673624022802701223ef42e0400f806600b4757817500023ad4030804f1b12) (ReplayFast.packedGroup 6 0x1ba023c26901ba30340da89f7036e17fc4a981bb037a30442a38fcb047a2dc45ef805f159e018460384210dfe306404d86550b0600740238dc280c317fc13480dd181a254c0de8c111f9606ec11e8bdf00be2b3c0d881b704ee0f345d78b8d18320f4420f853d0a0232a202fc1b513ee2dc42c081b1036e254c31582c122ae301c13b83cd171a32ec60c405d853e183c015405b841a359a021c7091a7d004e160853080170b2402140098fea004c00480050015004e3fa800900260b7c001805d00b61dac3b7878f0bb6042c3f785cf0bf61fc47e587db1e861f9a02dc00900260b7c001806100b6017c039856f0fde15ac2e6810b0f1a1a44050806480e701cc3f887f70fde002400982df1c46000a039c06100be13142b587ef0aea01960da87c2802b15bc88e40138fb20054004801301ba0f348d0807280271fbc0098015802a1fda009c7b7079a004c0328073801201743f387eb0ece1f8a032c0091a1e1fc426385430b423f0200ac0090026005430a80050011005600485a5002617f42fd87f1002a1f648d5829100ca1f8a00ac0090f9a1edc79b87f680271f6400980730fee1e3437a865501060054546901f235646646b382190f5208343908f26802b002402e806101ba1f943af801481070024041805d00b6017c1489199040e377c83d8e76810703743f7407380e61fdc00481b7036a016c02f86550b0615446888005008e3792039c78d00e602143e880091b9e46ac0da91990362020a042c0090f1a01cc6e7869100b6017c8d581b5233206c404187bf0582080c2ba87f281070f942a880a3045a319a039c1b50dee1a443e987c300ba016c02f82c10566080c12585810f960f243e340138fb201cc00480dd0fde06d43e1878d0d2215ec00987b680e71e3434887d9010607bc148807281071f643c68755010615dc3b487750f7a023c0048dcf00ba018402d91ab052246640d78c5909be1fc425e80851d0202246f5408f82860502042c60d014a0c6401040838f1a1a443f78291036a1f0c039c05b00be15ec00981ff040608bc16482c10f5a1ecc634824c802b09cc3ee401380b6017c23b400b9a4e27bc3ba400982561f6400a87c30f6e01cc11882c700b6017c0fd86e50ac21dc404187fb00120a8400587f7002601a43f8400b8f920f343e5400984621fec150801502561694124800900c2016c6f3800b1da9020e03982c7002a1fec004812b00ba016c02f86090106169411a80a10492064438682e705960a541288fc71cf5020e03982c70ff6002402d805f010625e411881fb0dca158479f87ae81071fec3048073058e016c02f829504a2153c8158a2b0fe214a4041857f097e456426f408380b6017c3da823103f61b840c8869b0e1a075c8cd82e680e700243d840158ff60024095805d00c2016c04187e70f621f643f58469058e01cc3ef875f0e8a18f40aa80b5054200547cf407381061fac00487b102561f6416387e708d20174030805b00461f8c1eb845f0e8a18f40aa80b500e5020e00487b10256020c16387d881071fec095805d00c2016c3f387d90312054c1e983d70fbe1f8c303805480e70aa46b687591eb63cec04740098ff604ac0398fa700123d4c3e987c30fb22af402e87cd059a0ac437b870920ba1eda004c0a7028a016c030805f1bc200241118df0801301840a2805b014e05346fb81491f4e023c7e18dcb092a37d464f8ca100120214041805d028e0fec15d87d90fa61f9c3ed90ad0fbe052c16682bf07a603946be8bf909450536053814500c2016c02f82251bc10526053806100b6051465189951f4e1fdc0da84951bea32840a382bb0fb21f4c3f387ef203a0afc0a48630828b053402d80a700be12546f18715192632547d381470fd61f643e987e7028a0afc2318149036a26543f786310fed05367d3822307223e9c053805d00b637543ec87d3059a1f3414a8dd2828f1f8c3f584870fcd029e0538cd900ea051c32685c3203a0174030805b0fce1f6c3ef875f0e8215640a783a7064205320a7c57d029b06d43f7414b8fce05268308f8d00ba018402f845f0fa61f642ec8bdc814f029c32681478fd601d402e806100b61f6c0a382bb0fee1f9c3ef86d50f021d7a0a3c05d00c2016c3fb87e70fc61b543c082e0828b3f0c7bd86070832143a053c15f02861be2039c64f08f601cc0a186f90c9e050c61b80a7072e246a053c143041a029a0a1c06100b633640a281431945051603a90dd0446451a0a1c30b1f7105067f48cd882571fec01cc4490071049624981ed1e1d046607b8f9c8223126c02c8dcf02222f2c59e8a730c321e348cc8731016a34e460840e181c21664088cdb300b1038608880dd03de134c8d58d67151a07bc0708f53094104461f580e103de03a655e824d0e7d03866e7901d0afe0c72061c111215d02ce05980590afa373c06180e1059213da070c0b3116e15f402c846d0e7e163a061c0b3106601646e7857d08ea163c1d188811b660ae2059ca0912d2308c59b88bd031208c48579025034102be2c382471c55027e295834680470f648cf809f06560f642df8f990856008c87d91091f8a06a436584951ebd008e011809f06560cdc1ec85bf085602bc0d6802101d233142688332815f3e6405780e9018604e457740af86560f642df8416813f027c069832b07b216fc7cc8db30852)) (q (ReplayFast.packedGroup 6 0x349c67d80b50cc24684013878d0e62019401d406b956e222c6ad8bcc80cb32d45e8403588c6108c01a40298052019450a402980520374039878d0eaa373c693406581c200a406e82d905f501662ff898c80531664014849b01c220cc2cc80290936134c059805900e61e5c33187950c4a03844dc849b0c2203b433089dd240604b2014c06500b2050c014866100d6483c039878d0be6023c01d406b80521984269806b0afa0342035c5f302860164039878f005219840a3887e805301640588029103a05241e38e5e805302c405681431066016403987970cc61e4c368878d0d221d546e7857f102e346c3a390af046243b4677827909be08140eb8029012201ac2618689038902c602c80730f2e198c3c68dcf028a052c0a680c3029e132c058414f88e624fa0a6c059029a11cc4ee414d828a2744039878d0286134c2f98405078e406a0a5cb0f08e626e40a4c0730f1a05146df8aa0828f1e9c01d41458b32016403987970cc61e343aa8dcf028a36cc5878d27111627640618938828b1664269805905263e7400c80cf1ace4424165814502860f8c02c8dcf00e61e343aa8d2709a6406c4768c96828b01646e780730f1a1d5469384d304f2050c1e490c309be25842e6882d118a19ac435414387d6373c039878d0eaa3d4c693870282830f3462140dba34205040a1819b00b2036a0a1c141028601643308023028a291413980b2828b09cc05641438282016461181850282050c02c8bc30bfe14720a1c05914fd05060ca80c880d309a40348c4e825f0b148a081e31c32360a044c089194904ae1ed83c90821036606c82611ac21e62094c5871ec5049601d824f103501d612982d723b9011e023811500ea12045a4858d01963d4c0b68a8b024611045758f6900ee36e208ecefd1df6115473f411397ea250c49183f71261042e62b849f18a903fe3c7807281ef295c41d886d130503b65bd892f148e2732072c57707f1036e0568a7e817f3e8c2f840af8caa09fa023c185199100860da8523035e0a448cc91ab04a2003c01080470bbe2614188831709de03cc07880f719ca2412023c1b5008e013c6258c62808f06bc0da80af040e02fc1238046817f148c14891ab0ada09441ed85a30a56155c0398f131aa61e34094836d0eaa124c0928f0f017e029a057c207015e35c2068c35d10f102b6134800280c313b453f8969037a0182053cc3f0b26310a052c5f50afe166a050c62908b5027627e80008037006c2118d6e811f18a42348404811332340898c9880bb01cc0e9404182ea0104227805c810b0a4c008408381a201ce6e786192342009a032c0e11401013e14884fa80130024027405f801203fa02bc00900ad0176004812e802307242a384c7002213ac320860d04ba344c1ab8f568023151c02f832d00220cec12d860d098e036c1bb823f09d2017471c405f8c1a0ddc11f832d0676096c57084c706c2017c7ab40118a8e00442638dfc8023151c0088fcb1ef63c1c28c85471f96131c269836b06be366c2c58eff238637b4193821f179d004600885471f96131c306851f1ad63dec1b3835f1eda162c10d91c30442338c6ba8a1280bf02b408e40118022131c2a38dfc80bb029413340118a8e00441b380271e1501563a8910b091e26e2029c1b3035e468a028c2470446011e2c383c91c55005e02a80d31445003e00b800e80871934822403b8076306c0238523164a00ec60d80470c120a5428a82df008627dc0da805f1819011e4a98a6f0076306c150851300b900ee02380510bfe17ec4e78a6f1822373c128803b13ee03846068867047a179c2a3825f0a2100ee02885ff14de373c4e785cf008e301c0da8023181a2ebc80e803b08462c9430c91990e1e1e32028c95300a2303429d86150f1a1d546938c1680a3011c60385f3036a06dc0d889f700a6306452a809b003a437c60b80050aea18543c691e11156014487b8baf124a2b3a029c1b513ee254c29e857b1595011e4a98241079a30640238b25047232e43c687970d22198c02981b513ee305c8e6869d04f60b2c0ee8779159d014e0238953079a306429e8b2504720904606857712d9011e029804714dd014e0328c0d036e06c413b8baf12a60f3460c81b513ee08cc29e82412332042c14880b50f261b440ed8053190e03b45c680bb17bd01964a983cd183214f412085771e9e130460b405f807616f45d7403b80be306c0328b710642305c002803b110209ba02fc05f00df1554821406580be0fac6e7859911560b1c0328c0704de386430a91330f1a25842b88c1680cb108c30c87950c4a04b202fc3e300be306c03285990139019660c805f183614dc2bb806511560b1c18e406580be166460d405fa1be30644a98577182e017c45582c712c21dec2d685930542144c608405f9832254c29c8c17098208e402f857707c6019480e864f09b22b3c05589f71e8e137c029875d0cb6076a032cc1912a614e460b8ffd057e3e9c567405f9832254c29c823916e20c842bb877c80872c944a9823103de092460c805f180e0a846998d31008622ac06590f91ea623dc5678a6f059a3b3a021c57b03124784021405f92a60a8479f85c914de181402ec0691821011e4a98269008e306c307805d037a3042023c269008e017c030c29d0055017e023826901ba30342ff8fcb11822f7c02f8acf1b7a) (q (ReplayFast.packedGroup 6 0x1ee44f4404d95d22aec3dc8ac6803f006c01a901d000a007c8998055009e01341e48e4300c1013e02a801f003600d40108029036a441c1e48059142a013c50c4059a266441c80e800500b22b9c160805d9392369a02cd107203a15d402782f905822ba202ac01f2266006c01a901d004200140148ed100aa06d42a8822d00b20174035857505f20b0451781b7037a01ec75481f71bb901ae80e9133220e2b9c00282c1131d01768998005142a40744d189cd0ae60be4262805d0f161bbc3c68769007601e41538275131901665079133203a001402c806195c60be202cca0b169d0156899901d000a17cc02e878d055e10140da800500ba1e4c336910715c6015402781fd142901560028c53094e072c574401f804206d400f8003003600d480e80050052093401b805d0f1a1e3c02c863300aa01841774055849a18cc002805d0f1a17cc035800500ba1e3c126805480b340742f9805900e31cc480e83530baa2bd466f406b919230c44368a1880c328542f9851b118d015688385f3009e283c28d88c2809f013c2054037806a093400180370041007e001801b006a40740108005005217cc5dc805d0f1a1e4c2ae804d049a03dc00f80378b060f242418524803f10c41848d6f080a07c427f850480373d4c001802105aa44cc8cc80b5036a00d400f80730f1a1cc480e85f30942101400d8d6f196a00ea00fc003006a008400285830caa094414885511aa6192c7ec83c90905000e00180730f1a00d401080050be606d40db81b1003e15b4324858309d2139c108806100aa3b6c6a18265080a043c80e401f800600840da8035003e118401b8f9b01d2020a030c021036a00d4074403788c206d400180730f1a17cc24083c921be272439f8404803f00840da800300e61e3430880350be6032401b86610792407432c8d012266007c02cc9c9080900de0648021036a00d401b81b10006142c04d40378c22000c32c89c71a02007c8418082806b0f1c01081b5007600841e6803500e601843c68a15139a28643b4838719b60214507403580b211ec01080030cae0664727839700d600d4273864b00f600da035d1c522d604242cf403580b2000c23d81991c9e001411d80350ec1018602c83cd00c20b04162806b168e40e4574406b805201cc3c9866d1f36001426b4061804201647cd8083220a2e3202ccf9b0076018447e8083007623f40308f9b21be0f34002802900b217cc6d385ff0d9e211c27a8a4a80b301640388da680c3045c39f404f8b260f72026c1b5004100d60cc807b22d609942904021804200d445e804d0042282461f804f00c20f6401a8dd70be600ec035807d170a00640338387072a37ac215826501f60fd2035c661009d01860138061009e013401a80190042375c00286612036243403e803b072a30fc5048c23170a10ec6f94061809e013401a802104e609b2027c04d006a0084027806b1179013e030804d006a00846eb80050be6023c45e8a09009e146c07f82e8809f00d4030804d009e01fc0108140811f00d4010853e80ff008445e901d0042375c2f9807f00e61e34202853501ae09b203fd01d0042375c00282e900d70b245044061809a0182027c04d006a0084027807f0b9601aa03fc535050a09b2035c0270042375c002853f1f29018601085ca809f013401a8005004e00841c586130f1e375c2f988bd187e28245e182c90aea11cc1c2404d806a001401088bd009a013c5e1847300c2009c5f785fd0c261e3439891f7016a111467d8003053a003c0cd811a80c3468401a804d0006195c010829d001e0bec0d98053004a08ac0308355038230e2027c0350386013609880050042308c5e184230c321e54312878d0dea1cc445e803b1a7202d40868cfb17de000c06d8437053a003c1a98e950276484201ac0c90042013c002802900ca30fc6218f53004229fc79b878d0dea175c61182df007600d45e186611f322e140928bee806b008453f8f370f1a1fb409f8423006a01345c2406581aa1372027cf53015e000a014c04f0052126c032824d000a17cc726897511c6205c2ba886d059236d43c685ff00e623e2027c1b5009d019602786b7004225a448581b500ca0b044714065836a132c014849b203a24fc471842300ca15d44ba4065800a3e52014c0290006045c4af404f804225a2014c029233202d413980730f1a1cc48d081171282407403f4029923e00844b4895f079a25e40da8029010a25c2014c0730f2619b46e788e3109225d2010c02904e60082014c0031b6600861f58065004201cc3c687551b9e349c039878d0eaa373c0bf8b90804301945ab8f530042019407280730f1a1d546e785f304f2349c01488ed080900a601480211b9e01cc3c687551a4e18ec03540299b9e008403280e500e61e343aa8d270f1e17cc01d82850f4e222c1638b08804301cc3c78dcf0be6008413c8f530052013c2be83cd203a0b8c1c2404f805201945ab40299ea6373c039878d0eaa0084032817f00e62bf443f8029079a2dea014c7950c4a062a010c065011e1954014824705be161c039878d0eaa373c8cc8291009e46f439381e71fea0bc40b1812900422ee462c8110811f195401482470b0e01cc3c687310eaa373c03291990522013c8de80b50e4e079c7fa82f108c2058c8fb8021234231645fa406587d6373c039878d0eaa) (ReplayFast.packedGroup 6 0x36c01080af015203a41c680710a0e127c03940a98c5a094c796860b013617c4267847d06a5026e1f0809a8123094c827407192f201c48a08090801b0f343168253001a09c4674409b84a604dc35a400d9d42094c08480c3001a1ad404d80a90146067469540c3815e0394087409f8caa2b32011c6b701a6008c04f854b0261008e04f83cd08563e9400b810f021212fc330802301860f6413980cd09c21d743318073003e01ac02290ae813f034c04f412f9ffa0082072c07700e6007c0058040813f04bc215803b0c52005c1ec826100ee1f5418f872b00461984072827301d204c4087809f021104c621587ab0c861f5419c83d906b23a14662412f8856005c1ec87d50e5610a41b18557092a3f52095c0f9025615f4097810e8257120402f40f988c200ec23f806b01f218a43248111009a01cc00f85f70b36046e7a980b281f3120402f846101f200ec314847f036a21941c98f8d023601340778020823700ec23f804d07a617dc23d848100be046c07c86290c920444230812b021e04bc09891a1016504c6039806b0b3604b2097c581025b06d400f412b809a17dc03580550afa0d0424e8f5301660c3a07cc6490222017415f806a8173094c04281b700f2044405c824d09d213940d890f7072e44bc07c4069802201a2088d039011a037c035808d0252018411a803b0222013423285f70c5217e2094c0790d45044635b80848207450403940df858a01aa042c085207202e402f803b08ce18a4039808d021e17d403c811100d502e603c8ba2811b01e400f4085849a01e601081b5021e25dc099803b024618b403c828f022a037c081806080f306d4087862d010a04a402f80b900c6023401084c1007635ec099825303661de44c281dd02de01e408d8d0300b102e601d812b0252018401080b9207201aa05cc05f036a043c260825300e60af429c80b903ba1dec3b48078825700ec091812900be01840da810f0042040c7cc811b00b216bc0e8410380be013407d8102810b021401d40c580c635ea042c021010a04a402f4085836a043c1c3808500c604ac23f80c501bd04ae084804d07a60e6c07d85711af601cc0918d8714cd02160878109097e018405d852b0acd020e0418085047200da094ca79044608746794125803e15ec030411b80aa121c02c410387a612c207bc2bf136900362a8800c81c311d40ab40978bea0f2a047c62b0c0101fe23383b880ef0104234803a80c7008403181b5021e15c42fa8627079a0b2c0288077012e049203bc07700c606d4087802101ee0f342c382530236040c15e831f007603840918c7108ba1d4c03f872f011d01de03180f70b0e3e6408d406387920f3480e8587036a043c01d80770042018c260805f01f610f208dc2ab1c5503de01082b703ba0f3408d80f7036a05ac087803b0982015402f838700f21dbc2b285db1e52016401180fb016d03de1e680510042189c1658129036a043c07b85f5024904a60da866100a20084313810f10ca15c4092c05500d61264020411b824a046c2c382530d6a056c03b411b823601440ce412580a20f34773819c823718b409440518792046c14e917906fa091c32a858703ce3394028823f0446304c10b411b848e19542c3822b05fa046c1128e2a8237422c3258165044a331a034c0bb223d000e00180688223000c097410f80063112086c0030255011e00180468217000c085404580060112084c003189d03fe00185d281f7000c27140f780061042076c00306fd03a6001828c81cb000c1b740e18006076206ec0030505036e00181e281af000c17640d58006073a068c0031b5903260018414818f000c64440c38006360a05dc0030a1902ce00190588163000c7db40af800643c2056c00307b5025600187f88123000c5a2408f80062d8a042c00315f5020e0018b9280ff000c5bc407b80062052039c00312f501c60018a1680d7000c5a440618006315a02fc003172d01760018aea80b3000c6004055800630ca027c003151501360018bd68083000c4654037800624b201ac00311c100a6001893c804f000c5e940218006315200fc0031435007604a8040803703cc2e34005803a026c00c4003800609cc01081b50042007c00d8003006a001401490c70c2a1e3439888c1004e00dc026824d0a0a013c18f8d4f0075013e12685051f9601f40d88547203a00146708645053a0d4c6f68167016a3b2405d81f713c5013601b80210006007c01481b11f9620dc0268ce10c8a0bfa026c00f19e100de010801b003e00d401488c1004e3f2c80e803722663e6c06340378042006c00f80350052431c46080271f96001430a878d203a000c01b89c7018e01c45e84029809a00dc01a824d0c4e00a40278a1905922322014c04d006e272401a824d0c4e008400f901d000a00a47e588c1004e18647ca878d0f2a1cc43128055139a28044ee883310d227a202ac2c90dfe21fa026c6270042007c026856f00aa230401340558042007c00280351f9600a402a901d00060b7c30c8f950f261e5416082c30cda18944e687c100be280202ac00515ae268c55d8233084635fa026c627009a013e00d8035203a001402786cf00b9013e010801f098e00d419a85431f36013c7e082290479013e80e8005004e3e52026c01f006a407401080051182009c30c878d0e6201341608a1913ba)))) (q (q (ReplayFast.packedGroup 6 0x445b7920b20423b4400081bd0c6a154c90484bf19ae47f432784430c3e178c2ee85291e8e099c05a81c323fe0f4404c8a4a8023000c31a837d0006007c08b8043002a17243028ed10bba009400880010092084401883968023000c02186350aa6009401d8629070617242f18a610a5218142238017002a335c2ad8035004e11e41f984b5023e00440838113085a0f5c2ed845f102e049c4854027800600942e485dd0c9e009c7a38396804f000c32781170b92007c01b804312f2005c31a85530ab600ec31485e314c200d42ee8789080a1c2466b8093030a238c175891e804b000c00f81170c6a154c02185c90bc6298430280170c9e009c0128037007600d401440378006178c53085dd020e28743f4864a806b11942348806805318a44bc8969012e25c2012c003004e010c4bc80170c6a154c2ad85290b921814223801519ae118401d84790c520fcc25a811f0022041c0128cb0804f000c00f8117008600542e486051da2178c2ee844719ae193c0008ef1009208448d786670c96099c39484ab182a00ea012c10112e100860008d97004234846c84021804207346cc80ff1b25008676980ff1db1007e0018015022e0b747d080c10b92178c53082230121006607f8ef4802b3cfc0014013929a121c4af4011a1c203cc0788666801f48242979020801b005c001400581023072001c0050d6e000a002c00d00be043c2be80130082004402a8077000a02342fa800f003e018c068805d0006008c02c83931f1a460401d400f83de004c0074011879a0044009c085001a000c21f80d88023003c0068011000a018c00280ed01ba01dc00180131b6602ca009c00501a2043c2fa80c71eb10046002806a801f0034020801f00be0014035810f0bea437c6fd823100e500363308002800b09cc001c073000a000c2998109002a14e408785a50031000e039804d0bee0014006801f0466005400780031f96151c05e805f053a3f6408b8d5100820154164808a80070044027807300060052007c00d021e007c007801301720104164812e802700340878073000a007c1198020802301cc002800d003e08cc00a91ab002600440878d67151a008602e80ab0041004600a8291000a169400880ba80270054148800d00260b5410f821901623b2a009c01523560a44039804d0bee0014006801f0466003c69980251ace2a34009805c804b00541488073000a003400f82330b4a01a200ccfcb0401003e80e83c700ee005412a901c801b01cc02681b5021e001429c800d00be05fc3ad856501f6008405b803a801b02a40068073008201dc00a807500ba0b0c06880050b4a01e41c68507036a042c087400d8c2e0052002c061004e00540288005001a06c40db91a2801b01840138045001a27ac00a400d801a005424b8051000a019416b82b5045a0e640588e771d8e3b1422a803a801b00540078437001a154401e400d802a0144006806501aa043c00786550032009401a85ef0bd2178c8b88015079227ac122822b044600841cc80f50052157c01b4035802a195402880250032003403280d510ca0fec03e8267016a033c6b383c913d6027c1228105045600841cc80f500f600d40708036808b0f340304027853a0056033806100d6011c0268071004217dc013807701da0054384805f00e634541e3804480e301342fb80790042189c013807700ce02b40748103003d011e0268067004e01e42fb80210c4e01dc035808d00820e7c283804700ba01fc00f81b500e2043a03fc627046a077c19e404780d617dc056801f046a0cf40ee85f7228631aa013cf53004e02e402e402780d6013c023807f203a0afc15280b300ce032c6fc81230b2a1bdc38482e7010611c401380f7005101fe15282dd0166019c09580790112032c03c807f036a219203fc2bf0c56023c86d830e808f0a9416e80b300ce01e403f80470113032412485ea80ff407408a80670192007c339802080fb0344006805880cf019c031805d009a01f41e4805e80fb00840358067036a043c15f855e80cf0f3400f80af00d6019c03e8585203a01e402680730bee10142cd8709215e0114088811a80fb03a406b848100fd019e04a80e900e601e402f806b003e013402080670136003403e8059079a0154022841d215e1c2404489608137017c02685f700d608c40688dfa812b01cc03c805f00d6007c0268471046217dc00f80f900fe034406b80b11e9501fe3168129010a19146674079821a00842ba812c80db389c5fa4063807603140918021015a018c0da810f0ef20774036809b00be15c403f406d80f20234056862d059e06d408785f5018a048c03c8077004215c4031877903ba13043e280c3071202bc1cd81ef00aa01dc050844b0c7a1224020806b012a01143b6815100da434a061c3d707a6030c02c40c5818a02b603c808d036a02b403c8077015e043c2fa806100e6031c29c8912813701e4046c041058e01aa038c10b00e50036006824d0952003412681110c92008404285830b12191404680c30bee037c31380230866065c030804d00be12ec2388d7d090a00ec7c680ee801b01c400682d500e6013c001c29d000500360068061001a01c406185f7015e049404d40c38046013204dc0c9021201cc03b80e90a66244a038c2530c5a01c404d8502815317dc0264071801a01dc011810f10ca) (ReplayFast.packedGroup 5 0x3cc245802f0466029c69980a5001621c200ec003000a003400385410006021c8a9800903ea3d4c5a388c918c6126200bd1a10009004e001800504a229840018017000a00340da855b0046007404389790012001c00989690aee393448f8e3b061d005e00180050a82000c0028009010e092400e8979001a09443048011225a3e3c14d84492342069c009828b01e23a547468017046a122a011c01d000a004480e846f08da46743308804803b00444af4017961e2c7420e89148027247c0c48816801f00440908309083a3b5c59e82391899001601d8003000e004424a800f003e00746a48ef5004a009c009860708a610e43238023004e007401280070022125477a801f002e003c0ce81391d22001473e4027803e00aa002c003000e004400984391de612740024025802235ec8708a7923a9007600b801c803f144c0014013802606f4036400f8006003c39d8607002212540038453087218fc323801d1dea007c7d38023819629842dd85ed04ae103c09e834f06aa02fa00fc0030872001c77980110e760674748849d14ed007600e8002801f000c0088495000e003c77a8017003b0b7487082530d6a3e9c8ea40178072000a003c0030072001a007d0b914ed00262918002800f000c2898003001e09441658609051200540088087050e09a4110877901d63d4c00b844901ce04d480e86030c7e001c10d81a7045244b40ce849708fa3dac8a4817b06361514899803b0b22047400f8023004a009c0048ed71d2a3a0c00e812700ad00260048568804f002474940258692012a011cbff17de1f5c04b401f80222fd40368d451e122f1420e8c24802b1504001400f802a4084007801f000601bc0da85530a2609247688bce803f000c00a801723fe003c037902100220c540da8da90aa6007c224824923fa3b4420e800101c63c2a00fc0030c0a145c32285a6801f000c00a92092042004400785290a9a1554905801f23fa008c80e802b037a17d45178a3d1512009431582bf0aee244a00fc003002a003c2a6920b0aaa40840088315002e11248ff841d1da200040de801f1dae009651e82391511007e0018015241640847688001037a112410f80331e19003e0018015086a47f40088315001e005c22491ff083a3c2a007c003002a003c289920a802b000c224800321c200fc1658779035235ec051801519e2154c3ce91010c450056165877921c206a40f48f8e8023000c3278011059618d42a980151af61de487080a3007e016c8e38d00802b000c31a8529002a2dbc76885530886415400881172042482c9048001037a007c9038a3d15121d1c3aa877b1e5d007e0018015022e)) (q (ReplayFast.packedGroup 3 0x3f4500400b8006002c00b800d000e000400f8bf5044e1124779841d17950006001800504a21824145800102324552000c003000a094430482870516000400b8013001a00240438bf504560874224912d01e6003c0174015802a0012005c00309da001404385a3002e004c1288609003a11247d7863f225a002c02991490636008c1458287000203cc01681cd043a006a011c00309da001404385a3002600240038221044e086c30d8ec31de23be411c85631685006e0038ecf1dba3b4c113809c8017000c00284ed00260074896803f0a820a6c7a980870b460044006901d0012094430480070492069414580010036) (q (ReplayFast.packedGroup 2 0x144c001800b002e00141288609000e0044301863f089244b40608001035e452462d8009044e3bcc7778eed092e0062004c003000a18241288001035e180c31f8017225a030462d91490892002c009801105160a1c0798497043a0082000c003000a0054896803f001600440098009000e06940008c23165e) (ReplayFast.packedGroup 0 0x182a10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32539 : (runProg 6 (evenMask 217) (s32539,get4 s32539 0) p32539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h87 h90 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s32539 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4907 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1100,(R (R Z5297 u63 63) u127 127),Z1100,Z1100⟩,⟨Z2198,(R (R Z5816 u63 63) u127 127),Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z7045,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z306 7),Z5012,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1384,Z5500,Z1384,Z1384⟩,⟨(R u126 Z2394 126),Z6028,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3372,(R Z7356 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5107 u84 84) u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1659,(R Z5609 u109 109),Z1659,Z1659⟩,⟨Z2637,Z6340,Z2637,Z2637⟩,⟨Z3610,(R Z7752 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z723 7),Z5211,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1868 100),Z5740,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u62 Z2792 62),Z6712,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3830⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4927,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5421,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2248,Z5840,Z2248,Z2248⟩,⟨(R Z3121 u122 122),Z7200,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5028 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5520 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6079,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3425,Z7483,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z598 76),(R Z5138 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1729,(R (R Z5628 u109 109) u117 117),Z1729,Z1729⟩,⟨Z2662,Z6460,Z2662,Z2662⟩,⟨Z3649,Z7822,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z823 1),Z5233,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1943,Z5758,Z1943,Z1943⟩,⟨(R u87 Z2858 87),Z6884,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4959,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1207 u23 23),(R Z5456 u109 109),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u76 Z2284 76),Z5860,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3197 126),Z7247,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5048,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u62 Z1509 62),Z5553,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2512 57),Z6172,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3498,(R Z7633 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z653,(R Z5158 u84 84),Z653,Z653⟩,⟨Z1758,(R Z5648 u117 117),Z1758,Z1758⟩,⟨(R Z2692 u36 36),Z6524,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3738⟩,⟨⟨(R Z940 u23 23),Z5261,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u104 Z2923 104),Z6905,(R u104 Z2923 104),(R u104 Z2923 104)⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4982,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z5476,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,Z5930,Z2348,Z2348⟩,⟨Z3322,Z7276,Z3322,Z3322⟩⟩,⟨⟨(R Z517 u12 12),(R Z5071 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1608,(R Z5577 u117 117),Z1608,Z1608⟩,⟨(R Z2585 u18 18),Z6260,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3530,Z7714,Z3530,Z3530⟩⟩,⟨⟨Z689,(R Z5178 u84 84),Z689,Z689⟩,⟨(R u100 Z1846 100),Z5722,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2732,Z6596,Z2732,Z2732⟩,Z3789⟩,⟨⟨(R Z1044 u23 23),Z5279,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2125 121),Z5796,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4912 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,(R (R Z5302 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2224,(R (R Z5824 u109 109) u117 117),Z2224,Z2224⟩,⟨(R u121 Z3048 121),Z7172,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5016,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1390,(R (R Z5507 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2405,Z6036,Z2405,Z2405⟩,⟨Z3378,Z7393,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z586 76),(R Z5112 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1674 1),(R Z5613 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2647,(R Z6409 u28 28),Z2647,Z2647⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z774,Z5216,Z774,Z774⟩,⟨Z1885,Z5744,Z1885,Z1885⟩,⟨(R u126 Z2815 126),(R Z6808 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4931,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5426,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨Z2269,Z5845,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7229,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5033 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,Z5537,Z1450,Z1450⟩,⟨(R u104 Z2482 104),Z6100,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3443,Z7576,Z3443,Z3443⟩⟩,⟨⟨Z615,(R (R Z5144 u84 84) u117 117),Z615,Z615⟩,⟨(R Z1738 u36 36),Z5633,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2666,Z6480,Z2666,Z2666⟩,Z3672⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5238,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1950 u40 40),(R Z5762 u109 109),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2885,Z6889,Z2885,Z2885⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1234 u72 72) u84 84),Z5461,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 Z3207 126),Z7258,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z5055 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),(R Z5559 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2541 121),Z6192,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,(R Z7650 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z664,(R Z5162 u84 84),Z664,Z664⟩,⟨Z1782,(R (R Z5652 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2697,(R Z6536 u28 28),Z2697,Z2697⟩,Z3756⟩,⟨⟨(R u87 Z961 87),Z5265,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5781,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u57 Z2936 57),Z6910,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4343⟩⟩,⟨⟨⟨Z268,Z4986,Z268,Z268⟩,⟨Z1341,(R (R Z5480 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u62 Z2358 62),Z5964,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,Z7289,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z523 76),(R Z5092 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5585 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u82 Z2605 82),Z6284,(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3545,Z7728,Z3545,Z3545⟩⟩,⟨⟨(R Z701 u94 94),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5726 u109 109),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2741,Z6628,Z2741,Z2741⟩,Z3803⟩,⟨⟨(R u87 Z1051 87),(R (R Z5284 u63 63) u127 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2157,(R (R Z5801 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u121 Z2960 121),Z6990,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4917 u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1115 82),(R Z5307 u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2237,(R (R (R Z5831 u63 63) u109 109) u127 127),Z2237,Z2237⟩,⟨Z3071,Z7190,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5020 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1421 90),Z5512,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2427 u63 63),Z6052,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3386,(R Z7444 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z590 76),(R Z5118 u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1695 65),Z5618,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6424,Z2652,Z2652⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z782,Z5224,Z782,Z782⟩,⟨Z1895,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1895,Z1895⟩,⟨Z2825,(R Z6840 u28 28),Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4935,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5432,Z1193,Z1193⟩,⟨Z2274,(R (R Z5851 u63 63) u127 127),Z2274,Z2274⟩,⟨(R u62 Z3182 62),Z7237,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5038 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1470,(R Z5543 u109 109),Z1470,Z1470⟩,⟨(R u104 Z2488 104),Z6120,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3451,(R Z7589 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z5148 u84 84),Z625,Z625⟩,⟨Z1746,Z5638,Z1746,Z1746⟩,⟨Z2671,(R Z6493 u28 28),Z2671,Z2671⟩,Z3708⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5242,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u104 Z1954 104),Z5768,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z2904 u40 40) u64 64),Z6893,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4971 u109 109),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5466,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2306,(R Z5869 u117 117),Z2306,Z2306⟩,⟨(R u126 Z3303 126),Z7264,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5060 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1577 u23 23) u63 63),Z5566,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R Z2556 u117 117),Z6212,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3512,(R Z7689 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z675,(R (R (R Z5168 u84 84) u109 109) u117 117),Z675,Z675⟩,⟨(R Z1790 u36 36),(R Z5713 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u100 Z2704 100),(R Z6563 u28 28),(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3763⟩,⟨⟨Z980,(R Z5269 u109 109),Z980,Z980⟩,⟨(R u57 Z2086 57),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2941 57),Z6921,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4411⟩⟩,⟨⟨⟨Z290,(R (R Z4990 u63 63) u127 127),Z290,Z290⟩,⟨Z1359,Z5488,Z1359,Z1359⟩,⟨(R u62 Z2365 62),Z5984,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z573 76),(R Z5097 u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1642,Z5601,Z1642,Z1642⟩,⟨Z2619,Z6304,Z2619,Z2619⟩,⟨Z3575,(R Z7735 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u62 Z2777 62),Z6652,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3818⟩,⟨⟨Z1078,(R (R Z5288 u109 109) u117 117),Z1078,Z1078⟩,⟨(R Z2183 u122 122),Z5808,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7003,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4922,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5311 u63 63) u127 127),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2241,(R (R (R Z5836 u63 63) u109 109) u127 127),Z2241,Z2241⟩,⟨(R (R Z3097 u28 28) u64 64),Z7194,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z5024,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1427,Z5516,Z1427,Z1427⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z6063 u28 28),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3413,(R Z7451 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5123 u84 84) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z5622,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,Z6444,Z2658,Z2658⟩,⟨Z3642,Z7779,Z3642,Z3642⟩⟩,⟨⟨Z800,Z5229,Z800,Z800⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5753 u109 109),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R (R Z2847 u23 23) u63 63),(R Z6845 u28 28),(R (R Z2847 u23 23) u63 63),(R (R Z2847 u23 23) u63 63)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4955,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,Z5437,Z1200,Z1200⟩,⟨(R u76 Z2278 76),(R (R Z5856 u63 63) u127 127),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3192 62),Z7241,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5043 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1495 u94 94),Z5548,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u104 Z2500 104),Z6148,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3469,(R Z7594 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),(R (R Z5153 u84 84) u117 117),(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1753 100),(R Z5643 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2679,Z6500,Z2679,Z2679⟩,Z3729⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R (R Z5246 u63 63) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1975,(R (R Z5773 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u104 Z2914 104),Z6898,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4201⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4977,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u121 Z1274 121),Z5470,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2316,Z5878,Z2316,Z2316⟩,⟨(R Z3315 u127 127),Z7270,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u90 Z485 90),(R Z5066 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u87 Z1584 87),(R Z5573 u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2566,Z6244,Z2566,Z2566⟩,⟨Z3521,(R Z7694 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z679,(R (R Z5174 u84 84) u117 117),Z679,Z679⟩,⟨(R u100 Z1799 100),(R Z5717 u109 109),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2723,Z6576,Z2723,Z2723⟩,Z3780⟩,⟨⟨(R (R Z994 u18 18) u28 28),(R Z5273 u117 117),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u121 Z2112 121),(R Z5790 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2947 57),Z6944,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5006,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1370,Z5494,Z1370,Z1370⟩,⟨(R u126 Z2388 126),Z6004,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3353,Z7341,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1654 u94 94),Z5605,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2626,Z6320,Z2626,Z2626⟩,⟨Z3593,(R Z7740 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5736,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u62 Z2786 62),Z6672,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3825⟩,⟨⟨Z1092,Z5292,Z1092,Z1092⟩,⟨(R Z2188 u122 122),(R Z5812 u117 117),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3018,Z7036,Z3018,Z3018⟩,(R (R Z4729 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4908 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1101 u18 18),(R Z5299 u117 117),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2207,(R Z5817 u109 109),Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z7046,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5013 u109 109),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1387,(R (R Z5502 u63 63) u127 127),Z1387,Z1387⟩,⟨(R Z2396 u109 109),Z6029,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3373,(R Z7358 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z582 76),(R Z5108 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),Z5610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6348,Z2642,Z2642⟩,⟨Z3611,(R Z7753 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z725 7),Z5212,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5741,Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z6713,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3833⟩⟩,⟨⟨⟨Z35,Z4928,Z35,Z35⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5423 u109 109),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2254,(R (R Z5842 u63 63) u127 127),Z2254,Z2254⟩,⟨(R Z3123 u122 122),Z7201,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5029 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u76 Z1439 76),Z5532,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2477 u64 64),Z6080,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3427,Z7484,Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z5139 u84 84),Z599,Z599⟩,⟨Z1732,(R Z5630 u109 109),Z1732,Z1732⟩,⟨Z2663,Z6464,Z2663,Z2663⟩,⟨Z3651,Z7831,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5234 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1945 u40 40),Z5759,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6885,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3876⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4960,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u87 Z1212 87),Z5457,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R u100 Z2285 100),(R (R Z5861 u63 63) u127 127),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3198 126),(R Z7248 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5050 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 Z1510 62),Z5556,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2516 57),Z6176,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,(R Z7643 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z654,(R Z5159 u84 84),Z654,Z654⟩,⟨Z1763,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1763,Z1763⟩,⟨Z2693,Z6527,Z2693,Z2693⟩,Z3739⟩,⟨⟨(R Z942 u23 23),Z5262,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u7 Z1996 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u104 Z2924 104),Z6906,(R u104 Z2924 104),(R u104 Z2924 104)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4983 u109 109),Z247,Z247⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5477 u117 117),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u62 Z2351 62),Z5942,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,Z7277,Z3323,Z3323⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1614,(R (R Z5580 u63 63) u127 127),Z1614,Z1614⟩,⟨(R Z2586 u18 18),Z6264,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3531,Z7716,Z3531,Z3531⟩⟩,⟨⟨Z691,(R (R Z5179 u84 84) u117 117),Z691,Z691⟩,⟨(R u100 Z1847 100),Z5723,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,Z3799⟩,⟨⟨(R Z1046 u23 23),(R Z5281 u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2136,Z5797,Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6979,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4619 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4914 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z1108 82),(R Z5303 u117 117),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2226,(R Z5825 u109 109),Z2226,Z2226⟩,⟨(R u121 Z3058 121),Z7173,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5017 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1391,(R (R Z5508 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2412,Z6040,Z2412,Z2412⟩,⟨Z3382,(R Z7413 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),Z5614,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R Z6411 u28 28),Z2648,Z2648⟩,⟨Z3616,(R Z7764 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z778,Z5219,Z778,Z778⟩,⟨Z1888,(R (R Z5746 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u126 Z2816 126),(R Z6819 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4932,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5427 u117 117),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u100 Z2270 100),(R (R Z5846 u63 63) u127 127),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7231,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1459,(R Z5538 u117 117),Z1459,Z1459⟩,⟨Z2484,Z6104,Z2484,Z2484⟩,⟨Z3445,(R Z7578 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z620,(R Z5145 u84 84),Z620,Z620⟩,⟨(R u100 Z1740 100),(R Z5634 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2667,Z6484,Z2667,Z2667⟩,Z3675⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5239 u109 109),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u104 Z1951 104),(R (R Z5764 u109 109) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2899 u40 40) u64 64),Z6890,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4968,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5463 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2297,Z5866,Z2297,Z2297⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z7261,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z5056 u63 63) u127 127),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1553,(R Z5561 u109 109),Z1553,Z1553⟩,⟨(R u121 Z2542 121),(R Z6196 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,(R Z7651 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z666,(R Z5163 u84 84),Z666,Z666⟩,⟨(R Z1787 u36 36),(R Z5709 u109 109),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2698 100),(R Z6544 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3759⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5266,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u104 Z2070 104),(R (R Z5782 u63 63) u127 127),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2938 57),Z6911,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4359⟩⟩,⟨⟨⟨Z269,(R Z4987 u117 117),Z269,Z269⟩,⟨Z1352,(R Z5481 u109 109),Z1352,Z1352⟩,⟨(R u62 Z2360 62),Z5968,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,Z7291,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z529 76),(R Z5093 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1630 u64 64),(R (R Z5586 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2607 u122 122),Z6288,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3547,Z7732,Z3547,Z3547⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z5183 u84 84) u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5728 u109 109) u117 117),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2744,Z6632,Z2744,Z2744⟩,Z3805⟩,⟨⟨Z1054,(R Z5285 u109 109),Z1054,Z1054⟩,⟨Z2159,Z5804,Z2159,Z2159⟩,⟨(R u121 Z2961 121),(R Z6995 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4918 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R Z5308 u117 117),Z1118,Z1118⟩,⟨Z2238,(R (R Z5832 u109 109) u117 117),Z2238,Z2238⟩,⟨(R Z3092 u64 64),Z7191,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5021 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5513 u109 109),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6055,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3388,(R Z7446 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5119 u84 84) u109 109),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1698 65),Z5619,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z6428,Z2655,Z2655⟩,⟨Z3632,(R Z7768 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z783 u12 12),Z5225,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1897,Z5750,Z1897,Z1897⟩,⟨Z2826,(R Z6841 u28 28),Z2826,Z2826⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4936 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,Z5433,Z1195,Z1195⟩,⟨(R u76 Z2275 76),(R (R Z5852 u63 63) u127 127),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3183 62),(R Z7238 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z436,Z5039,Z436,Z436⟩,⟨Z1472,Z5544,Z1472,Z1472⟩,⟨(R u104 Z2489 104),Z6124,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3452,(R Z7590 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z631,(R Z5150 u84 84),Z631,Z631⟩,⟨(R u100 Z1749 100),(R Z5639 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2673,(R Z6495 u28 28),Z2673,Z2673⟩,Z3710⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5243 u117 117),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 Z1963 104),Z5769,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2907 104),Z6894,(R u104 Z2907 104),(R u104 Z2907 104)⟩,(R Z4135 u84 84)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4972,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5467,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2308,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2308,Z2308⟩,⟨(R u126 Z3304 126),Z7265,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5062 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5568 u117 117),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2560,Z6224,Z2560,Z2560⟩,⟨Z3515,(R Z7690 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z676,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z676,Z676⟩,⟨Z1791,Z5714,Z1791,Z1791⟩,⟨(R u100 Z2706 100),(R Z6564 u28 28),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3775⟩,⟨⟨Z989,Z5270,Z989,Z989⟩,⟨(R u57 Z2089 57),Z5786,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),(R Z6922 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,Z5002,Z291,Z291⟩,⟨Z1360,Z5489,Z1360,Z1360⟩,⟨(R u62 Z2367 62),Z5988,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3341,Z7305,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5098 u84 84) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1649,Z5602,Z1649,Z1649⟩,⟨Z2620,Z6308,Z2620,Z2620⟩,⟨Z3579,(R Z7737 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5187 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5732,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u62 Z2780 62),Z6660,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3821⟩,⟨⟨Z1079,(R Z5289 u109 109),Z1079,Z1079⟩,⟨(R Z2185 u122 122),Z5809,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7023,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4711 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4923,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R Z5312 u63 63) u127 127),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2242,(R (R (R Z5837 u63 63) u109 109) u127 127),Z2242,Z2242⟩,⟨(R Z3118 u122 122),Z7195,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5025 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),(R Z5517 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,Z6068,Z2454,Z2454⟩,⟨Z3415,(R Z7452 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z595 76),(R Z5124 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),Z5623,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2659,Z6448,Z2659,Z2659⟩,⟨Z3644,Z7791,Z3644,Z3644⟩⟩,⟨⟨(R u76 Z803 76),Z5230,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1924,Z5755,Z1924,Z1924⟩,⟨(R Z2848 u23 23),(R Z6846 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4956,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1203 u23 23),Z5438,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u100 Z2279 100),(R Z5857 u117 117),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u62 Z3193 62),Z7242,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5044,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1496 u94 94),(R (R Z5550 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2503,Z6156,Z2503,Z2503⟩,⟨Z3470,(R Z7595 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5154 u84 84),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1754 100),Z5644,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2681,Z6508,Z2681,Z2681⟩,Z3733⟩,⟨⟨Z917,Z5258,Z917,Z917⟩,⟨(R u7 Z1990 7),Z5774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u104 Z2916 104),Z6899,(R u104 Z2916 104),(R u104 Z2916 104)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z5472 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2318,Z5886,Z2318,Z2318⟩,⟨Z3317,Z7271,Z3317,Z3317⟩⟩,⟨⟨Z493,(R Z5068 u84 84),Z493,Z493⟩,⟨(R u87 Z1590 87),Z5574,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2572,Z6248,Z2572,Z2572⟩,⟨Z3522,(R Z7695 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z680,(R Z5175 u84 84),Z680,Z680⟩,⟨Z1805,Z5718,Z1805,Z1805⟩,⟨Z2726,Z6580,Z2726,Z2726⟩,Z3782⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z5274,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u121 Z2117 121),(R (R Z5792 u109 109) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2948 57),(R Z6961 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5008 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1373,(R Z5495 u117 117),Z1373,Z1373⟩,⟨(R u126 Z2390 126),Z6008,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3355,(R Z7343 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z578 76),(R Z5102 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1655 u94 94),Z5606,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2631,Z6324,Z2631,Z2631⟩,⟨Z3596,(R Z7742 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R (R Z5737 u63 63) u127 127),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u62 Z2787 62),Z6700,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3827⟩,⟨⟨(R Z1097 u18 18),Z5293,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2189,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2189,Z2189⟩,⟨(R u57 Z3020 57),Z7038,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4910 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1102 u18 18),Z5300,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2220,(R (R Z5819 u109 109) u117 117),Z2220,Z2220⟩,⟨(R u121 Z3046 121),Z7052,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z310 7),Z5014,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1388,(R Z5503 u117 117),Z1388,Z1388⟩,⟨Z2401,Z6031,Z2401,Z2401⟩,⟨Z3375,(R Z7360 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z583 76),(R Z5110 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1666 1),Z5611,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6404,Z2643,Z2643⟩,⟨Z3613,(R Z7756 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z758,Z5213,Z758,Z758⟩,⟨Z1873,(R (R Z5742 u63 63) u127 127),Z1873,Z1873⟩,⟨(R u126 Z2812 126),(R Z6769 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4929 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5424,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5843 u117 117),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3124,(R Z7217 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z421 65),(R Z5030 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5535,Z1447,Z1447⟩,⟨(R (R Z2478 u40 40) u64 64),Z6087,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3428,Z7488,Z3428,Z3428⟩⟩,⟨⟨Z605,(R Z5141 u84 84),Z605,Z605⟩,⟨(R Z1734 u36 36),(R (R (R Z5631 u63 63) u109 109) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2664,Z6468,Z2664,Z2664⟩,Z3661⟩,⟨⟨(R u1 Z827 1),Z5236,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1948 u40 40),(R (R Z5760 u63 63) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2878,Z6886,Z2878,Z2878⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1217 87),Z5458,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R Z5862 u63 63) u127 127),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 Z3201 126),(R Z7256 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z5051 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1515 62),Z5557,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2518 57),Z6184,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,(R Z7646 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z5160 u84 84),Z657,Z657⟩,⟨Z1765,Z5650,Z1765,Z1765⟩,⟨Z2694,Z6528,Z2694,Z2694⟩,Z3741⟩,⟨⟨(R Z943 u23 23),Z5263,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u7 Z1997 7),(R Z5779 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2926,Z6908,Z2926,Z2926⟩,Z4313⟩⟩,⟨⟨⟨Z259,Z4984,Z259,Z259⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5478,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u62 Z2354 62),Z5956,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3324,Z7281,Z3324,Z3324⟩⟩,⟨⟨Z519,(R Z5088 u84 84),Z519,Z519⟩,⟨Z1620,(R Z5581 u117 117),Z1620,Z1620⟩,⟨(R u82 Z2593 82),Z6268,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3533,Z7717,Z3533,Z3533⟩⟩,⟨⟨Z693,(R Z5180 u84 84),Z693,Z693⟩,⟨(R u100 Z1848 100),(R (R Z5724 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2738,Z6608,Z2738,Z2738⟩,Z3800⟩,⟨⟨(R Z1047 u23 23),Z5282,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2147,(R Z5798 u117 117),Z2147,Z2147⟩,⟨(R u121 Z2958 121),Z6980,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4627 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4915 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z1109 82),Z5304,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2233,(R (R (R Z5827 u63 63) u109 109) u127 127),Z2233,Z2233⟩,⟨(R u121 Z3059 121),Z7179,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z336 7),Z5018,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1392,Z5510,Z1392,Z1392⟩,⟨(R Z2425 u63 63),Z6043,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3384,(R Z7434 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z588 76),(R Z5116 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1692 65),Z5615,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,(R Z6412 u28 28),Z2649,Z2649⟩,⟨Z3617,(R Z7765 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5221 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1893,(R Z5747 u117 117),Z1893,Z1893⟩,⟨(R u126 Z2818 126),(R Z6829 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4933 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1177 87),Z5428,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2271,(R Z5847 u117 117),Z2271,Z2271⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7232,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z5036,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5541 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u104 Z2485 104),Z6108,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3446,Z7587,Z3446,Z3446⟩⟩,⟨⟨Z621,(R Z5146 u84 84),Z621,Z621⟩,⟨(R u100 Z1741 100),Z5635,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2668,Z6488,Z2668,Z2668⟩,Z3677⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5240,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u104 Z1952 104),(R Z5766 u109 109),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R Z2900 u64 64),(R Z6891 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨Z141,Z4969,Z141,Z141⟩,⟨(R u57 Z1250 57),Z5464,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2299,(R (R Z5867 u63 63) u127 127),Z2299,Z2299⟩,⟨(R u126 Z3301 126),Z7262,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z5058 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1554,(R (R Z5562 u109 109) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6200,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3508,Z7687,Z3508,Z3508⟩⟩,⟨⟨Z667,(R (R (R Z5164 u63 63) u84 84) u127 127),Z667,Z667⟩,⟨(R Z1788 u36 36),Z5710,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2700 100),(R Z6548 u28 28),(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3760⟩,⟨⟨Z976,(R (R Z5267 u63 63) u127 127),Z976,Z976⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5783 u117 117),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u57 Z2939 57),Z6916,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z4988,Z270,Z270⟩,⟨Z1353,(R Z5482 u109 109),Z1353,Z1353⟩,⟨(R u62 Z2362 62),Z5972,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3335,Z7292,Z3335,Z3335⟩⟩,⟨⟨Z535,(R Z5095 u84 84),Z535,Z535⟩,⟨(R (R Z1632 u28 28) u64 64),Z5598,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2613,Z6292,Z2613,Z2613⟩,⟨Z3550,(R Z7733 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z703 u94 94),(R Z5184 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1853 100),(R Z5729 u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2772,Z6644,Z2772,Z2772⟩,Z3806⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5286 u109 109),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2161,Z5805,Z2161,Z2161⟩,⟨(R u121 Z2962 121),(R Z6999 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4689 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4919 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z1121 82),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2239,(R (R Z5833 u109 109) u117 117),Z2239,Z2239⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7192 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z5022,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1424 90),Z5514,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z6056,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,⟨Z3390,(R Z7449 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z592 76),(R Z5120 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1700 65),Z5620,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6436,Z2656,Z2656⟩,⟨Z3633,Z7772,Z3633,Z3633⟩⟩,⟨⟨(R u76 Z796 76),(R Z5227 u109 109),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z5751 u63 63) u127 127),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨Z2828,(R Z6842 u28 28),Z2828,Z2828⟩,Z3863⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4952,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1197,Z5434,Z1197,Z1197⟩,⟨(R u100 Z2276 100),Z5854,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 Z3190 62),Z7239,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z440,Z5040,Z440,Z440⟩,⟨Z1485,Z5545,Z1485,Z1485⟩,⟨(R u104 Z2495 104),Z6128,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3456,(R Z7591 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5151 u84 84),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1750 100),Z5640,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2675,(R Z6496 u28 28),Z2675,Z2675⟩,Z3712⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5244,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 Z1965 104),(R Z5770 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2910 104),Z6895,(R u104 Z2910 104),(R u104 Z2910 104)⟩,(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4973,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5468,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2310,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2310,Z2310⟩,⟨(R u126 Z3305 126),Z7266,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u90 Z483 90),(R Z5063 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1580,Z5569,Z1580,Z1580⟩,⟨Z2561,Z6232,Z2561,Z2561⟩,⟨Z3517,(R Z7691 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z677,(R Z5172 u84 84),Z677,Z677⟩,⟨(R u100 Z1793 100),Z5715,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u100 Z2709 100),(R Z6568 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3776⟩,⟨⟨(R (R Z991 u18 18) u28 28),Z5271,(R (R Z991 u18 18) u28 28),(R (R Z991 u18 18) u28 28)⟩,⟨(R u57 Z2093 57),(R (R Z5787 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2943 57),Z6923,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨Z293,Z5003,Z293,Z293⟩,⟨(R Z1363 u28 28),Z5491,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2368 62),(R Z5992 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3351,(R Z7322 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z575 76),(R Z5099 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1652,Z5603,Z1652,Z1652⟩,⟨Z2622,(R Z6312 u28 28),Z2622,Z2622⟩,⟨Z3589,(R Z7738 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5734 u117 117),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u62 Z2781 62),Z6664,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3823⟩,⟨⟨Z1080,(R Z5290 u109 109),Z1080,Z1080⟩,⟨(R Z2186 u122 122),(R (R Z5810 u63 63) u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7024,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R (R Z4719 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4924,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5418,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2243,Z5838,Z2243,Z2243⟩,⟨(R Z3119 u122 122),Z7198,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z5026,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5518,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2461,Z6076,Z2461,Z2461⟩,⟨Z3422,Z7470,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z596 76),(R Z5125 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1706,(R (R Z5624 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2660,Z6452,Z2660,Z2660⟩,⟨Z3645,Z7796,Z3645,Z3645⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z5231 u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1931,Z5756,Z1931,Z1931⟩,⟨(R (R Z2849 u23 23) u63 63),(R Z6847 u28 28),(R (R Z2849 u23 23) u63 63),(R (R Z2849 u23 23) u63 63)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4957,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u23 23),(R (R Z5442 u63 63) u127 127),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u76 Z2281 76),(R Z5858 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7244,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R (R Z5046 u63 63) u127 127),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1498 u94 94),(R Z5551 u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2507,Z6160,Z2507,Z2507⟩,⟨Z3471,(R Z7596 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5155 u84 84),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1755,(R (R Z5646 u63 63) u127 127),Z1755,Z1755⟩,⟨Z2684,Z6512,Z2684,Z2684⟩,Z3735⟩,⟨⟨Z926,Z5259,Z926,Z926⟩,⟨(R u7 Z1992 7),(R Z5775 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u104 Z2920 104),Z6900,(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4980,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z5474,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2319,Z5890,Z2319,Z2319⟩,⟨Z3318,Z7274,Z3318,Z3318⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5069 u84 84) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1602 u79 79) u127 127),Z5575,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨Z2581,Z6252,Z2581,Z2581⟩,⟨Z3524,(R Z7696 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z683,(R Z5176 u84 84),Z683,Z683⟩,⟨(R (R Z1817 u67 67) u103 103),Z5719,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2729,Z6588,Z2729,Z2729⟩,Z3783⟩,⟨⟨Z1023,(R (R Z5276 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z5794 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2954 121),Z6969,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4567⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5009,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1375,Z5496,Z1375,Z1375⟩,⟨(R u126 Z2391 126),Z6020,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3357,(R Z7353 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z579 76),(R Z5105 u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1656 u94 94),(R (R Z5607 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2632,Z6328,Z2632,Z2632⟩,⟨Z3606,(R Z7745 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z720 7),Z5208,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5738,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u62 Z2789 62),Z6704,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3828⟩,⟨⟨(R Z1098 u18 18),(R Z5294 u117 117),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2194,Z5814,Z2194,Z2194⟩,⟨(R u57 Z3021 57),Z7042,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4904 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4911 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1103 82),Z5301,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2222,(R (R (R Z5822 u63 63) u109 109) u127 127),Z2222,Z2222⟩,⟨(R u121 Z3047 121),(R Z7097 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z315 7),Z5015,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1389,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1389,Z1389⟩,⟨Z2402,Z6032,Z2402,Z2402⟩,⟨Z3376,(R Z7361 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5111 u84 84) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1672 1),Z5612,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,Z6408,Z2645,Z2645⟩,⟨Z3614,(R Z7757 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z772,Z5215,Z772,Z772⟩,⟨Z1879,(R Z5743 u117 117),Z1879,Z1879⟩,⟨(R u126 Z2813 126),Z6789,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4930,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5425,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5844,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7227,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5032 u109 109) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1449,Z5536,Z1449,Z1449⟩,⟨(R (R Z2480 u40 40) u64 64),Z6092,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3430,(R Z7568 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z609,(R Z5142 u84 84),Z609,Z609⟩,⟨(R Z1735 u36 36),Z5632,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,Z6472,Z2665,Z2665⟩,Z3663⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5237,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1949,(R Z5761 u109 109),Z1949,Z1949⟩,⟨Z2882,Z6888,Z2882,Z2882⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4965 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1223,Z5459,Z1223,Z1223⟩,⟨(R u76 Z2287 76),(R Z5863 u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3202 126),Z7257,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z473,(R (R (R Z5053 u63 63) u117 117) u127 127),Z473,Z473⟩,⟨(R u62 Z1516 62),(R (R Z5558 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u121 Z2535 121),Z6188,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3503,(R Z7649 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z663,(R (R Z5161 u84 84) u117 117),Z663,Z663⟩,⟨Z1779,(R (R Z5651 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u100 Z2695 100),Z6532,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3754⟩,⟨⟨Z958,(R Z5264 u117 117),Z958,Z958⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5780,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u57 Z2935 57),Z6909,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4327⟩⟩,⟨⟨⟨Z267,Z4985,Z267,Z267⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5479,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2356 62),Z5960,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,Z7288,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z522 76),(R Z5091 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u82 Z2599 82),Z6272,(R u82 Z2599 82),(R u82 Z2599 82)⟩,⟨Z3534,Z7727,Z3534,Z3534⟩⟩,⟨⟨(R Z699 u94 94),(R Z5181 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5725 u109 109),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2740,Z6620,Z2740,Z2740⟩,Z3801⟩,⟨⟨(R Z1049 u23 23),Z5283,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2151,Z5799,Z2151,Z2151⟩,⟨(R u121 Z2959 121),(R Z6982 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4916 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1114 82),(R (R Z5306 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2236,(R (R Z5828 u109 109) u117 117),Z2236,Z2236⟩,⟨(R u121 Z3060 121),Z7186,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),Z5019,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨(R Z2426 u63 63),Z6044,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3385,Z7442,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z589 76),(R Z5117 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1694 65),(R (R Z5616 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6416,Z2651,Z2651⟩,⟨Z3619,(R Z7766 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z780 u12 12),Z5222,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1894,(R Z5748 u117 117),Z1894,Z1894⟩,⟨(R Z2821 u117 117),(R Z6839 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4934,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R (R Z5430 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u76 Z2272 76),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u62 Z3181 62),Z7236,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z430 65),Z5037,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1469,Z5542,Z1469,Z1469⟩,⟨Z2487,Z6112,Z2487,Z2487⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z623,(R (R (R Z5147 u63 63) u84 84) u127 127),Z623,Z623⟩,⟨Z1743,(R (R Z5637 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2670,Z6492,Z2670,Z2670⟩,Z3707⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z5241,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u104 Z1953 104),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6892,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,Z4111⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4970,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u57 Z1251 57),(R Z5465 u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2304,(R (R Z5868 u63 63) u127 127),Z2304,Z2304⟩,⟨(R u126 Z3302 126),Z7263,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5059 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1574 u23 23),(R (R (R Z5565 u63 63) u109 109) u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u121 Z2548 121),Z6208,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3510,(R Z7688 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z669,(R (R Z5166 u84 84) u109 109),Z669,Z669⟩,⟨(R Z1789 u36 36),Z5711,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2703,(R Z6560 u28 28),Z2703,Z2703⟩,Z3762⟩,⟨⟨Z977,Z5268,Z977,Z977⟩,⟨(R u104 (R (R Z2080 u72 72) u103 103) 104),(R Z5784 u117 117),(R u104 (R (R Z2080 u72 72) u103 103) 104),(R u104 (R (R Z2080 u72 72) u103 103) 104)⟩,⟨(R u57 Z2940 57),Z6920,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4369⟩⟩,⟨⟨⟨Z271,Z4989,Z271,Z271⟩,⟨Z1358,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1358,Z1358⟩,⟨(R u62 Z2364 62),Z5980,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3337,(R Z7297 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5096 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1638,(R Z5600 u109 109),Z1638,Z1638⟩,⟨Z2617,Z6300,Z2617,Z2617⟩,⟨Z3572,(R Z7734 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z704 u94 94),(R Z5185 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1854 100),(R Z5730 u109 109),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u62 Z2774 62),Z6648,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3808⟩,⟨⟨Z1076,(R Z5287 u109 109),Z1076,Z1076⟩,⟨Z2162,(R (R Z5806 u63 63) u127 127),Z2162,Z2162⟩,⟨(R u121 Z2963 121),(R Z7000 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u94 94),Z5310,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2240,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z2240,Z2240⟩,⟨(R (R Z3094 u28 28) u64 64),Z7193,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,Z5023,Z387,Z387⟩,⟨(R u76 Z1426 76),Z5515,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),Z6060,(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,⟨Z3412,(R Z7450 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z593 76),(R Z5122 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1701 65),(R Z5621 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,Z6440,Z2657,Z2657⟩,⟨Z3635,Z7778,Z3635,Z3635⟩⟩,⟨⟨(R u76 Z797 76),Z5228,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R Z5752 u63 63) u127 127),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨Z2837,(R Z6844 u28 28),Z2837,Z2837⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4953,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,Z5436,Z1199,Z1199⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5855,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u62 Z3191 62),Z7240,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5041 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1487,(R Z5547 u117 117),Z1487,Z1487⟩,⟨(R u104 Z2498 104),Z6136,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3458,(R Z7593 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5152 u84 84),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1752 100),(R (R Z5642 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2677,Z6497,Z2677,Z2677⟩,Z3713⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5245,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u104 Z1966 104),Z5771,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2912 104),Z6897,(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z4975 u117 117),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5469 u117 117),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2313,(R (R Z5872 u63 63) u127 127),Z2313,Z2313⟩,⟨(R u126 Z3306 126),Z7268,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z484,(R Z5064 u84 84),Z484,Z484⟩,⟨(R u87 Z1581 87),(R (R Z5571 u63 63) u127 127),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2563,Z6236,Z2563,Z2563⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z678,(R Z5173 u84 84),Z678,Z678⟩,⟨(R u100 Z1794 100),(R (R Z5716 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2714 u84 84),Z6572,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3778⟩,⟨⟨(R (R Z992 u18 18) u28 28),Z5272,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u57 Z2095 57),(R (R Z5788 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2945 57),Z6926,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4459⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5005,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1364 u28 28),(R (R Z5493 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2386 126),Z5996,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3352,(R Z7333 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z576 76),(R Z5100 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1653 u94 94),(R Z5604 u117 117),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2623,Z6316,Z2623,Z2623⟩,⟨Z3591,(R Z7739 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),(R Z5190 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1860 100),Z5735,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u62 Z2783 62),Z6668,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3824⟩,⟨⟨Z1084,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1084,Z1084⟩,⟨(R Z2187 u122 122),(R Z5811 u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7026,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4727 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4926,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5420,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2245,(R Z5839 u117 117),Z2245,Z2245⟩,⟨(R Z3120 u122 122),Z7199,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z405 1),Z5027,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 Z1433 90),Z5519,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2467,Z6077,Z2467,Z2467⟩,⟨Z3424,Z7472,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z597 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,(R Z5626 u109 109),Z1712,Z1712⟩,⟨Z2661,(R Z6456 u28 28),Z2661,Z2661⟩,⟨Z3647,Z7820,Z3647,Z3647⟩⟩,⟨⟨Z811,Z5232,Z811,Z811⟩,⟨Z1942,(R Z5757 u117 117),Z1942,Z1942⟩,⟨(R (R Z2850 u23 23) u63 63),Z6852,(R (R Z2850 u23 23) u63 63),(R (R Z2850 u23 23) u63 63)⟩,Z3874⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4958 u109 109),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1206 u23 23),Z5454,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z3195 126),Z7246,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5047 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 Z1504 62),Z5552,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u57 Z2509 57),Z6168,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3472,Z7628,Z3472,Z3472⟩⟩,⟨⟨Z652,(R (R (R Z5156 u63 63) u84 84) u127 127),Z652,Z652⟩,⟨Z1756,(R Z5647 u117 117),Z1756,Z1756⟩,⟨(R Z2689 u36 36),Z6520,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3737⟩,⟨⟨(R Z938 u23 23),(R Z5260 u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u7 Z1993 7),Z5776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u104 Z2921 104),Z6902,(R u104 Z2921 104),(R u104 Z2921 104)⟩,Z4243⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4981,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),Z5475,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,Z5918,Z2320,Z2320⟩,⟨Z3319,Z7275,Z3319,Z3319⟩⟩,⟨⟨(R Z515 u12 12),(R Z5070 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1606,(R (R Z5576 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2582 u18 18),(R Z6256 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3528,Z7701,Z3528,Z3528⟩⟩,⟨⟨Z687,(R (R (R Z5177 u63 63) u84 84) u127 127),Z687,Z687⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5721 u117 117),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2731,Z6592,Z2731,Z2731⟩,Z3784⟩,⟨⟨Z1032,Z5278,Z1032,Z1032⟩,⟨(R u121 Z2123 121),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2955 121),(R Z6972 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5011 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1377,(R (R Z5498 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z6024,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3359,(R Z7354 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z580 76),(R Z5106 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1658 u94 94),Z5608,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2635,Z6336,Z2635,Z2635⟩,⟨Z3609,(R Z7746 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z722 7),Z5209,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1864 100),(R Z5739 u117 117),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u62 Z2790 62),Z6708,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3829⟩,⟨⟨(R Z1099 u18 18),Z5295,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2196,(R (R Z5815 u63 63) u127 127),Z2196,Z2196⟩,⟨(R u57 Z3022 57),Z7044,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4906 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32539 ok32539)
