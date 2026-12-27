import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s16552 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1053967670016032868) (lf 155653) (lf 155653)) (lf 1433767) (lf 1761367) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 7674521149379438624776) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12953575607) (lf 123709823778976) (lf 963886877550231636)) (node (node (lf 10805764245) (lf 7305658333195195957270) (lf 10805764245) (lf 10805764245)) (lf 118211393151171) (lf 16175177963) (lf 116561118855252)) (node (node (lf 12013887651) (lf 127557308973136) (lf 12013887651) (lf 12013887651)) (lf 8707854107422429315212) (lf 16712122600) (lf 963880283903017032))) (node (node (node (lf 1597579) (lf 9150611991234194735176) (lf 1597579) (lf 1597579)) (lf 1466419) (lf 8120967255) (lf 11543830568)) (node (node (lf 2214731789) (lf 7231916385199915925512) (lf 2214731789) (lf 2214731789)) (lf 1597507) (lf 195719848542276) (lf 1080990363735162982)) (node (node (lf 1269787) (lf 127555698114586) (lf 1269787) (lf 1269787)) (lf 44535120437257) (lf 1925351) (lf 1116994974384062518)) (node (lf 88859811084653856798556166) (lf 53331750395977) (lf 3178765) (lf 1117012566838542426))) (node (node (node (lf 13221601413) (lf 9150666041026793046100) (lf 13221601413) (lf 13221601413)) (lf 12349374612) (lf 999919527894007962) (lf 1008906381149601846)) (node (node (lf 7674638256168252833928) (lf 8191291192222633558024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97926090784102505085681668) (lf 13208400238163494748198) (lf 1008916274136809512)) (node (node (lf 2214846487) (lf 1044931881579446308) (lf 2214846487) (lf 2214846487)) (lf 58829979623499) (lf 132506789224625) (lf 7896161326730020814902)) (node (lf 129204227498147) (lf 132505178546321) (lf 3408169) (lf 1080973874617516104))) (node (node (node (lf 900799099506311300) (lf 9150666047623862812768) (lf 900799099506311300) (lf 900799099506311300)) (lf 1581241) (lf 14967070935) (lf 109964048818248)) (node (node (lf 1220755) (lf 828747003763834900) (lf 1220755) (lf 1220755)) (lf 125908377182341) (lf 136904835915977) (lf 1117015860944044072)) (node (node (lf 12953329823) (lf 1044942877098541098) (lf 12953329823) (lf 12953329823)) (lf 1495237412451287052) (lf 8121147447) (lf 9150593966940080570422)) (node (lf 1062946280693907596) (lf 14698602707) (lf 3473755) (lf 981902379396579414)))) (node (node (node (node (lf 286739) (lf 1117024661869101168) (lf 286739) (lf 286739)) (lf 106114751783085) (lf 118211661586583) (lf 3482023)) (node (node (lf 1433745) (lf 7305631303900850290696) (lf 1433745) (lf 1433745)) (lf 12819325103) (lf 7181492323) (lf 981902375839809622)) (node (node (lf 12416458903) (lf 891813891356016662) (lf 12416458903) (lf 12416458903)) (lf 8486430125394151096454) (lf 16175177957) (lf 126456723505254)) (node (node (lf 10773348921001831055364) (lf 8191246189211708604484) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 5302214727) (lf 1933532) (lf 1035937877941076040))) (node (node (node (lf 7158066364012550996100) (lf 9150611993433217990732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1466515) (lf 8120868937) (lf 125353654517800)) (node (node (lf 5436088337) (lf 891813890416492552) (lf 5436088337) (lf 5436088337)) (lf 15235326147) (lf 128108474425509) (lf 136350985551912)) (node (node (lf 837756402512576650) (lf 1044926383752790048) (lf 837756402512576650) (lf 837756402512576650)) (lf 110514274869385) (lf 1892527) (lf 963875885588070454)) (node (lf 1035923583015338118) (lf 114912858317001) (lf 3260687) (lf 1117015865373425760))) (node (node (node (lf 1105927) (lf 8412724221582542372950) (lf 1105927) (lf 1105927)) (lf 11437512784544503578646) (lf 15101305045) (lf 1116992772475125814)) (node (node (lf 10134659219) (lf 7305586270103599759372) (lf 10134659219) (lf 10134659219)) (lf 117111747289283) (lf 15638257863) (lf 1008918473160097832)) (node (node (lf 6375596059) (lf 7305703377987562766374) (lf 6375596059) (lf 6375596059)) (lf 129206375243971) (lf 811059) (lf 8486457137089800208438)) (node (lf 6862972516324592599178) (lf 8855378520966094717072) (lf 3350935) (lf 1008918479602712652))) (node (node (node (lf 614411) (lf 9150639029324633423974) (lf 614411) (lf 614411)) (lf 105015911276715) (lf 8265145767599913156766) (lf 117660630179926)) (node (node (lf 14295408773) (lf 7305703368091958116372) (lf 14295408773) (lf 14295408773)) (lf 8412670170696942895236) (lf 1117024664621465828) (lf 1117024657037197352)) (node (node (lf 15101075617) (lf 7305793455477668479024) (lf 15101075617) (lf 15101075617)) (lf 112713566560397) (lf 2040055) (lf 112163072458828)) (node (lf 3288719403) (lf 14698569875) (lf 3391845) (lf 1053959973434638422)))) (node (node (node (node (lf 1138821) (lf 8265096218100487585864) (lf 1138821) (lf 1138821)) (lf 132504104607917) (lf 1108007568553951382) (lf 3408249)) (node (node (lf 1695883) (lf 7231862342004387381256) (lf 1695883) (lf 1695883)) (lf 7084410014100092207262) (lf 15369789603) (lf 1117010364392734806)) (node (node (lf 12416360585) (lf 1044942875756363798) (lf 12416360585) (lf 12416360585)) (lf 1646665) (lf 15906676909) (lf 1008922876307046484)) (node (node (lf 15369281699) (lf 1044946177512521798) (lf 15369281699) (lf 15369281699)) (lf 14966989007) (lf 1827007) (lf 963886880972783700))) (node (node (node (lf 4630618117) (lf 8412679184486756958292) (lf 4630618117) (lf 4630618117)) (lf 12550824099) (lf 1558295504352788506) (lf 12483657867)) (node (node (lf 11879456909) (lf 7453367386077380771848) (lf 11879456909) (lf 11879456909)) (lf 14161633475) (lf 1062977070778040516) (lf 136351925076008)) (node (node (lf 2214813717) (lf 7305793446681575456800) (lf 2214813717) (lf 2214813717)) (lf 128106595131529) (lf 24696987696) (lf 1035933479626129462)) (node (lf 22542605918217) (lf 123709085556937) (lf 3162391) (lf 918844288031883336))) (node (node (node (lf 581639) (lf 9150639020528540401750) (lf 581639) (lf 581639)) (lf 9076653869361651925142) (lf 1826911) (lf 116560715898964)) (node (node (lf 10403111059) (lf 1044926382410612748) (lf 10403111059) (lf 10403111059)) (lf 125907840344261) (lf 15504007335) (lf 963886874261880872)) (node (node (lf 10805829783) (lf 127555698212902) (lf 10805829783) (lf 10805829783)) (lf 8043708269824413548682) (lf 2023603) (lf 8265105215404137693238)) (node (lf 97318390292621) (lf 1728595) (lf 3342663) (lf 963886881375436884))) (node (node (node (lf 1663115) (lf 7231790284410349322248) (lf 1663115) (lf 1663115)) (lf 104466155454634) (lf 6510223393) (lf 123158188351584)) (node (node (lf 10256632915856606773254) (lf 1044942875622146068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 56630687899719) (lf 1117024664621449416) (lf 109963646435400)) (node (node (lf 2886000675) (lf 936853188446388286) (lf 2886000675) (lf 2886000675)) (lf 121510062301325) (lf 2023655) (lf 123158188736608)) (node (lf 11879702699) (lf 1531270608053633044) (lf 3359079) (lf 1035947773948379226)))) (node (node (node (node (lf 1204359) (lf 8265105225299742343240) (lf 1204359) (lf 1204359)) (lf 1080969475564880044) (lf 6510272597) (lf 3187075)) (node (node (lf 1433759) (lf 7231871349203642138632) (lf 1433759) (lf 1433759)) (lf 869299194036617376) (lf 15772442819) (lf 1053965467167572064)) (node (node (lf 101165808402580) (lf 1044946174291296278) (lf 101165808402580) (lf 101165808402580)) (lf 5436416071) (lf 1974503) (lf 105565600006198)) (node (node (lf 15369281669) (lf 1044949476315889738) (lf 15369281669) (lf 15369281669)) (lf 14966972615) (lf 3482023) (lf 1117009268303659092))) (node (node (node (lf 11074084997) (lf 9150593983432754987092) (lf 11074084997) (lf 11074084997)) (lf 12416491669) (lf 999920078253867210) (lf 123156846141536)) (node (node (lf 14026940553) (lf 7453376393276635529224) (lf 14026940553) (lf 14026940553)) (lf 46734412161093) (lf 1062977070777794724) (lf 123158187999272)) (node (node (lf 221197) (lf 7305658340891777351716) (lf 221197) (lf 221197)) (lf 1044945627757707400) (lf 16174948529) (lf 7822320307239519846454)) (node (lf 1400875) (lf 123709085556881) (lf 3326231) (lf 1008916280579457096))) (node (node (node (lf 1630343) (lf 9150621008329054142554) (lf 1630343) (lf 1630343)) (lf 1515703) (lf 15101321435) (lf 128655343837290)) (node (node (lf 14161240211) (lf 1044942875085275148) (lf 14161240211) (lf 14161240211)) (lf 125907571875973) (lf 9076843046387410583718) (lf 1008923970718318632)) (node (node (lf 12819095707) (lf 1044943976341749798) (lf 12819095707) (lf 12819095707)) (lf 1679437) (lf 135255098540210) (lf 8265123229802647207990)) (node (lf 130304007577765) (lf 14430150867) (lf 3391829) (lf 1035944475413495892))) (node (node (node (lf 774698310208405636) (lf 1044916486537379848) (lf 774698310208405636) (lf 774698310208405636)) (lf 1564735) (lf 123709958095056) (lf 136352327852152)) (node (node (lf 12282159251) (lf 1044919786011836438) (lf 12282159251) (lf 12282159251)) (lf 118210990497987) (lf 15906726091) (lf 128655344107626)) (node (node (lf 15235063971) (lf 127556503666756) (lf 15235063971) (lf 15235063971)) (lf 8707854109071898132676) (lf 16577781943) (lf 131954281758832)) (node (lf 11745452199) (lf 120960574963860) (lf 3359083) (lf 1035951072483262560))))) (node (node (node (node (node (lf 286725) (lf 1117018064799334500) (lf 286725) (lf 286725)) (lf 1564847) (lf 6376054855) (lf 3408241)) (node (node (lf 1187979) (lf 1044917586049024008) (lf 1187979) (lf 1187979)) (lf 12953575599) (lf 1859683) (lf 1008922873824018516)) (node (node (lf 10134659209) (lf 1044928582104989718) (lf 10134659209) (lf 10134659209)) (lf 127008023044291) (lf 15906726117) (lf 117660630483030)) (node (node (lf 15235113123) (lf 7305793463174249873470) (lf 15235113123) (lf 15235113123)) (lf 8707854109071898083468) (lf 16712122552) (lf 981894682412531784))) (node (node (node (lf 1335443) (lf 9150539935839179931724) (lf 1335443) (lf 1335443)) (lf 1499315) (lf 8120885321) (lf 109960223064104)) (node (node (lf 3288473613) (lf 7305703361494888349704) (lf 3288473613) (lf 3288473613)) (lf 13356277955) (lf 195719848542244) (lf 1117019160754192486)) (node (node (lf 102815008776339) (lf 1044942876024799258) (lf 102815008776339) (lf 102815008776339)) (lf 4899512329) (lf 1925327) (lf 900825490804768822)) (node (lf 127005875298467) (lf 62127843418185) (lf 3195149) (lf 1026943872825852000))) (node (node (node (lf 11074183301) (lf 8265123247394833252438) (lf 11074183301) (lf 11074183301)) (lf 1499191) (lf 15101305051) (lf 1026920779927552054)) (node (node (lf 1204243) (lf 1044949471886704648) (lf 1204243) (lf 1204243)) (lf 112713432342723) (lf 15638257891) (lf 1026930672914726952)) (node (node (lf 6375612447) (lf 127555698196516) (lf 6375612447) (lf 6375612447)) (lf 113813212455107) (lf 1085497268139327664) (lf 8043735279319965663286)) (node (lf 129205167038635) (lf 132506252353681) (lf 3244331) (lf 1117002671636545608))) (node (node (node (lf 106507) (lf 9150621013826612281444) (lf 106507) (lf 106507)) (lf 16711688377) (lf 14967070927) (lf 112163072073804)) (node (node (lf 14295408787) (lf 828750302298767380) (lf 14295408787) (lf 14295408787)) (lf 8412670172896167502018) (lf 136905372803301) (lf 1117018059967332392)) (node (node (lf 15100813471) (lf 891813893100847152) (lf 15100813471) (lf 15100813471)) (lf 114912724082885) (lf 7986798679) (lf 9150611981338590085174)) (node (lf 1062944631225090188) (lf 14430134467) (lf 3318163) (lf 1008923977160851542)))) (node (node (node (node (lf 548883) (lf 9150503904843137646664) (lf 548883) (lf 548883)) (lf 132503030849709) (lf 135804116066455) (lf 3391859)) (node (node (lf 1695889) (lf 7674566185375712411656) (lf 1695889) (lf 1695889)) (lf 12819325087) (lf 15504023779) (lf 1008923973335646294)) (node (node (lf 12416376969) (lf 936849887629803542) (lf 12416376969) (lf 12416376969)) (lf 8486466154191170060422) (lf 16175177933) (lf 128655746760810)) (node (node (lf 10773348921001831055364) (lf 1044943978355015748) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 6375989323) (lf 2023647) (lf 1053952276450590792))) (node (node (node (lf 1409359877) (lf 9150621000632472748108) (lf 1409359877) (lf 1409359877)) (lf 12550856883) (lf 8120967241) (lf 131950724382760)) (node (node (lf 5436219409) (lf 936849886690279432) (lf 5436219409) (lf 5436219409)) (lf 13624729795) (lf 130307766132933) (lf 12886425640)) (node (node (lf 981871590588432522) (lf 1044931881311010848) (lf 981871590588432522) (lf 981871590588432522)) (lf 128107132035271) (lf 1080992568866095278) (lf 981890284097585206)) (node (lf 1035927981061849222) (lf 132505178595533) (lf 3293455) (lf 1117018064396681316))) (node (node (node (lf 73735) (lf 9150593984532266614870) (lf 73735) (lf 73735)) (lf 105015642841239) (lf 15101305037) (lf 12886425739)) (node (node (lf 10403094675) (lf 1044917586317459468) (lf 10403094675) (lf 10403094675)) (lf 125907840311491) (lf 15638257831) (lf 1026932871938015272)) (node (node (lf 4228112407) (lf 1044931881713664038) (lf 4228112407) (lf 4228112407)) (lf 129207314784459) (lf 1666396739890462770) (lf 8855392018564662329398)) (node (lf 8633859947400709554314) (lf 8855446076609906966672) (lf 3342661) (lf 1026932878112227404))) (node (node (node (lf 1155211) (lf 7231754255613330292744) (lf 1155211) (lf 1155211)) (lf 105015911276699) (lf 1843297) (lf 119859653435482)) (node (node (lf 1745045) (lf 1044931880505704468) (lf 1745045) (lf 1745045)) (lf 8412670172895966150788) (lf 1080992019110461640) (lf 102266796605494)) (node (node (lf 123708011454609) (lf 7674737344151785357360) (lf 123708011454609) (lf 123708011454609)) (lf 121510062301381) (lf 16712130791) (lf 116561118969940)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 3424613) (lf 1117010368217940054)))) (node (node (node (node (lf 1204357) (lf 8412670170690432434248) (lf 1204357) (lf 1204357)) (lf 132503030833297) (lf 1108003719927611542) (lf 3424633)) (node (node (lf 1302663) (lf 7305649318299359805448) (lf 1302663) (lf 1302663)) (lf 106115691389089) (lf 15772475619) (lf 1008926172627337306)) (node (node (lf 12416458889) (lf 7453376400973216923670) (lf 12416458889) (lf 12416458889)) (lf 44535120453701) (lf 15906480301) (lf 981902378054402134)) (node (node (lf 11611185285) (lf 8191291226307494019142) (lf 11611185285) (lf 11611185285)) (lf 1712335) (lf 16510599358) (lf 1008922877246570580))) (node (node (node (lf 4630683653) (lf 9150548947436481200212) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 122610379350171) (lf 12886311051)) (node (node (lf 14026940557) (lf 7674728314962298044424) (lf 14026940557) (lf 14026940557)) (lf 15235375299) (lf 1062977070778040484) (lf 116561118134312)) (node (node (lf 2214813709) (lf 1044942876427452448) (lf 2214813709) (lf 2214813709)) (lf 128107132035209) (lf 202317723467824) (lf 1053947878135644214)) (node (lf 26940786663433) (lf 132505178579145) (lf 3227927) (lf 954873085050912840))) (node (node (node (lf 1122439) (lf 8486511200076538052698) (lf 1122439) (lf 1122439)) (lf 9076626847213796245654) (lf 53332690034775) (lf 116560715931732)) (node (node (lf 12013723795) (lf 1044931879968833548) (lf 12013723795) (lf 12013723795)) (lf 112713432342661) (lf 16577781959) (lf 1008922871206674472)) (node (node (lf 12819112095) (lf 7305793449980110340134) (lf 12819112095) (lf 12819112095)) (lf 8634004080183119200394) (lf 1859795) (lf 8412679167994082541622)) (node (lf 95119232770189) (lf 5839167571) (lf 3391821) (lf 981901279884951636))) (node (node (node (lf 9887797105876965343236) (lf 7305577260705321746440) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 104466155454618) (lf 123710025212113) (lf 125357211574372)) (node (node (lf 10256777031044682629126) (lf 7674737328758622568468) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 98530627489893313900199942) (lf 199018786078794) (lf 116560716202068)) (node (node (lf 11208532131) (lf 891820490707484740) (lf 11208532131) (lf 11208532131)) (lf 130306155323533) (lf 2023639) (lf 125357211992164)) (node (lf 11879702695) (lf 117112149942421) (lf 3408231) (lf 1053962172457893978)))) (node (node (node (node (lf 1597575) (lf 9150548940839411433544) (lf 1597575) (lf 1597575)) (lf 1080961229026328720) (lf 5839167561) (lf 3219847)) (node (node (lf 1695903) (lf 7305658325498614562824) (lf 1695903) (lf 1695903)) (lf 106115624272048) (lf 15772442787) (lf 1080987064931844192)) (node (node (lf 101165137297544) (lf 828750302701420570) (lf 101165137297544) (lf 101165137297544)) (lf 44535120453641) (lf 16175128783) (lf 900822192269885494)) (node (lf 1026915284114751620) (lf 1695943) (lf 3178761) (lf 981902378993926230))) (node (node (node (lf 13221568645) (lf 9150611997831264501844) (lf 13221568645) (lf 13221568645)) (lf 12349489316) (lf 999920078253867162) (lf 102266796335158)) (node (node (lf 11879587985) (lf 7674737322161552801800) (lf 11879587985) (lf 11879587985)) (lf 55530505183301) (lf 1892455) (lf 136352327729192)) (node (node (lf 2214764557) (lf 1044926384021225508) (lf 2214764557) (lf 2214764557)) (lf 1044949476249747592) (lf 132507057856721) (lf 8043681236124437119030)) (node (lf 1342097980609806346) (lf 132505178579089) (lf 3195173) (lf 1026930679088971848))) (node (node (node (lf 9740061023700435124228) (lf 9150612004428334268512) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16711622839) (lf 15101321431) (lf 136351925198968)) (node (node (lf 7748434236364146507923) (lf 7674737324360576057356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125908377247941) (lf 132506789404901) (lf 1117010363385823272)) (node (node (lf 14966579355) (lf 1044949473899970598) (lf 14966579355) (lf 14966579355)) (lf 44535388921925) (lf 2023543) (lf 8486484158687564480566)) (node (lf 130303739076749) (lf 14698586323) (lf 3473749) (lf 1053958873923010644))) (node (node (node (lf 918813498284261508) (lf 6124994647185017716744) (lf 918813498284261508) (lf 918813498284261508)) (lf 106115691405487) (lf 123709958095008) (lf 963880280480464968)) (node (node (lf 14429642899) (lf 7305631311597431685142) (lf 14429642899) (lf 14429642899)) (lf 127007083520195) (lf 15772442827) (lf 136351925502072)) (node (node (lf 11476983971) (lf 936857586492899398) (lf 11476983971) (lf 11476983971)) (lf 8117504253868195217548) (lf 16577650871) (lf 136352328269944)) (node (lf 12819226795) (lf 117112082825364) (lf 3391851) (lf 1053965470992777312))))) (node (node (node (node (node (lf 155659) (lf 1117019164310962278) (lf 155659) (lf 155659)) (lf 1450033) (lf 6376054807) (lf 3441009)) (node (node (lf 1187975) (lf 7305604282303086018568) (lf 1187975) (lf 1187975)) (lf 12953575583) (lf 6913040483) (lf 1117009264881107028)) (node (node (lf 12416376981) (lf 7305703369191469744150) (lf 12416376981) (lf 12416376981)) (lf 127008023109831) (lf 15906726093) (lf 123158188621920)) (node (node (lf 8338730055520019054755) (lf 1044943977952362558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5436465227) (lf 136905708339384) (lf 1008916280176803912))) (node (node (node (lf 1597587) (lf 9150548943038434689100) (lf 1597587) (lf 1597587)) (lf 1532083) (lf 6510256201) (lf 117656804573224)) (node (node (lf 2214731785) (lf 1044931879700398088) (lf 2214731785) (lf 2214731785)) (lf 13624713411) (lf 1603336999258325028) (lf 12483657768)) (node (node (lf 120409073901723) (lf 1044943975536443418) (lf 120409073901723) (lf 120409073901723)) (lf 5436416009) (lf 1925295) (lf 918839889314283574)) (node (lf 127005875364007) (lf 62128917192781) (lf 3162383) (lf 1035951072080609376))) (node (node (node (lf 13221666949) (lf 8486484176279750525014) (lf 13221666949) (lf 13221666949)) (lf 34638307581975) (lf 14832853205) (lf 1035927979182309430)) (node (node (lf 1543675923) (lf 1044957168468213768) (lf 1543675923) (lf 1543675923)) (lf 117111478853827) (lf 128108608643271) (lf 1117002666804314152)) (node (node (lf 2080595991) (lf 7674737337554715590692) (lf 2080595991) (lf 2080595991)) (lf 120410416455883) (lf 974931) (lf 8265096208204882935862)) (node (lf 129205167055019) (lf 8855446076609906966728) (lf 3309873) (lf 954875284074168396))) (node (node (node (lf 221195) (lf 9150639028225121796196) (lf 221195) (lf 221195)) (lf 2039993) (lf 14967038159) (lf 116561118552148)) (node (node (lf 14295408787) (lf 7305658332095684329492) (lf 14295408787) (lf 14295408787)) (lf 7822338331541218279556) (lf 132506789388489) (lf 1117019159478976552)) (node (node (lf 12953329809) (lf 936849889374634032) (lf 12953329809) (lf 12953329809)) (lf 130306155323595) (lf 7986798647) (lf 9150620988537844842550)) (node (lf 1062946280693858444) (lf 14430134419) (lf 3514795) (lf 1026938375670366294)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896161336625625464904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 132504104607919) (lf 1108007568553951430) (lf 3252619)) (node (node (lf 1302667) (lf 1044923083607244808) (lf 1302667) (lf 1302667)) (lf 12819292335) (lf 15772459235) (lf 1035945571099918422)) (node (node (lf 10805747849) (lf 127555698081814) (lf 10805747849) (lf 10805747849)) (lf 8486466157489772093574) (lf 16175177901) (lf 136352328155256)) (node (node (lf 11611185315) (lf 1044946177378304068) (lf 11611185315) (lf 11611185315)) (lf 14027448523) (lf 2023615) (lf 1117002671233892424))) (node (node (node (lf 2483101701) (lf 8043744303011894837332) (lf 2483101701) (lf 2483101701)) (lf 12282388643) (lf 1558297154224275530) (lf 136348502523944)) (node (node (lf 9731940489) (lf 127555697967112) (lf 9731940489) (lf 9731940489)) (lf 14161600707) (lf 130307766132901) (lf 116560715481128)) (node (node (lf 981886983952621706) (lf 936849888300892192) (lf 981886983952621706) (lf 981886983952621706)) (lf 128106595147913) (lf 1974385) (lf 1008911881861857334)) (node (lf 1035927981531652230) (lf 123709085573321) (lf 3195157) (lf 1117019163908309094))) (node (node (node (lf 188423) (lf 9150611998930776129622) (lf 188423) (lf 188423)) (lf 7010591510958326464662) (lf 14832804045) (lf 109963646165064)) (node (node (lf 12013707411) (lf 828747003226963980) (lf 12013707411) (lf 12013707411)) (lf 125908377182403) (lf 135805324288199) (lf 1080976068271767592)) (node (node (lf 6375596055) (lf 891813892429758502) (lf 6375596055) (lf 6375596055)) (lf 120410416439491) (lf 2023651) (lf 9150539923744552026166)) (node (lf 8633913991695749628042) (lf 8855446076609906933904) (lf 3227975) (lf 1053954475876499532))) (node (node (node (lf 1269899) (lf 7305541231908302716936) (lf 1269899) (lf 1269899)) (lf 105015911211163) (lf 6510338129) (lf 119859653468250)) (node (node (lf 14295408773) (lf 891813891221798932) (lf 14295408773) (lf 14295408773)) (lf 8412670172896167501956) (lf 1117020816129425608) (lf 105565331488822)) (node (node (lf 1008911880453079184) (lf 8191246178216592326704) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 130306155323589) (lf 16712130775) (lf 117660630597718)) (node (lf 4228259887) (lf 1744981) (lf 3457381) (lf 1008926176184107098)))) (node (node (node (node (lf 1335429) (lf 9150539933640156676168) (lf 1335429) (lf 1335429)) (lf 132504104607889) (lf 1108007568553853078) (lf 3449251)) (node (node (lf 1433735) (lf 1044925282630533128) (lf 1433735) (lf 1433735)) (lf 106115691323553) (lf 15504007363) (lf 1026943869403299936)) (node (node (lf 828750302433935496) (lf 7674737329858134196246) (lf 828750302433935496) (lf 828750302433935496)) (lf 4899528773) (lf 8855504637150434525356) (lf 1008923975818674262)) (node (node (lf 15369347237) (lf 1044949476047454278) (lf 15369347237) (lf 15369347237)) (lf 13893198023) (lf 3195139) (lf 1035944475010842708))) (node (node (node (lf 9463472261) (lf 9150566961834990714964) (lf 9463472261) (lf 9463472261)) (lf 12416606373) (lf 122610245066907) (lf 116559776374868)) (node (node (lf 10805715081) (lf 8191237149027105013768) (lf 10805715081) (lf 10805715081)) (lf 8338874188302428700867) (lf 1044961022799544484) (lf 117660629778472)) (node (node (lf 1812111373) (lf 1044943975939096608) (lf 1812111373) (lf 1812111373)) (lf 1044949476249747652) (lf 16175145169) (lf 1080969475899916342)) (node (lf 26940786647049) (lf 114912724066449) (lf 3277079) (lf 963880284305670216))) (node (node (node (lf 1237127) (lf 9150593986731289870426) (lf 1237127) (lf 1237127)) (lf 9076653869361651826838) (lf 123710025195735) (lf 119859250815066)) (node (node (lf 14161207443) (lf 936849886958714892) (lf 14161207443) (lf 14161207443)) (lf 125908377215173) (lf 16577781927) (lf 1026937269984591912)) (node (node (lf 14966595743) (lf 1044942876830105638) (lf 14966595743) (lf 14966595743)) (lf 8634058124478226456714) (lf 1859763) (lf 8486466144289054965814)) (node (lf 130303739125925) (lf 6107603027) (lf 3457357) (lf 1008922877649223764))) (node (node (node (lf 95117487743109) (lf 7674512142180183867400) (lf 95117487743109) (lf 95117487743109)) (lf 104466155389082) (lf 123710025113761) (lf 125357211607140)) (node (node (lf 10256777044239291965446) (lf 8191246162823429537812) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 98531217821735768226848774) (lf 199018786078762) (lf 125356809224292)) (node (node (lf 11476967587) (lf 909834889216999492) (lf 11476967587) (lf 11476967587)) (lf 121509793800333) (lf 2023607) (lf 126456723619942)) (node (lf 12819243183) (lf 121510330671253) (lf 3424615) (lf 1117012567241195610)))) (node (node (node (node (lf 1204363) (lf 8412724213885960978504) (lf 1204363) (lf 1204363)) (lf 1080969475564880016) (lf 8120885333) (lf 3416479)) (node (node (lf 1695919) (lf 1044926382142177288) (lf 1695919) (lf 1695919)) (lf 106115624272032) (lf 8634112179769926238370) (lf 1117015861950873696)) (node (node (lf 101165808402568) (lf 1044928582373425178) (lf 101165808402568) (lf 101165808402568)) (lf 4899528713) (lf 1974479) (lf 954865387798429750)) (node (lf 56628540153895) (lf 1827023) (lf 3211529) (lf 1008923976758198358))) (node (node (node (lf 10000375941) (lf 9150621005030519259220) (lf 10000375941) (lf 10000375941)) (lf 12349489300) (lf 999920078253801626) (lf 963870384875814966)) (node (node (lf 14027071633) (lf 8191246156226359771144) (lf 14027071633) (lf 14027071633)) (lf 55531042054213) (lf 1612353544697692230) (lf 918844280247222312)) (node (node (lf 172045) (lf 828759099465662500) (lf 172045) (lf 172045)) (lf 1044949476249731208) (lf 132507057856689) (lf 8265042165009354391606)) (node (lf 102816082665643) (lf 132506252353737) (lf 3162407) (lf 1035937878343729224))) (node (node (node (lf 9740205138888510980100) (lf 9150621011627589025888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12953526455) (lf 15101321423) (lf 136351925231736)) (node (node (lf 1220629) (lf 1044943974596919308) (lf 1220629) (lf 1220629)) (lf 117111747289221) (lf 128108608659657) (lf 1117012562409111592)) (node (node (lf 12819095703) (lf 1044957170481479718) (lf 12819095703) (lf 12819095703)) (lf 42336231399437) (lf 8121147495) (lf 8486511180285328752694)) (node (lf 792728653582860428) (lf 14295916739) (lf 3359067) (lf 1080980471687282772))) (node (node (node (lf 918828891447050372) (lf 7231799291609604079624) (lf 918828891447050372) (lf 918828891447050372)) (lf 106115691405471) (lf 1013431976714698912) (lf 1008916276754251848)) (node (node (lf 14429905047) (lf 8191075027137100775446) (lf 14429905047) (lf 14429905047)) (lf 118211393167559) (lf 15772442795) (lf 109964049088584)) (node (node (lf 12013854883) (lf 127556637884486) (lf 12013854883) (lf 12013854883)) (lf 8707800064226900869260) (lf 2039929) (lf 918844287629230152)) (node (lf 1433771) (lf 990909030104334484) (lf 3441003) (lf 1117015865776078944))))) (node (node (node (node (node (lf 548875) (lf 1117021363334217834) (lf 548875) (lf 548875)) (lf 11216124826914795094032) (lf 5839052823) (lf 3457393)) (node (node (lf 1302673) (lf 7231844327605877866504) (lf 1302673) (lf 1302673)) (lf 12819325111) (lf 7181475939) (lf 981902375571374166)) (node (node (lf 10805764233) (lf 1044931880639922198) (lf 10805764233) (lf 10805764233)) (lf 7896134315035445444742) (lf 15906726061) (lf 125357211877476)) (node (node (lf 1351717) (lf 7674737355146901635140) (lf 1351717) (lf 1351717)) (lf 5436465223) (lf 1941725) (lf 1026930678686318664))) (node (node (node (lf 1597603) (lf 9150593979034708475980) (lf 1597603) (lf 1597603)) (lf 1466531) (lf 8120967253) (lf 123154362794024)) (node (node (lf 3288473609) (lf 882806691161735176) (lf 3288473609) (lf 3288473609)) (lf 14161584323) (lf 195719848296484) (lf 12886310952)) (node (node (lf 120409073868947) (lf 7305658338692754096160) (lf 120409073868947) (lf 120409073868947)) (lf 128106595147973) (lf 1892559) (lf 954868686333313078)) (node (lf 819750800901554310) (lf 62128917192777) (lf 3244303) (lf 1080987068354396256))) (node (node (node (lf 13221798021) (lf 9150566962934502342742) (lf 13221798021) (lf 13221798021)) (lf 11437512784544503578662) (lf 14832853197) (lf 1080963975456096310)) (node (node (lf 1812111379) (lf 828743704692031500) (lf 1812111379) (lf 1812111379)) (lf 125907571876035) (lf 16577798375) (lf 954875276826345512)) (node (node (lf 4228112411) (lf 828759099599880230) (lf 4228112411) (lf 4228112411)) (lf 120410282221763) (lf 811091) (lf 8412670160794827784246)) (node (lf 129205167022243) (lf 8265082710607389065360) (lf 3359031) (lf 963882483328925772))) (node (node (node (lf 352267) (lf 9150666049822886068324) (lf 352267) (lf 352267)) (lf 16711688377) (lf 14967038111) (lf 116561118584916)) (node (node (lf 1220741) (lf 1044926382947483668) (lf 1220741) (lf 1220741)) (lf 8412634141899923931268) (lf 9150666052579048063176) (lf 1117021358502264872)) (node (node (lf 15100813457) (lf 127555698294832) (lf 15100813457) (lf 15100813457)) (lf 130305886871749) (lf 7986667575) (lf 109964049203272)) (node (lf 1433647) (lf 14698569923) (lf 3375461) (lf 1035945574925123670)))) (node (node (node (node (lf 1106053) (lf 8043735289215570313288) (lf 1106053) (lf 1106053)) (lf 106114751766673) (lf 999917328870719638) (lf 3375481)) (node (node (lf 1433739) (lf 828752500516749320) (lf 1433739) (lf 1433739)) (lf 12819292319) (lf 15369789635) (lf 1080981567373705302)) (node (node (lf 12416458901) (lf 7305793441184017317910) (lf 12416458901) (lf 12416458901)) (lf 8486466157489704943750) (lf 15906676941) (lf 963886880033259604)) (node (node (lf 125905692565667) (lf 1044949475913236548) (lf 125905692565667) (lf 125905692565667)) (lf 14027448519) (lf 16577716415) (lf 1117004870257147980))) (node (node (node (lf 1409392645) (lf 8265105231896812109908) (lf 1409392645) (lf 1409392645)) (lf 12282388627) (lf 1558297154224275482) (lf 136348770959400)) (node (node (lf 10805715085) (lf 7305793433487435923464) (lf 10805715085) (lf 10805715085)) (lf 15235342531) (lf 128108474179749) (lf 123157785346088)) (node (node (lf 981886983751221386) (lf 127555698163744) (lf 981886983751221386) (lf 981886983751221386)) (lf 114912455598217) (lf 24696987728) (lf 1026926280371372086)) (node (lf 26940786663461) (lf 132506252353743) (lf 3326229) (lf 1117021362931564650))) (node (node (node (lf 319495) (lf 9150621006130030886998) (lf 319495) (lf 319495)) (lf 9076653869361651925158) (lf 1008927827197329612) (lf 112162669420620)) (node (node (lf 14161191059) (lf 828750301761896460) (lf 14161191059) (lf 14161191059)) (lf 117111747322053) (lf 15504007367) (lf 1117004865827602472)) (node (node (lf 10805829787) (lf 936849888703545382) (lf 10805829787) (lf 10805829787)) (lf 129207314768067) (lf 2023635) (lf 8043744286519220420662)) (node (lf 97318390292645) (lf 8855446076609772716176) (lf 3260743) (lf 1117004870659801164))) (node (node (node (lf 1400971) (lf 1044912088490803208) (lf 1400971) (lf 1400971)) (lf 102816351084699) (lf 6510338081) (lf 123158188318816)) (node (node (lf 1237015) (lf 936849887495585812) (lf 1237015) (lf 1237015)) (lf 1630279) (lf 1117024664621465800) (lf 12886425772)) (node (node (lf 2617548835) (lf 1044943977012838448) (lf 2617548835) (lf 2617548835)) (lf 114912724033677) (lf 16712130743) (lf 119859653853274)) (node (lf 3154468903) (lf 5704818709) (lf 3506533) (lf 1026940574693621850)))) (node (node (node (node (lf 1597573) (lf 8043744296414825070664) (lf 1597573) (lf 1597573)) (lf 864788446912544912) (lf 9076798001593970114710) (lf 3473785)) (node (node (lf 1695879) (lf 828753600028393480) (lf 1695879) (lf 1695879)) (lf 106115288670369) (lf 15504007331) (lf 1035951068658057312)) (node (node (lf 87970997764232) (lf 1044943975268007958) (lf 87970997764232) (lf 87970997764232)) (lf 40136939708425) (lf 1974507) (lf 1008926174841929818)) (node (node (lf 125905692565637) (lf 1044957172628963398) (lf 125905692565637) (lf 125905692565637)) (lf 1695947) (lf 3318163) (lf 1080980471284629588))) (node (node (node (lf 10000343173) (lf 8412724220483030745172) (lf 10000343173) (lf 10000343173)) (lf 12013838485) (lf 120410684874907) (lf 117659288002646)) (node (node (lf 11879456905) (lf 1044942874816839688) (lf 11879456905) (lf 11879456905)) (lf 1613893) (lf 1062975421309026468) (lf 119859653066792)) (node (node (lf 221205) (lf 828753601907441700) (lf 221205) (lf 221205)) (lf 936859236700815496) (lf 16175145137) (lf 1116998272918945846)) (node (lf 1333091880732508196) (lf 132506252353741) (lf 3293463) (lf 981894682815184968))) (node (node (node (lf 1368199) (lf 9150612001129799385178) (lf 1368199) (lf 1368199)) (lf 12953526455) (lf 123710025195727) (lf 125356808953956)) (node (node (lf 12013756563) (lf 127555697999884) (lf 12013756563) (lf 12013756563)) (lf 117111478853765) (lf 15503777959) (lf 1117009263874179112)) (node (node (lf 10671579287) (lf 7674737338654227218470) (lf 10671579287) (lf 10671579287)) (lf 8634058124478159274122) (lf 1728691) (lf 9150548930943806783542)) (node (lf 97318390243469) (lf 6107619411) (lf 3490125) (lf 1026937276158738516))) (node (node (node (lf 112711552868493) (lf 8191020976244990836744) (lf 112711552868493) (lf 112711552868493)) (lf 102816283967642) (lf 123709890896033) (lf 128655746490474)) (node (node (lf 10671546515) (lf 1044943975133790228) (lf 10671546515) (lf 10671546515)) (lf 113812943986883) (lf 1630361895557480490) (lf 126456320852070)) (node (node (lf 12013838499) (lf 936856486981271620) (lf 12013838499) (lf 12013838499)) (lf 130305886822541) (lf 16577781975) (lf 128655746875498)) (node (lf 1450159) (lf 120960574963908) (lf 3457383) (lf 1026943873228505184)))) (node (node (node (node (lf 1335435) (lf 9150593976835685220424) (lf 1335435) (lf 1335435)) (lf 1080969475564863632) (lf 6510272585) (lf 3383707)) (node (node (lf 7600842271574581133446) (lf 828759097586614280) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 106115221553312) (lf 1876069) (lf 1035953267949748324)) (node (node (lf 101165808386184) (lf 936849887898239002) (lf 101165808386184) (lf 101165808386184)) (lf 5436416069) (lf 1974447) (lf 1008908583326974006)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 3293449) (lf 1117010367815286870))) (node (node (node (lf 11074117765) (lf 9150639019429028773972) (lf 11074117765) (lf 11074117765)) (lf 11946721428) (lf 990912328639266970) (lf 981884783653765174)) (node (node (lf 14027202705) (lf 1044943974328483848) (lf 14027202705) (lf 14027202705)) (lf 55531042086981) (lf 1612353544697692198) (lf 954873077803057192)) (node (node (lf 2214846491) (lf 7305703376888051138596) (lf 2214846491) (lf 2214846491)) (lf 1663051) (lf 132507057660081) (lf 9150485880549023481910)) (node (lf 102815948431523) (lf 123709085524113) (lf 3309863) (lf 1053952276853243976))) (node (node (node (lf 13490069641) (lf 9150639026026098540640) (lf 13490069641) (lf 13490069641)) (lf 16711622839) (lf 15101321375) (lf 109964048785480)) (node (node (lf 1243039678052057092) (lf 7305586274501646270484) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 125907840311429) (lf 136905372803303) (lf 1080987063388209192)) (node (node (lf 14966841503) (lf 936849888971980842) (lf 14966841503) (lf 14966841503)) (lf 1495239061920104516) (lf 8121147479) (lf 8855446061760190873654)) (node (lf 1062946280693907620) (lf 14295916691) (lf 3391835) (lf 1117009268706312276))) (node (node (node (lf 647215) (lf 7305586267904576503816) (lf 647215) (lf 647215)) (lf 12953575611) (lf 123709957996704) (lf 1117004867103031372)) (node (node (lf 7896026205551422750854) (lf 7305649325995941199894) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 127008023060679) (lf 1062978719843958954) (lf 112163072344140)) (node (node (lf 15235080355) (lf 936859785516154954) (lf 15235080355) (lf 15235080355)) (lf 8707854109071898132620) (lf 25233924214) (lf 954873084648259656)) (node (lf 12819226791) (lf 120960574849172) (lf 3457387) (lf 1035953271506518116))))))
set_option maxRecDepth 524288 in
private def p16552 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2a062bc855894ef055c06880fe843f0e5453b4219843e022410c41f582d211240fa4a7f890a128a53ec4490b1129ee1f0843a94f30f6c1fb4a7785560c220fac48108f60a7c0fa829c94eb17942fe42ed8a12150a171c2e3002e0bb2539c555096d160e130858294e311141ed83f894df065411f4a6d89ca12c2535c225047d29a6130824094cf15ec1284a6585aa298e1ec83fa94c30b541ff4a5f877a120252ec553096612c402382a705c9296e1ec83f894b30b6c25b4a57838609da1a5c447069610e252ac4910051294e248848f005129462218588949f112c30c42138416084a526c51f013d292e101852a94930e4c23c45d58baa1782523c22504e1272e0fe81750395184e30985fc937b111c21f4041808201ea1aec35506ae0a944e540a3817a26f2018c0a306ba00c40314969863a0c8c4b44a45806a01ea521c06d08ba116404f8a41803204aa51fc15701a204a221ac435134928f606b8225025128ee0a5824501e128e61f0844308aa10e250cc14f0251282e0cd8227047904b62818a1881b304a409680d90871126e24d8a0a89a7133c2698558893b12742ac4a3788b611e2157c2af055a156251ac38f061128ce111823a814b02fc0524a3180aa057404f4a2f8ae6116c2c94a2d8a0a13fa515c48d096128a60fb85370435054602a81508a7f14fc2c44a2781760f1c1e4853f137528964dd83c69447003c03d4a21889a16222f1c27d013d07d60fa815f0bc5273e0af89ce943f0f644f64a1d819203fa506c15d00aa283250dc2a905d1273e10189ce9433123427f4a178a5a13aa50ac44d07f1095650980af04a9284e29d858894230dc403d4a0f85460b92504c9d10335270e1128276937b11d40b6461f871e0c3a30ec3bd0a85186e1d985428c3314142c44615895e0ba2304c2a305d11686225816c85530aa415385588523080c1484255879a28241e4424d849a154412a406380c616822a5c04f0a9517fe07389bc8bf302ec4e14009828200222dac3250b69016e025805a80bb012c02e407380c601ca179c05105e50bd602882f48343013c0d040f3809a03ca07ac04d01e903c602680f08beb0e941af45eb8c2a17d22f2c6150bd5174e30e85d28b4b18642d245d78bca175a2fbc6090bfd17c630485f68bab18242ea45ed8c1217b22e5c61f0bf1172630f85f08b7717242e5400d8c3600322cac61b0b7500362ca800c93ff015c4ff456d8ada160a1e7c06f079d0d46038835080fb01ac03e41a780ae069a1a9c07106a506ae02b81aa8353015c0d441ad80ae06b20e6c06f0399072603781c8839701bc0e5430980b20c2207fc05501fd01ee035807a80f301ac03c406180a601824d2c06d134904ae036812a825301b4094412f80da04ba185c05906150c3602c830c860f016418349c180722702506c20313f9282e24c802893f7029c4fd4a0986e626ea503c50f0b110c3e02c830e940b141c0f04a03804a0baa0a8c151013d27d617f84128c17014c01c80608bc702fc2e2c391013d16862d0807286ab01c41aa42138426027a040c0810b8a03ca1abc07106ad000612280008b6f16dc1ab45bf893e066a2dbc01b013d16ae16584b68b4b1694040454b8b5606820cfc61d0c16152a052c5410439002605281b303d60002001c25904a1000602580010bc616fc0cf8009000627d2000c04b0b3e16dc00049f98a6e26fa2e8c5c90ba116862d08080885f0f5c229842e93df015c4f741bb80ce06ea0ebc06b0162075c4fc4a01830e08fa4ffc1f3034d27be0f989ee8bbf18742ef46138c2a184a2ecc61d0bb127de14f80af13ed27f61c9809e8c1b02b430649f3810e02344f949fb809e06cc015805a8b47186c2d149f9807e01e22d0c5a50c321682306c06b006a01e22d3c5a70101173630685cc8003016c00080f08b5316a404045b38c1a16ca2e2c5b30c1a169a2d4c5a9099a03c22cbc5970b8927de03589f28b6318642d845bd8c3216f2096c06d025927d6078805b0b6218642cd45ad8c3616b22fdc61d0bf516ae2df80810b2e16aa4f9c03d00f127c602b81ff13df05cc0d3460780ae07fc0b981a88b331664303432f80760cba4f6c2cf02ff11341fb417d82fa05fc2ac49eb81fa094a4f4c2230479279e4e8802893cb05d401f819a8b8f187c2e349e184c227824f1c22513c303ac11e49df888e16224eec0bd053d177630f85dc93b702ec10b420d842a083404f49d98046009424e43cf830607f40e543c5878a022c1e749d784e609dc037817503f6072a20ac2ab08291806038839505560d5a2dac319117d133630085b4898b1314266855893ab089411d49d38122025c01449d182ee05e42ac49cf873a027a4e6c0cf07d516162a68553082115ae2b585849397112c1c149c98a2616224e3c5690b0527161c883cc9387087404c816c9383014c05b8060937f02ec14b821c937b03840c68028882b01c41ca8350881f10542a7840e937711dc2c449b988e616224dbc071054a26da197c05301720cbc03049b786c60e341a849b587c60f942ab823b136706640c88028936315fc25189af8c2217a630e85e8935b144c4d5c44b0b1126a61a08430934f0eb41df809e934b036409549a38aa6153c26c8201034d26861ee83df0051267e22983d7085926764ce842108461ee24cec7b508561f8a0dbc19d036d266e1d183a7104d) (q (ReplayFast.packedGroup 6 0x9142c88982912702141888097079223d429a8069029611cc1b685889123108c20d8684910f08140d9893882970c4404b808500b20c8c1928989132e264c5758ade8003052c000406991ea14d4188805900a601a41b2888711760c7c43588ae910f0d94029831106320c54459886b90d6043c240486b8036003c1fa862188960b921b2c05900a622a418c88aa80d314d447a88b500aa014c23a811d11ea14d445a8069010a0c4404b83c906ca0c44042809707922b644dc436586ca152e02c805306e722fc18a88b686cb11cc50940a18a1a1622034c8f50a6a22d44608239076e11d423980691372014c02c889300ae226c04a80850a26086c45181af0c4101a61888095010a015c02a8053062a226443e8887112222dc0b781410b120d94287851306e622c4275821b10d601a41c484bb114202840d7854a918314d41b688f5137222d6188805900a622f418c8315118222d44628aeb8036003c1b583f505c923160298059117a0c5445a88c5063223041888097010a2b7e509858906da0f2256ec095010a08721b2c097010a14ec1b283c895ab006c00782e90a1e0b92503c3c90a1e13c24abc01b001e0ba450382e4928b2b742b789450d3923d656e856f0d3a23d44a2c4290d0523d6075853491e7016402b8ad512ad23a6192894490eb0c944ca45358a6a0164029887310ea21de19288f290eb014c02c853511ea015443a8475022d21d656e853515be014c02c887300ae23941888097010a0f342a085cd11d114d618e85348b9b06cc313453580a621e402988770b9a0c4429a85a68b9b0154029811708ea169e18c8874800b173c2e684cd0b4e00140794ae9891612ca573c5530a9a104a452c8a511392b9627884ef091612da571c095010a14f4278851104352b8650983cc95bf016447b4a5b889a296a56ec56f0856109420f868515ae1a4256dc31d12f9185600d800f0c292b6600d800f0a1614241734a418126290256bc57315a51a3e22285888c7b084414f44df8d1e137c31e49498a2216222c0c5690b0115be13289c684b715bc12d8acc9273016402b8053113624e40da894895ab016402b805306320c9444d467b95aa1064212867a95ab19f420d868a95a7016402a83d908251a363208697033a189a30cc44d0c3118f6346863d033a1892495c097010a0f3428583c6914b06bc452488d9256223249ec1b3036224f2568c511032a2b3e539823a959b015c02a822304a52b2e02c80571593122c26c496380b2014c45481b312c514d604b80850a69093602b805505020932311c4230842188c1de86268a9707ac2a54ac7802e006c010802713420fea560c9d306112aee1cd8308925724ac0d98928940705f40d3497587c60ace15985588dab02b403043b982d60ee423e46a3817a11ea350ca3f082117de559864b02022aea2f0c5f70bc11a7e02a805302d2045a32ec6110bd2128230fc3390c3e0cf232cc3f907fe0f741734657857a195624384a08ca709644f446478aea0a042c9464585761282321c48b158118be11480e5047d18ae24484f28c530b1c16c80288947004c501401f84c2271c3188ab9003e2a9c274401f811e007c0d386311572098425186470c56193c35044a38c622ae4038806b00de18bc3218645025a141c27f862903c2078c2418205030e14c432484a28c8b0244047852a8c8719143188ab90122023c321857f0c2217a4295807100d601bc096850709fe1a7c0f18483030e128a321c08f003e069c3188ab904c20244327852b00e201ac037812d0a0e190c0f081e3040a061c2988a7f0c931794302462f811e007c0d382610d461924317864f833a254231dc6310c76098436a80eb0c9e2af432e464f954e195c329807100d60084008806f00da2b1c0c381e30476161c28985070aae10fc32782eb0cb2195415f834112e92b1e2b08ac7090626c236ac26100d601b436a4ac780e201bc2b08a8f13620afc243864f0cb2144c27f4ac5856e0fea561c16905392b0626e84b0957f12cc2aa823a8a6b14d41e64abd84c2271a08cc16902312aee1ec845b0ae610424cfc169053d238e1a0899e91c3121c27a48c791c6238409988c6954f01ac0378511154d2ae6035806f04222aaa55bc58703c12ad62b0857e93eb15dc4fa4ab188862ac2559c44914b519162b0855d0c892ac6038806d08b210f2557c3410859130e2618558955b141c2c44aab8a1a0782554c06f00d60784041821c954f06540f14a8d951a15fa552c6110afd2a8e080829c9543121c25146c793820a7a325c45b08f50dfe1e6837e849318ec046801d01fe1b1c2b6865d0ac203bc32582790c6215fc30785c704921524110823b030e06544d88656953f023c041821a8c971b1c325806b00da0a7408086d58daa231c09b88cc8dab04f409c88e08d8f0984325421783f205ec0d441f381761b1c0b989ff0af207cc10b8295044608f408082508d8f07cc54e41838daa1b1c15d86be830306040c18558953b05cc0d44a9b817e0f2a1c5c0690716169254cc46f08e2230254bc409055a0c3a54ac153013d0d9e22583670b11055605d8155013d2a4e1cd830c952307c40e7817503912a3e25389af935e15fa544c05515112a1e543809f00da09da309c61309e92a362988a8b8b32185a544c059081d2a1e03781fb013d02060268080950b011c0144a83892a) (ReplayFast.packedGroup 6 0x19a2051c0090002101c03180dd06da028c23a869f151219a2051c311012e02141e380730d1610ac04ac2650d2101ce52d894480c7002406e805b80aa014c08d404981561622000c00900aa0004029802d81ba046a000c26700c6002406e8311012e021402c80550036003c04a8001005a2414192896b12de09541e382e505ce11d455984af12da0d9c2a5402d86220004133800900c600ac02c801b001e029c02d80c5009201cc01688f3036607ac4fd859b0b3a167c2de85ad0b2a165c0a188e902de068425d80a305d2127c0c540a381460b6c50b820681470214511407380b20c4404b808506ee21d42028a248093016c06280a701ba0c44049805900ae01240398875031225644c881eb13f6166c2d88a3b130a0a4c051814d132d062600d800f06c626dc53882e480e7016c06280a7012a00ac1888059052e23cc0d989fb0b3a168c2d68595028623a4039832511b501ce0b7801b001e01cc1ac8189093e0b9a14bc0dd012e021400d800f04aa0f1c1e482e505ce2acc27184af06ce1894311862c84ab091404b808506d626ec570414d829a0e2a0a1c61507da037a02dc0a700560164188805700aa24040d98325122a016c48b859d0b3e168c2cb802d1192050c1ac80728287015402c8057120207ac04b8085079214b4103402d812e02140078a1104a90006031805908e6099c031800900b2100c06e8311012e0214000847708ea0ffc54481430a760f24289802d0cd2106c31a402d84c600b20a1c9bb00030254188892b02860a4c02c805700aa25a40538323121e254c4c181b303d600020a1c311012e02144dd8385078d025614b809502861012237c98b06422652202c31100b221d41228472852f01641888097052e10145138874880b02544fc4403864a0c8c4c34297852e0e162c48093010a16821bbc87506de11ca1b3c88700b224e40d8893e84cf0db4004406380b2014c00488a900c6099a006c06702e20032133c05300b20c4404980850036003c1b383ed084a0fbc21488af05ca0db44ab844b02da099c34e436d80a60154201436780a6016406e836706da21b4042800f00f601e4289858900b2014c1b8837511760c7c457436d80a60164520813511090d9e02c805514e21a0420784550ade1a0c215868480c70024029805900aa21fc454831106ca0db445d85b5080a0c7c45e88af0156120402b805900a6226c02a887f012a024c04285890286228c0f58063028a290c44240ab8036003c224862080c7014c02c88bb01ba0254024800f090216240a18ad50956228c32c80ab06b20d9c1bb88b910da0e1401780628807037408b436d80120d9406e836d00a6015408b436d80a6016402a887f08ea101445e4365883e108c0a5c56f0d39050e29e89be805b025c042853b140d00261888097010a006c007802d028600240a5836b05ca11241e3414b80b2014c0a588a9064625ca0a5c31d062a229a004c02d00121144544814b08920994448868108521a420a5c02d0622050c04b8085078e1134004845115120994188867b11221a020a1c02d0012114454483650b4e01a4087814302960c4402c80550cf60c8c1928987122a0fd42028680828711440348a890622014c33d831d0632100c18a868107ea22ca034c10f08fd00b60048069005a0d942d3814306da114454480530632100c23c868b021e14d21b6c05900a611445448055117621fc236840508f21a2a0a1c4511512016402a831d11e60c9448a896b080a21aa016c4df063a137c188805900ae00b4191836d12a500b6004806909be18dc2378311012e021402c80550092173446f89050646029c0d981eb121e245c1228a13047226ec1e488ff11f60d8c01681431226016c1c5859a8b9b01a426f831100b217341b689688b9b137c0d9800908a22a242a5446f88a22a2402c831d0b9a1a2c438846f11ee043c49a45cd863a016402b8055080a107c48285cd120121c602c80570d16097c23788e5021e249a31bc4df00d218da435c1b30c4918de02c800908a22a2402b8055063a24244a689630a97101431244df80120c4426f836d0a95137e509845115120c4404b808500b2015402983c90c6e21fc20284de8c6f02141888097079211442018a8909bf1624289863684bf0c4404b8085079a1a2c296842b0d22097c26f40698622016402980690b4e21ac439831506da21c2435c069063a169c04a805900aa014c47688f7022e0a5c05245a780b2169c18e88768b4f016402985a710e514d6237888a80d30c4404b808500b20154029806906ca21ac45483150a7e229c29a83cc90d70d941888097010a016402a805315b615041e6831d064625cc29ac245137604721b2c05906ca0c74192897a80d301a400444738646262a034c451062201642c4810f08f624ac0348add15b214f42398875029511ce18e854a80d30c44495805308e60c641338ae300d111ce188892b00b2052c43a826715c5052e2288a8900b201540298889153221fc202868a80d30c74461400980d20c7429a88f500d20c4402c800906460c944c3886b12f50026034832311ea14d40a5847306220164004898b06db1624122c097010a0db456c83c8801301a447a8535029611cc5098069064623d429a814b08ea11cc1888097012a021402c83c9112624c400489691392086a004c05900aa243c02b89530012))) (q (q (ReplayFast.packedGroup 6 0x127e289849e8bef143c52c45a9888623120c7c511031d11162228a7886fb11242fb404d809a16a2002c04d00090dee1be858706f503ce0a080f291ff00e44f34209841e082404f447d888611f2299c5330afd23ee517828505060e4c04f80bf053d0b9602282e491eb054c10188f491ef02f44fe48f582ce292404f427583fa229c13a80d7025523ce0b588b891db147452648e9853605560fb815491730a14141809e88fb116423e421b83ee086a1c0c06b00e20e02116c22d1171239607c82528ec312e4259848f05c912462bc84d8883f107c3b0418f8922063c25946258922189246fc3e3056921fe2bd887e8417078c0f2820b0399236e0b987fc9193088c54144238846107421487b4918b115453d48c1859a0f741fe44df8aee137a312c5090c4922160388884917b057c13943c7810e0f1a45dc225047922be42388af10a122161528028906720cc3c284290f2520ce21388ba8c4b0054013862481e70314079473980aa057406a85a101fd107e20f842b0e711cfe45c88848e7b03f43fe8a6703ff07fc0d4439987320c221bcc34706f1197e419865f10691ce639c873d084e1cfa447c2a3112d1e963d2888f127a24da45dc42b0efd22e62bd84de912f089c1148028845b08b445c47a5912e1e9245cc22f005122d610081a8913f18bc11f82270051225e0da81af112d20b645689670366254240bc19503c91ff62bd89ea8ec31d843a647b98a5a1f0c3ef84250ff914b62968429084e1ee23d2c947127a227a066c0cd019e1562357c7a50c9e1aba2f1c58d0ab109ee13d85e286a70f9c1a944238f66108c3e8480f901e10a420e8816901f20b4211880e85f30be419d4645890e19121d7c3af07862a1a459c48709e522c613f8270915f0d0441248a987aa0f4c3f0480b857e202a25ec5f30979202e15e880a90670f541eb8832914f0a240fe82708bc317844d448a3841a0a7a450c5770ab2062624a8188892f125c014483185920ff23f5c02703351c3e21084270e1d1a0e1f184950d0519761f18a828bab108441845bb8ac22a3a2d8c5b111c10b062dd82c080e701cc3f5435f8baa0d7a218c65d086116de03885b69137061c11d48998912224e2b2819d097d118e1ce8474868b118c1a2843c8b47119417e840e87530ea42d1489185fa14aa2edc5db07e1222e15482e68bb7176c2f6865491130abc18743eb804e0faa443c201140514ee1ea823f096e037429d43c781360f1a442c3e31365220e1f185b491030f8c17c82b48a672a2c299487f87c6156243ec199047d21ae2a384f2909718a425848398a1229b2417c201034d207e1ea89a89033005401382e49023122c54046138c2615fa3b0c761084a1cfa296c7d508561eca20fc74508521cf21bfc06b00e2020c048837e84cf2044133852d083d0fae01183eb10d520464088819103d204641788390846204240cc41d0852206240fc81f0836212a20fc833083e205243dc06d00de09d243bc5610abe1ca243ac09d0116086a439c27f053921c613883cf0ab121b613f859290d708c4248855890570d0441545958a1e1652424c22b050e09ca40dc22b050e09c224bc579092e1562406c27704e607ec0e546d58a16288235ec09b0255136e284848b09b612c2341c5770ab11a0622283db008e010c1fe467b935e195232fc3d3108d19661cb8354871b0e3432c465d824206e413b4659876e0d5231bc44b0c6d17262e4860e8c8712142ae89b085bf12e425982df14a910de21b85588c6f0edc23c46358aee0bfc20642b38aba15fa03ec03f00f90ac615882b28c5b107421388488c4b12dc25984e505c9188e01f807a8c4308140ef461b871a11e230ac0b300f5180e0f581e48bfb0fa4093843a8bcb0afc02445cd850e15d42c9439585560e541a945bd800219f22dac5730ab116c62fe85e50ca9169e000865e8b470ed404f45a187c600a22cfc5770819165e1f280288b2b0b44321415784a203460ab80d1025515a605e83cc8a9704ac139453d92ea0d5a29dc2b707e114d62fd86030a5d087605f821c8a5b1084215880c89c700a411984df87ca1562264c2ff06c90d9e1b3811c89570b4425b449f85be065c25b4477884a109c41044758ad2164a133c425084e106440d40df8066037a031c39f04cd013e2838062801b013c0064473863a11ca237c50b0c3500d601a86d4886b056c21a43cf89fa0f3a202c39d080707f404f438b82e6069a1c2c22b049d037e1f780de86ef05cc0d54371891a140c259436d844a09ca1b3ca1d023d0d962b983e108c210321b1c46114f50a5e22483f884cf0c6c2374265816e087212fc277039e275a12ac2550b6a230a12ac31d10e9091615f82bd0d79081e25386490a6107ae0568a44834305d40cd418b8ab20aa40c4c497005102562648aba80e701cc3ea841d0ff901ce20c84210fbd018e0e181de80931574242865d0afd0026004868308421a02004c427083a1a2a000c0090002018c04a831d00aa014c06e831100ae21ec18c8315110221f44418245009201cc1b2825e82df11341fe414d8a1e26aa0a1c571159502ae1b88a1281470fac2ac409580020c74000800901ba014c18c8315080e028c45980ab00e61a2c215809480e70c4400d800f00e62b5c1724095812a018a055c001062a0c6402980a31166002420380dd062202ac23c845b0d3e) (ReplayFast.packedGroup 6 0xf841a545eb8c0a17ac4494845853e0a6c0b288b8908727c414d46cb91721a2c47645bd899616f2361c2d10d19055614e81550535016602c888e848b04a4097815b0871060e12281830d950c1e15783068307060c12282b90d850e0e0228a1a848b09140c143578706111c1ab837a901f098411d47fd89ca12ca3f6c5710b251f8614885928bb7020c046816c8b430afc2ed40cf819e168224bc2231192125a3cdca53032a23ea3adc0cb0255185601e86148eb302bc01e807a8e6b088450043f5832a161c1fa8a73047d17d61f483e7136507f639a872d0bea1c920e4c02703fa07223a7c0230026066a3a1c5070386078a39dc3a50a5d1c5e28589aa8d27066453546898a1a08442a14687912e08fa336c55710f905be16e816e8b8b1714126464784b228ca31fc0430072046a2a4c02901c2194a294c22304b21ff212ec2ff1591095e3ad825d04ae15843ac82810fd9095e3ad825d0ac21d642af88430a4e14a434587170a921fb20f9c223049a095c14d829d03e6093a2a4c6930002027c107825705350976294852704ba157c2b085490e9e1a1c34487e10502191c22f809f108a05ac14e45498ac2116c5178a890cda18fc39d872b050a23cc2a4466d945e116c323828f0cda1edc04f89a70cd7059c23f45cd873e11fa12ec56104ba1124335845b0b9a1d0a335c311101d17362e686470edd097629385290ac209741be866b0e8710a43a1466b945e116c323828f0cda19ac320809e84bb157c3f0855f0a4e15843a786870d12191c22f8529013e05ac12e879a908b157c2b082570e9d097612e88728eb71574429855d0ac21d6c2af884508b6191c3f8463984220a6a18bc485062d0d7e1a0835f0c71204e28e8813013d192605f89c487eb0b3417083f5113d0b3e167864891f7144425b468181da1a0453548f7832603b411f48eb84062a52300c37b0a2618042238382834f02240d348e98842109c3e84433886604aa005c235098d001e1e484fd139100161c381410632101c00280070015001618c8141080e001229cc48d096d0256151809489fb0f2422583cc85e7163427e8558800b001417941cd8a720f320c0c18103990c3e1cd830e81ff057407f415181760542473c2af0611231e02980b7013d131e1548a848987131c261432789ba14445724095864e0252260c7f7084e1f5a159c2b30b921302313c627118d130624284c091b71f4c3e286390fa103d60a0840701e9049602382ea81ef03dc06d4081824a0db2005c081000a002c17941b1928625440d888ac91a709dc0ac827090f3058c23f486f82c611ea30dc8d30c3621ba0d9c8eb10f206cc47348d181ae04a2189c31b062622da1c0c50f089a0b6c1c048cf88922982466c0eb14b52316035806f155522f6037806d138511061f0844085bf143c16f48a58a1e12c22e3c02507ce26f42e38438809f070c027889d83c62256058807a910b275445d80430c2521c615f8654903b2ae43184691945e28dc3258283050a23da1b7c36f00810026004869090270f0c3514477907611dc42d473d88521cf23d2c81d08ee204a39ec42b106d02b605980ad06751a8e0b384808c27070c0e3819a88eb1224309446384c609fc23186a308e909be137843510e11a8e47488728c4306e4310469d888228fc20b469b84fe0a6a34cc22704751a5e288819515d11a5622682db07ed08b6116802882ab0e740aa468b8ae6119c2c9414982b622f20a2c145114a22520a2c145036606c44a04145927606d44a5413f828a04fc0a488fc835f06bc44e463987ae2aba21bc43704ed189e34586270c711a3628784b88d1704ec31c406780ce019448e467d83fa0732186c38f061919be45c85928c9311341ff46418d4611e231cc8cf02622332313c1351235186e0d988d08c1f08e414f40d581aa03fa0fcc01303f1171e0ad812883f30094173417b82f607e40d345c58446095c021823c8877110c22c843a8b7b08040d6445788ae186c21c4549934e11fa298c16908b623ec23f44f581fa0472270c8970052038411e425b88920ef423c425184b215d4128414b84b2088c46d814a84a3088c12d82811546094225fc0eb07f512462ab855108210c5e2978649094109e61a7843884b7095c4f4424d84ae28ca123c53509e505f602388848297096439e414382fa06aa04bc0b900a6057c2e24057862e263a007c57300b201541f08461082d0006313814b00ae003c29b80010cfa015c00784e50d2a18e404b86970aba15fc308850d010a145c34c40858bd217ec53f88e1030e06e40ef400f812e1a5c2ae8aa5000219f404b869700ae021400785fb0cde18e4286821108de145c34c848909ea06e403d81e0812f146402bc27900ae160434e405780ae0934320405784f2050c34a824700b2015c12d8491012e1a7213cc247098e09e43208259159909e612380010cfa138434e824d82861a542b0866f04c21a6c2bf86170b3214c410286110bd2091c02b80530f4a061c55085210d31050e123814309ba16f20a1c143048f052c337869b0d2e15742bf860f0b8e185c2cc85f1049a190434684bf0a92091c13c826105360814298409789261a64000867d0aa6025c042805900aa014c57380090d1627b42af83cb0cf61a1615b8336849b095c126438d8802002434284190d390d761aa850b071a0d721a2c4470689)) (q (ReplayFast.packedGroup 6 0x199209ac0c3119e0adc47e8672825f15bc0988001025e19e2098c56f0cf215cc544845b00022b4c2138664825f1084334410781d629c207ac3db134903c613f887b0c09018e45c815480af018c4618057132903be2aa85510aae221c26c40df89e2136206dc1fb0301006e075826113d2278c31d801b0d3e07d200dc9e10aae03ac00d83fa80c7018c18988be8037037c13089e301d627a431d89e10aa2160c53482290aae036c02380ef01e2006c162883101ea1e343c783a1001a0f1431e84630c7103d613089e301d629a406d89e913c2155c2a882290c76011c07780f1058a065415b818701ea1c6c2dd878681eb10ac06f40ef81d629a402380df04c2278c4f4863b13c21544114855701b603bc07889e10aa2160c13089e3058a0b343c3842b0f5503c601488ff00aa046a077c0eb14d2036c02385be81bf036c06f82b701d629a40c3826113c62784114800113d218ec0238029059a1e8c2a885830f52129c2f68617156a1c7a06fc9e10aae12fa06dc22713c100d601a852e80a31c3c38a841d0e2100c632a802f94ea22ca00ec557047d0016002803900c2022454e84d1099605cc01780b50af202e404180530446096402885590ad62684133847f0b22036c08189e8800b00140b984cb1169001600280ef02e600c4083800501de036c0d2801d01c2044402f810d00a60a1c147812901be01ac490892f0266235a06fc527013d032e286861c818711241ff406d93420ff2028c87f045900160b980050206042c11e8223105d00160b9800500630ddc0ff85750005001600280c30196017c02982010716088c12c823d021a135400184d7066a08040188281043900c619a839300620a3c04f403180da01bc035807111f2244448388cb122e24644818591027e01441c481e90061036e2bc8002819705cc28c88b48187132c1bb8575018605cc26581ff06ee000e11180028187132c1bb81030ca502a61eb87d280cf0fa4033407f93ea0f8c2cb406787ce00a2002c3310009013620e84270db100761008653071500160b9882f0ca60cbc00281111301001600280cb004a007406f812f020e0ca41888053009a249409988dd0bfe1832026c0c30282090c07885b90ba202a40658173070e013425d8146809b085c033804c800b014c0b9817d025e041c12180df06520cbc188813101b6023c54e84bb000a26544cc838901e9001603f8111025e037c194800512f901fe0478a9d097601ac036812f020e090c06f8329062201fc09a80f5828e173c26680f4828f101c17a413591ba04cc4924131820e05cc2bc88b4825f040c11c890c820f05cc41740df821a044449740db846e131a06bc3f31399031e2c988f508f501061ba8040814f157423a4079934a1562032c1c31409017609383e901b5012e03784048077056413588d0806b0d6c279403387321612017c1a700c100b60c18978805700ec175400d91de22ec0168a3f123e0904006896503ae0172006c23d048205dc01688bb13d2092451f891f00aa23bc025897100ca064c4f88897129e0a8400688ef005e00ac01988d5115625dc097862305860182006c0c7026a23540e9895f001a16744fd88ab006a041c4964065805a090447788bb147e019448f404b848223bc45d802d147e247c025806580f2017609a88d4809708f412089e9117600b4477831d032628fc48f8249009622ac08381311259012e0a381ed018e0194025802b014e04c402e892d0b3616742d285ad026a235406f80af12ee188c02c836912f60e244bf402d91de242c06b802d0481035e46a88ef03b622ec09a891f1432035c11e4079807e04bc03c41db91de242c4968241027600b446a412f815e24b404388ef047a28f4098891e818b23440978093088e0d1c44b403580a6037445d803f00d604c430681eb123e076c11e84e1006a04bc1618378805b031401f806b005a014c306803503d60634188835909c20a8416189770066037c1f782c10b5d00b6077802c863b090418888ef063a192c455431d847a09040c989e91176092418e832312f601644bb464b806a02d446a813b12590f3605f83cc8c170a6c479829e832f14442728197031e18a22fbc6950aa617da2e3c37109730b4427740b5816a182a229c4dd15d1054e2b9845b0b26192c0a987e0832f065c258439987322b9a0cbca53032e12e221fc18f10950ace2ae82b286c70f8423083630ae61a821afc1590fc106062a885570301034e06980fe848b091421f412f81ae04ba074c453074a0d7a071c0e301d200a2231c0bd119100160548004868f0d1c2e341b5917a118a0d7c1b5035d115e2218456839b02fc0e6446b877e19aa12bc46b04ad19b6076866c921f144c4ef47fd8a121ff2484c1d313c920c622688308773112c1dc49058a0628aa1b7c0b306dd1cfe111873e84eb0a2413a48ff80a623fa105c50d04150de62238378880713fc1cd840283cf02bc03d41a98086279a026c1ab0352090c0f3804c8867112c240415b82b6032c2194901889211e247eca01094d23ae22689c8912315cc2c98635081a0a0c448422b858a0fda0abc575109208ac143815691930e4c475488f8c820f2423c41cd8726073243ec523013d21b61688838830b071c0c245e18682178427941f3850207ca0aac1550b25214e0a58a328c0b09fc0aa886c8a73140c29c434b88c2) (ReplayFast.packedGroup 6 0x116c148815d0921173615a854f09b116fe15485bb808a0baa268c57109a116e647b888a8b5f149c03144d18312134218ec28b05120c722cec28b02921fb21b0c41d0fb502a605487d085af0b5c16280e305930b3414b42ad804e0ab416440ff823a167407f429388b628bc149847e827304e41b045978b5e165c3a245af884e10843a045a58ebe109c3a543ad875a16942d6ca4b145d169e3a3841d0ea516961df82ff145e116c506840e831f063c12ec82f04b9167608f80c90239117e22f89008abf08942af422b87f208ac071459b82ba164a2cbc41d0ea10bee19d833d05f60baa2afc213039e234a0cbc197032a165c070823e8a13064c0738a6a88f3089423c88ba8717153c1c5446f91b61f6a1abc50907661b0c168886d08de075c2478356899b18b4266438785161a2a197c1550a3a0a141c3832e8abb15742af45978aaa089c1148583865220e22c0c75d084e1d222bcc3e114f610e451f8395081d15ae16b82c506a5057e0af815d081d05860b0811c84bb15dc12e455f8abe15843aa412381d629aa059c0b30c4503de09180f68a93143c4ef453187ca0c4a122c443048909f63eb84290f7509ee130827d04f614be0b2832e8a0b0b2c45243518a460d42063c13f08ba031a265c0e107310f2e28888168113022404e83ca809b013426544f3953627741e544eb8f2210843c944e391d21f8c20e87d489c31a2420286388757123c019416d87760eac04f408b8116026c0b644d7804e005c0cd44d582d2297a268c2cd0ab100ae1f1802a81eb03d44eb44cd8baa20da265c6d108421b4a00ac015032608fc01e820a898f095401844bb889a0f7416680e305ba0ffa24dc4d7081d0ff622d80c6827f0ff417a813e845f08bc47243d780ce0f5a24bc2230ca6096423cc317047511d61f183da80ab0b3402a4433857e19ea1dbc3b708650f0e22483fd0a3e0f0a1fec45f10dd00c6018801b07f9118e2f385cb11c10ff62b787bb0f861d9c01880eb13c629ac12c81870e46190c2b087bd1362148424387be827f1a8c04f40f18ae206242ac401987fa00641ef83dd03260634014405b88ca027a018c05b006204fc07843af82561d6c3a78a6a84ff14741d740f180b600c423182670ae6098407841f184fe21ec112817704c2203c34d8873039e05d40f8816102ca101c0e5446380b600c413f800880631ecc2b780310f71115e1578364800300044e7406d800201b2025c0010095018e000806280cf000403340f1800203c2063c001018d01fe000807e887f000442241a9800206a2071c00101c5065e0008196887b000430544038002100a20bc001087d101e000887c880b00042314155800205521fac00107e90fce000868687df00042fa43e980021e6a1f3c0010a91033e00080ce831300040c443db800222821ebc001092d0f0e0008812875f000436543a98002131a005c001001505f6000817c87330004529438d8002138a1c5c0010cdd082600082088713000445c4387800223ca1bcc0010a610da600084e086b70004476435980021cfa13dc00104f50d4e0008896868f000444f433180020ea2197c00111450b7e00082de831700040c54329800218a218ec001150d084e0008212841b00041064317800217fa189c00113650c4600089b4813f000404f42f58002269a014c00100510b3600089a0859300044d142c18be6224a018c56f00610a862fd85f2806300c402d87c30cc2098c147c00108b628bc14588ed078619aa140c001044a147422d8a2f0a3e0a2c1d7866b150d00c63d9856f006109e624c888280631ee400082790ae6116c018844b0cc2031a018c00104f2016c517828b0512116c0bf87bb0f8219843d887b7057e00c43df85210a461ef404f831702ce173213cc2630f8509ae22c843b06a610f2131c41d0f69090e267841681b3036421e41ff88b211e20bfc459088605fc447854f08ad07d600085710a4e19ba02dc56f00b61e1c0fa81fe845b15d410041f58f1a20cc3c681f50efa116431b4201888605fa0fac77f057e01240fa41ff80b607fc48786f083ff1e1c3bf82e30efa0afc0ff84f104b225e20ffc787057e1e3438d8561009219ec3c485210f1507ee12c885280b715bc3bf876703f6016a0f9c57503e507ee3c680010c9a109c3c2841d08961a443c0405b8efa016c3c3877f0f06145c0f6878a83eb14643c44031868200c202dc77d0efe016c3c587870f0607b61a082bf0061016e02d85210efa1e1c3bf878d0bca1e2202dc52100b5017611980fb00b907a6221857302fd076e0c380dd14d506d627784b2834f20544058820834b0004033827900510606000849a82ff000422c8ab1018d04fe00081b480a7110c029412f8a0a277a049c4610821016e275858080ab0b240bf4001825e000413189c70001014e22c847a801f06542888abe801309845614001825e098402d805300120004007865a8003014c097826100b600240008427001e194200cc13f047d00261c68008801f024c00c800f025601540974053825e0984029405584fe0db2029c12f00aa014c0b4811c82ef08944584147889e16220a0c88d0276186a09fc55707f904d62ae8a8c803b007414b405b81d6016a098c613148d04be2b78679026219a42af857f0c2217a42d3812f083a199409f82970aae04d209fc56f0cf204c4334841d01d6)))) (q (q (q (ReplayFast.packedGroup 6 0xd8400cc44901d6006414b80c3003a0f740c982e6806b005440085610ff6109c3ed80350fd203ac53182b70afe18443bb85e90271057615b84be8273089447e4035802a10843fd401584161bbc00a8263041600d446681390566112c11288bd0ac215f42bf86110c2e17642f883f50aee165424584df0ab20f441f1831314d6181406e82b707e2057209cc20b006a00542b087170271098e10586ef04161c1c2b08035002a098c2bf86170be218442f4820b119a1c0433d8aa108520adc0c3803113aa29ac1d88111066e0bfc1fa4263806a0acc105c035002a2334289820b04ba039c07083e905a226ac296425d832a144c11f825d0aaa16aa12ec195154e08fc1f98555093d082e00a89ad006a0054466820b119a130421480310ac215fc30885e91542061c24386170be20974131819f084e08843b886710d7208fc2848899020a1fe403f84c90461097630b85f107a20f5412e876f088e0d8a12ec8bd044a142453589d50b6a0384082858507b611843f888990d6d082e3eb84870cce15842bf89b10c2e1dac0c385f1044a142453582dd01c21a0c1ed802907c208c20aec66705bd022626e825c802b00d4044801502ba15cc319845b145e080c1be85610dde1c0437f828b08661c1c21486fd08d6027c29382fd067e0c44206415f844a142453584cb0a75057601a806901110236553818f067e0eda034c45b02ba023443c83bd00d105762b9845b05021f82034c5730a3a1464517828f05220574473815e802b0e0401a80890afa01a40ca8395002a01ec105876b08521d9a105c195154e1444112850914d61d840708231019e0f6c277407b8886115413e89d50af100560348195154e0e0401a80890c4a0a3c517815d0522082c00a808700f50e560348aa7006a02240c783b7032e0cfe22d83ad0b5a11fc08485a284fb110c51c8455072a15e4207810514d501a603483810ac22a942f485f504fa10a443887b080d30e0404480350ac20f7c2bf86110bd20cfc3e586630ed22a840c389d514d6116c1d68068867f18442f485fb0bbe0cfc1fc88710ee619d43f782250a120f541a0881f085a18ac09084510ffe0db413b82ff0c6a06fc1fec739081d0fe630885fb07fa1f5a19fc6110bd2185c2f885fb147211541f0833f072a167c31582dd10e21ffa1efc381006a02242b08aa50bd20f7c1fc8663051e1da21fcc8710ee619d414743df8cce0a3c3b5438181120df401a4089806a0224159c56102731c1421584270dfa1c041ec80eb097e299415b867b0e0d022601a857d0ac204e43dc857f0c22185c2f485f10112109c3e488710d7213040c788990ff102262b0857f0c2e17c42be81390f721dac04484c1031e0b72044c6b30a12089433385610afe185c2f886110bd219ec55082b3056e061c11f89d50222041419b841b0112087430a82dd03ba06fc03f413981d6298c15b8a7105c215fc33d86110f961fbc2fd8139068221aa1a3c3130732220a159c2ef05fe0acc3ec406d81d601b2170c0eb05c10b6e0ca8aa70a1229ac07083e9059600a4487823080db17dc1c0844d05b606440cc806c81eb0b341fc403581ea00d41a384230ac215fc30b85f107be02a21fac6a711321c221efc1950a22114c20b85d10d690ede0ca8aa715a208ec16382d906a50d1e22480eb05c20a5c46083df0cda18cc189834685bb1f6444c86b284c7121c2f4819f1542088444d4035806a1f9416e841d0fad00d616e803501531c0420e8702806b15842bf861105ba03d401a89ad0bd2098c2fa40358ac2121c4d881870afe184416e80f5006a29ac11f8221033e02a42e783f50ed900d62b0867b05ba03d401a87d1057e26b43e340358ac203d416e857f0c22121c4d88187076e00d21fec45f116500d64d6841d006a1f721fac3d30fba26b401ac57f0c2e166430885fb0cf6121c01a87c4876f03742ef8487077a173c054819f044208ec08783b708fe114423785a10be502a645480a885bb03d4075844907f20ffc0838561056e0f741e880eb0afe19ec30886750fde04e416e84bb0e0e06341f941398bbe174c3e58341027226a207ac0f513390b861fa8aa7032a0ff453788c105c20d4a07ac0f509c5105e5538195082e29bc2aa82290bfd105e07380e1083a105a0cbcaa7032d03d62f680eb05aa175453083fb158e161c2a9855707be12dc18986ef011a03d22f6c56107da138a159c19d0565106e28683370672150430a81e487db15fc30885df0bd203ac08382cf0bda2a8439a84870bd2067c32a83d1158908c611881bf05af09dc469875a84d30b2c1a9424b84960c4c134426387da106c32b82628187030c16b818d003917d62fa87d68c0b143c572868c8bff089c19488fa882f14443338399082e1acc26e88990fb1106e3eb87e508361eea2fac7c50c8a1eca2f9c41d0f8d17b63e587f70fca238c3f745d5832a0b541fe415385be22f40a945d191321f9a2e7c4430141141602181a0831f13740c744db93e205ec52341358c4204d2248c72d084e1c9a233c9d90b69117e3e283410fa5016e233805a87fb18bc1f488fb0aaa23da119c3bd08bd03de11980f68757122c1d542df8ae60ff2134c24b05bd035e15380d68497123c28240db84d2036a069c24b01a50c9e26d832684eb026413a43598aa60d62027c507009d0fd655383f487d32a9c1f4415d945e) (ReplayFast.packedGroup 6 0x13bc1308059001a08f4114824b00fa04dc2a88155053e0594000837280fb13bc0e6826104d1016600d8007009213bc006805901c2092a02cc1370ae6006c02c8237000e012427783830649016600d8007009213bc0068261026e090411d85570aa208a4080824b081a0a7c32484ef098d001e00880210106024445e8631103a2a9c00384f105d202da024c1370aee0984024807d047a08ec02181fd00b205e426c85370a3610fa03ec13700fa059413f407d81de14dc14f4049826e15dc006826100fa012411e804300b206440bc817301bd0126130800d00fa04dc2aa8229044a03bc11b84f1009206642578313018a237c1a1843f01de075c51481650c4d01f611d80ef032e13c202cc237019e03841ed4045917a18c4289837e801b094413081370ada003410a8261026e006c08d8045048222ec11e801f152215541148059043e01f40ca812d10ea030a03ec2611176007c11e827b09de0f1419f4059952201640cc8195062621d403e817d025a030a03ec87509de241446f84b106aa161c1b14045801a046c10a801b026e011402182370182038409c8a9f068e01f209cc261026e06345608021055e0c04104840b02c1030611b804301c201640ca8a9f068d016617182be808b13bc1e2826113aa08ec08a801f0aaa060c25a80c1008a016409c411b801a085413081b1117608f40ee80ef03ee0e6c08d811f049205420eec261048213c40ca8a2902ca047a0d8c00d042a04dc0d8848b03ba010c11b8191032a2a7c16e41dd826e098411d89d50362006c07381dd06060b941a98ad10c61077609b82610aee08ec2ab81010476155c1c8829c8363006c10a84f100620b8c10a83c504c2054a08ac23b0362089c4ff407d90ea135c184400d803608541e2826103ba090403e84ef06ee20b400680c18d7e1b1421386c080fb04dc13081dd047a155412082150036154412a8199032a0a041a983030702082c46f807d078a0e5c060816500c5030614c80c1022a080c5184255878a13c4171826283bb006c10a826103ba13bc073825506ee20b40c1800f0502085400d81dd04c2039c12a84ef06ee20b40c1823701c20d1c09b425589de098409b89d50476007c2ab85510aaa0d4c0a1882d030612d4151839483070f14171803103060a944c741dd803608541e28261026e038407381dd046e0e7445e8631032a09521cec3db0622095627882550061077607389d50476089c1ce836900de01ac0ee8630873b08ec2ab81370aee0c0c1cac29f0203040420943918aee1644206400d854a00321c0c30301dd0dce1b9823d0aae154420643738202103a13dc04500b1085613d8211842a04dc108828104fd09ee130829f02ca04dc13d881d04fd09ee14f829b026e22f413d88bb02020e6c1ce840e83b7076c174436b890211ec05f853f07220f221b0c21504fd0cfe1598030864b063c01843238b6a220c298425584aa283c1594321891a140c201431b89260b720a0c14103650b9e0c8848b05bb137c23a8028859f16e453142bf89da0f1405b42b385660c8c18f88c2856722dc192898e812b142c2c4836b012a150a152c2a507420e9c36642a58dbe0e8c364429787ee161c25b4137803604da05ac0b50c790a0645e863084fb075c4fb40db85360a7c3ac80db03b909a609c803084c7054c018421b933621042128860817702ec10d40b59572138201bc0b5006d095e02189d10ab206a4247819a841712bc10540ff81fe0a72105c7eb05d107f64f7884283b70a8c12a419784c20904073823b044e27540cb40b780ae00c2030c38f079900de1208037021a018405b829e832f181402482cb0c620da20bec17d054a064417440b5816a1b1a017c02f1541011602280470481063e239837282bf1b6c17886e482a72604456832112f104e64568981063625f209bc13704c2267c128808d138202dc12080e700c104de55e8266826b0e4c053c3cd0ad20a7a01ac0a70069030e0fb852a814f2af40f887ae811b09840b480ff001100d62b78806803317ac39d4015803200543994019803200540618134803300543768137006a029c0468018826f00d403480a6826b04d439340a781860054053413588521c8a061c1390031029e393841d0e51006600c8035002a030c053844b02a5029e39780a70e4e156c2a284870e4a08042d08257026e1782061c0c3006a00544d686ec8187006400a85a70032005443b80a78afe18442f4872510e21c9a00cc035002a006406186ec80331bb438c88bd0031012612e8aa7032a2b4411d80e704d100d60248015006a1bb4036857d04ba038407383e905a2107a01ac0150922012446680348093057c02480150afa165c20f86ed0a2206540cb818f0b4a160409a80a682bf012409cc01505c21bb2024c01509220054075803514e2298c15b87250e5e1cac32a8049068217bc39885d70a3207f201ac87707da267200ec71d084e1c7a00ac0150e16007428989ab0069030e2898a7c806b005400e87fb006a03ac46682cf1339024e082807b87c215cc049401d802a158400e80c3032a0b843ed841d0fd201ec3f982e10fb619dc0ca85110afe18443bb85d902bd030e00e80150ff60b8401ac4270fb5007600a87cd100200d400e837d0fb60afc2b0857f0c2217a406184a703b61dda061c5e90bb212842a383f0803b00d400a86770fd2)) (q (ReplayFast.packedGroup 6 0x5a636786dd0dc61b9c0f686d6811b069c0b4808d01dd06c631582a1113105a604681a70185026655a85c91131023604c8169011a05f20d5caa704ba039c07083e90972092a0d3c1a702650066432886710b6218c3b18019105106a60d583770d31069e04681a5803600520a9c487010a0b0208cc153104d023608c808d034a03ba0cfc507033e051a0d2c08d0232030a0cfc1950b8e14e200bcaa7032a123429c8371002e13bc0e0832905b20b1c07083f2811b02640468169803e0022046c77b011a067a004c00102d20024130899f05060a1410482f508ba11fa046c01f00020234004805f0a460e220cfc11900dd060e19484ee82330464099c01b0ef5046604c801b0a0e29f43b884210ed9034e06987570ac61d92069c5650ace213a04cc6fb02661bbc04c80d3018618c4000856b0889034e2ae80d30132088408c801b0ddd04ce377863101321544099815505060a14197899f034a023208cc6f50afe1bcc37b8611090a067c1ea83d30e25034e37d80d30dde006c02840d38dde18c404c8551030608d40aa80d3046e04620c1c1a70306026411486ef0002089c31883290aaa155c14b41a78dde098404c82290dde000431882270652155425b85870aa2055414180c6832f1ff4133418380a21bea04cc0990df503fe428885f083220fa04cc0ff0132030a0acc01500e503fe07581828133065c0ac86ef000218c411d874f01fe110c26a809881ff05640cb86ef0476135c3a786310002060c07f83bd034e27340b480090352163c23f41a784b608cc22e820d087903fe3778631032e05a400480ff133d05660cb81830dde18c411d80430322000407081690012267c0ac80ff81fe0a0c14281a590ea231a0cbc1830472203c3774183826608f20bec0150ef505e602681618dc21b6c20c86d682b30e642c14153883220920a8c44303fd052e133813989ca14741ab4137802a1c3209ac517002904ce13086ee825312bc25f40d98b1611fa04dc11313760cda04cc45914a2026c04c851502520d141dc838b0875026e27c844308b2091406c854f050a164a00cc4890031026604c809a81030a2c040412d855e0ac4048411d945e16a40ac82908237149c2b88459088609ac1af87ec822b0db43ad809b813614aa080c0a3096d018603081a681df1e7c3d484190f3103b6426883b0832216a064c03100c2139c46c8923026624cc08680c90565038e427883d0832217206fc275080d036e1f2846681930c340c7404f954e0e6201ec04f007a1d0a00bc50700d613fc00b835081470aa4051405581da015407140c586720c92061c4eb083a109c3ce407b88c215cc03d859b0fc103063d384270f2d02ee22c84430092069205bc7090dfe1c1c2f28700816b20343ad80b18132072c469402d8afe1844383802d0e11029e15789d3111102562a7854d056900de24c81c9006d024624a85cc81071e9439e847680971644025827080fb052443c407180e2263c18c898a80e30c7c18a899480df1dac20e876c80d722740ef406180b220ec15c82bd1051016615d82bd1045012622185fc808b14540a3403f88c2019c220834f09f60d4c2da4037869228b2016c5e914fd00061308037000100361578412800f076c1594001800205a4003826109ea04da003c00104c204dc003800d008a0a7c0b5827e801b0844003c00104c204dc2b68007007e26b40ca81fd09e20034416837d05c600b2006c261026e00042b68007007e065427889ad041e076453e82e30062054c1c983c8800f00041308241047600fc4d68007053e1d640f2850701b5001e000803f135a098409b856d001a0a540038049154e0de2024c26109e20b8c08a802c807f0a04130800106f204da006c001145e04da003c44906d5000613081370ada098409b8001049a1714003818d032a003455c80b500b213b2006c001049a001c0ca818d001a144c09b857b044617140248a1b007e01640a5403f80d600fc1bf4059844619741f34049800e23ac006403f80e2020c04884fd06f5001e0f98001801a001c01f8045026e000404a8261053e012410f827f077602bc1bd40498a32001a022c8bd118a18c201fc211000f000400d800d04c204dc0248045000e087c0308059048208f42a8855504f60dec01f8353060213bc4528a0b00ee018a030c38f014d0166277826100b2010c10f804500c20a8c304819106d10186130837b067e065413e405989de0114130813704761554113827b114a039c1b480310602029c1594007801a0124022800104c204dc1818059048208f4114827b0626001a022c06f00d622f43188ab70089016609b8001003600341308059008608dc1738609000f04d4003405984c204d402c40498002006c006826100c202dc0248241047a075c114827b06f60aac18980068093003400d800100c202dc024821f00fa075c02180b106f502de008806b00e222f4318837b154e1822058c2a30c120c240ca887480fb087c130813704761544113827b01ce0da418083cd06f602c403140498002006c0068261026e15dc18283cd00b2075c0218237009206340ca831b14361802024c237008615dc024874f07b6102405d811c80b3098411d827b0c0a001e278833e8003098409b8001053e0a6c2c883728003006c003800106c204da024c2370622095c2ac80c90755000600d80070092) (ReplayFast.packedGroup 6 0x1644235847f013e043417b833680970b8c2df83bd00fa1d6c00f401981d60284227850d01c2142411288bd032a0fa402784b313aa040408780190a8201f423f845d042500661e5836f01b1005e00580eb0076000411282d70386005432f82310a1222f40708029037a05ec06e804b09d205a400b809900ae006407f85a10231015e27480eb044a0b5c45e8115051609b402b80c905ea0cd419e82f700be027a04cc1eb112a24240a24057851603ac11288bd05c616fc15182f50b1e0cec086847e809714440ca83e9009e0b1c0da400b800200ec28488bd14d6063402b80a10016113c166804b07f629ac0c68509117a028422782cd0a1a089453780990a3a0b142af80290a8603dc1e0835a813302842278517044a22f40fc85b90132157c35e825e813314342a1858d078e152a025c00114d6063428488bd0142113c1668517044a29bc27684bf058a0adc00e80010a2e00542c68a470372201c2d888028017000401d80570a2e00541128a6f14d622f41e1800b009600c41718a9300c2262c03a8659131901d645782f110b220ac434404b917a032c28e855e8017000445e8057078600ec535818d044a29bc45d84ed077a01f4005804b061e009403a82ae809708941de807d0a1a026c19b847f00be012a005c4a3001601d6095801e80af00ec04c8057089e2ab40ac405781320004112803b14de13a402b801500ea05a202bc22514de29ac28488bd0386295c09888d302560a2401284a3018200c418580b300ca099410e8056816707ac059805681830bd418783348133000401d8a6b031a142445e82c9059a02640ae801500ea003a04cc8bd14d6063428482c9044a29bc0e18a570a0e04c40688289013217e4132811681330784046c1eb03ce045a044c0b1075d021e0ba851f039500ee01d870c80f70bb425485e2807704d401d807b0e19005e41a80171045011607380e1117a071c022802880f703ac0544045917a0384073818113aa04440a284e909de140c16384b68077011401d807a80eb005403a4045800229ac016870c807f089413b88d3075d00b60c3855d005900ee01d803f0a06051a01dc03f0076140c24684b105aa2674386403f8a0629f4054870c80770004535822509d212a40c880450ab200ec05889a513ad00ee00088bd044a13a43498a6b032212a40228559010e22ec16684af095a13bc0a3803b007e045a043ca770e7209ca022c4e9000229ac256854f0252051c00088bb14d613a425784ad09de089445e804500f700543548075900a201c39b81b100c71f3c40383410fe9011601d803f022e29dc13b8273038a0a2c2c782f508fd00fe02f833300fa006a01dc16302ce026c20a8320805709cc0ad8592803f1634139401d93a2127200dc525080d005e3a6883d013220fa008c323047d003e37486cf0dc21b7436d80e90dcd00261db84ef001d000600480010022147440e827f04c2021c297401182fa145c000c0170c76002400b800100360bfc01f8011143e09842ca85270ae605540318285076a017c0b28337053e0adc16982c3040a08241a9880f030e1bec06082070de9006e00480170002004450f8573003e010413081a902aa0a141418331003613a400e801f0f5a1ac439087a9033a256c236847112ba24a40b2805a803b00ac00e84270d5d00ae35687950c9e1c7200dc011002e00242b9801f04c205541418001050a0cc4015850f05a2023400d8acf03320da4247888105560d0c2db803780be0cda015c34b00f5006e00b800100220b442a48009003e010450f848d033e14e401b819906a60c8a008c017001200ec015801b002100862dd8125047d004600082ff007e149c13084f306ca113c2c4804500220084124828105d627d419b8557101e08f40ec810d0c1d011600082ff06ca149c130857300c6059414f820f0a42011201fc45b00820924207401b8036005a015c009002e007c01d84e9003601040008261007e148c232839b0726224419a802b067500fe2b984f300c6017c0b2833d05f216ec08f403b802e00040048075011a022400f801b007601ec2278949007e1bea04cc341036100fe00b800900020234044803e811b089c0c8880e807f002400b8075003e006c01d807b089e00fc4a486f70df20264375407b8ae60f842308593040614ac1cd83970d3900fe004801700ea006c22789490d4900ee00085730a0612342c4844f07c211842da8593044e08a401d803f0652066429c407580822a9c3184041945e0a14101800105ea0a4c1bc40178ef607243bd8779001201d400b88cd0ee2109c3b540178d5601d400a86ef0012005c2748041002a141c2b983d902861da43b987710e320e942b085330eea081432181870c0606ba00bc6ef001201ec00b40758dde0054004837d023a26b400b80418eea1da43b985e50ed5002600480c3026603ba01ac84710aa106441a4009838202344d6852100122ac422c811b03ea00041df816a8013070406181330ef600240468521006a26b402087990f4207b43d54009935a19fc00440418d2e14440ca81cd12920c9c40c867d03c601ac03a8040826704cc061c1d7034a030a0ebc08d0382072431d8008839b137434b41c1838218c4000808d0ae209840aa82850b5e017c0b2836682d7116423e816b03e907262908014838302340d3c521026d06960d285210119))) (q (q (ReplayFast.packedGroup 6 0x2c11280190a2e086400b401984e213fc2c68436802f000453589d5021e014c0bd85210031003e0008225117a002c00783ef0332065400b89d7024e0e642ac89cb005d006e13886410639005e0078017032a1c3200bc001001e002c45e819503320644281868f01760142007c001001622f44ea8a6b0246043c07080e700a6003c16d851107d201ac0df832904cd003e00088bd14d6275407380e10732002c08780530246065c00088bd044a29ac07080e7073204dc1b885390b7a061429081828017005c28c800f0002002c00b87170daa007411282d70a2e00540bc8027046206e401581870e2e1b5400d402b802a034c36a871702f622f44ea811101c2039c014802b03a2099c1d982c30c020cda015c50b0b121b540f2814501560dd413380e301fe03b419b848505de021425e40278016000400b86d5001e089416b801d0a2e005438b81b90076009c0ba89d500ae044413380ff01da0ecc18786850b61007e07080e70051007600b800b0daa1c5c0a58517002f0004112800f05ae05ec00588bd002e00742b8801f046206f4015890901c20c5c1d482af056202441bd84f10b3a0cc2015c0170002007400f800f046201842908015044a0b5c2b881b9117a275408880e101ce0624014855901460abc15684f1066e0e7c4038803101214d4470401f803a005c0008225001e01d416b401d802e0004112800f05ae06e400588bd003a144c11881c31356005400f818700aa006a00fc22505ae06f411884e902f622f44ea812302220384073802902f20514133821d05860cf200ec01709d20004112800f05ae05ec0058219003a005401d817513aa04440a286a8803b08640bd8001149e221430c8239003301140bc4017801e000411280170ae200d400c40178002003c00581ab044a0b5c00b8175016a071411c80430a1e22f4070836904960b2c1a484ef0b120074145858d066200da00ec36d0eb6056c4f9859306f60cac04a40178a1e22f407080e704960e6425584ee801f003c000800b0096148400a8513135629ac0c9818d117a007c039400f800229ac112800f002e145c00e800114d606e4005800f0a2e005400b81870daa1c5c28b801b81fe026c07640178002002c0078a6b044a22f416d81910a2e20340588139002e03440438271051205b403d89db1382045a007c00114d6002c112800f0356144c4d5801b0056011c00ec27704e2234c09589a5004a163400e4047802a144c0e78179100a201c39b8153100500ae005800f000229ac0c9818d117a007e22680f480370004005800f0a2626ac0d584e914d6064c11288bd0386295c09888d30056048414489a509061264187801f00c605e40238513030e0adc02785c1003607841028805036e1cda00dc0770035018e000800b001e070c11288d314ae269450a404f8bd2177c252885b109a10bc42b401f861e13a40c38a15003e0adc023c26706620cd200fc55d0afe18442f484a50999003e0008a6b0016003c00f803f09d2135c0ba81a10076011c01c8a4f0c3e099a00fc01f026d00ae469802f00f1007e005848d005622942778001091a1a4c5358225003e156402789a5086a0a2c2c9404f917a089413b8273038a0a2c1988037004a018a01bc191014e00da00fca6b044a22f42a7802f038a007c027802501ee0cc4031c30f006f00dc00d404f81a21234452831302560d240a78095065a045a00fc225003d00be2c682708057002c0a6800f05a2099a007c00114d6002c45e806d007e05d40d084bb02dd002e0058519000208940058571009e003c01a823100c216fc16b817b117a018c015812d062d00ae0078063030e0004005804f046201841128571006a0b5c0de8521002a22f42788527005e031c2ce802b013e164423540638002002c0278521002a08942b8800f006a08c403085bf05ae06f40bd88bd13aa044407080e70052062415784d909e2149c19b839f0c2a02940f28587027e03fc0768809090e018c1234061844a22f447b80e509a100d6288819509160b840668100801f002c28c80010016013c2908015044a29bc535819309b600d40078061002a061c01740618ae202245358225117a149c2ce8275013e059c03082f500be0bea030c03100c20c1c49988f1016604ec46c400f94d6064c0c688bd059a0fec535818d032622f4166822509a203dc1648a6f0a4215c415b85b9001e08ac2c382750a4e134c234809f0fda017c19d840500fa02fc05681e080fb29ac0e981cf028100d6000800b009e148400a822514de29ac0c981870ae222f4278807d0cbe022404c80ff01da00d455084870bce17742e58063086213da017c0ff01da018c017409b88c62a8204cc5270b3a09d404f82f502ce017c08b833701aa1312044c225117a128c01082a7031501f61128a6b0326063445e82cd0985013e0058001044a013c16b801900eb141402bc001044a15c445e812301c2039c0c48559139a009c29080b4803315c40008225091600642ac812301ae0fac29c80b4809f002c025c00114d6000400c803f02ea148401dc2250112203200cc0010ae2089424581910ab2148400bc80d01622692005c001044a22f401d850900160b5c07580e1046205ec0e18029002a005c050844f0032012c02784ed00622a4c030898b02be01d404c898d0a3a0d72027c2d7037a0ef403e875b04e6) (ReplayFast.packedGroup 5 0x1564138828901a2003c45e8521002e104408b805b0bf202bc032400d8022003c00585730002089445e817b038606fc0de801903e2142407580e1003e005406780f1110625d415782a9091e10340a4805b0eb609cc00689d503a6073c0ea8589089e0dec1dd809709d220b435d400d820a003200cc001002206f40df81c3001e002c2b98225117a29ac537819303a600641c3851d014214f400e82a907520f9407d80db13ea006c174401d94c6113c0b6837a8033004400081c303e2005453581d30326089453781bd037e003c0058573117a006434182dd0052154c07d89f509e200c400d8a1b003a119402d8413004202e40418601043601644c74021822e001e2b48006803b154c2b98242803729bc46682ce80330004112801114de070c0f8801514d6073c0e98193117606fc0bd800b0ae622f406d80290d760f8c00c810b0019006627481b3027a186a008c00103e2004409b4017825600940688573002e00cc02f805a80230004112801904ee07c40058573117a00441f081270ab214840c0848d0d020d2c05b870c8023089445e82d7002200fa00cc001003207c409b40198a2e0062008c48d0021006600081f1026e14840008225001609e40e380190ae622f400e855307ca0e34073869314d613a41d4803900360cf419c82fd152e0c7405e8116803700c400d818e803b000411282f30031006e51a833e803300041b6800b0ae609bc00585730b25003e00585730002089445e8a2f08b60a2c00785090402005c147827708b628bc2b981c3037e00641cd82af0b5a133c1c6401987fa1032007c00b000222f4020801900d2003a00cc1e90015003e000800b145e0a2c22d8573044a003c13b8017934a0344208400f8002002c517828b044a229c45e845b04da003c23582f501be0c7423f89d70b4604244ea400f8016000445e822500820f3c2da8883034e002c00088bd05be112c2c3837d08b628bc11284ef157629742078031004201c40c780b91419002e00081f10016003c00a802700e5002e00088bd002e00640c9800b031a019c112845914a2110c024843903aa00a41a6801a803300044ea8a6b0016003c091810f00a6056200bc137001f003c0058001044a005c52b8507024e04bc00e81930031007601e8a6a802f002c0978027003a01cc2908017001e00b200ec01d0a021494000800b010222f40a882f502fd009e083800a803b1c34005868f015100660008225117a184c0c08018802f003c0058001044a27545358123021e0444029801d0a02086400b82710512148427481ad004e05140b04027843213a40d681450099007600088bd14d6039c07081810246)) (q (ReplayFast.packedGroup 4 0xf5c10b40038006146400081fb000d000e000825904a2088c00180070a5203f434180090016125c11d85db000a13d2005c003000e000429480fd03460964005800d0c7e066a005c0010446000c003852904a203f400482591022191c00283590bb613d2004c45b0935001e000865301d6094400340038002096442980010aea088c004800b09d200343038173000a2a74001808f013a03e41d488890189002e004800d032222d2004c00104b209442ba8223049e08bc129828d001603ac0738103001213a4006800f031a029c06282a9024a0ea42898aa8801f00042ba822304b2094c08180e701d6094410c84d7141220b44e6822d02f10026000825900120944377400d8c8e0002005c6530001001e037877a8003002c2b98001044a22f4008800707c211840068093081a0abc23c400d8a1229ac0c68573044a22f402e84570051001e0088001044a22f4006827704e2234c16b80d1051204ac00980070a3a1434109809f03c201dc0464007800208940058573002200344698277134a0b5c0bb88bb02560094009802304e20a245018a6f01a2003c20088bd002e005406d807f09e200c400d82e910061f7c15e895512c22444478817103de06ec2e185b301e624cc089808b000d005e000800d02ee089416b82770022234c0058573134a) (ReplayFast.packedGroup 0 0x15bc000857504b2000c45e82871092275445d815710360e14093817301ce)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16552 : (runProg 6 (evenMask 217) (s16552,get4 s16552 0) p16552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h52 h54 h64 h76 h84 h90 h94 h108 h119 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u14 Z1510 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1516 14) 30) 62)
  have u22 := (R u62 (R u30 (R u14 Z1520 14) 30) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s16552 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5639 u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u119 (R u71 Z1174 71) 119),Z2189,Z3823⟩,⟨⟨(R u7 Z317 7),Z6759,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u127 Z1586 127),(R (R Z2506 u108 108) u128 128),Z4554⟩,⟨⟨(R u76 Z573 76),Z7220,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1802,(R u126 Z2800 126),(R (R Z5237 u22 22) u32 32)⟩,⟨⟨(R u65 Z854 65),(R (R Z7761 u28 28) u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1975,(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z5523 u29 29)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5696,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1235,(R u44 Z2248 44),(R (R Z4122 u22 22) u84 84)⟩,⟨⟨(R u7 Z336 7),Z6831,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1659,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4700⟩,⟨⟨Z599,(R (R Z7360 u28 28) u52 52),Z599,Z599⟩,Z1831,(R u127 (R u119 Z2862 119) 127),(R Z5429 u29 29)⟩,⟨Z940,Z2041,Z3372,(R Z5564 u29 29)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5786,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z2347 u125 125),Z4342⟩,⟨⟨Z386,Z6875,Z386,Z386⟩,Z1734,(R Z2637 u52 52),(R Z5131 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7520 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1879,Z2923,Z5464⟩,⟨Z1056,Z2075,Z3509,(R Z5595 u32 32)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5850,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u90 (R u76 Z1432 76) 90),(R u127 Z2439 127),(R Z4424 u32 32)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z7058 u28 28),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,Z1758,Z2700,(R Z5176 u84 84)⟩,⟨⟨(R u76 Z790 76),(R Z7665 u52 52),(R u76 Z790 76),(R u76 Z790 76)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3022 57),Z5492⟩,⟨(R Z1126 u94 94),(R u121 Z2121 121),Z3738,(R Z5617 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5650 u32 32),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1210,Z2230,Z3830⟩,⟨⟨(R u71 Z321 71),Z6786,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u127 Z1594 127),(R u57 Z2518 57),Z4592⟩,⟨⟨(R u76 Z578 76),(R Z7250 u28 28),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1814,(R u126 Z2809 126),(R (R Z5242 u22 22) u32 32)⟩,⟨⟨(R Z887 u22 22),Z7800,(R Z887 u22 22),(R Z887 u22 22)⟩,(R u7 Z1990 7),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5527 u29 29)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5741,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 (R u90 Z1271 90) 121),(R u44 Z2256 44),(R Z4168 u84 84)⟩,⟨⟨(R u7 Z343 7),(R Z6841 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u65 Z1695 65),Z2590,(R (R Z5071 u22 22) u84 84)⟩,⟨⟨(R Z646 u78 78),(R Z7421 u52 52),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1848,(R u127 (R u119 Z2869 119) 127),(R Z5434 u32 32)⟩,⟨(R Z966 u84 84),Z2057,Z3386,(R Z5570 u29 29)⟩⟩,⟨⟨⟨Z88,Z5796,Z88,Z88⟩,(R Z1364 u28 28),(R u126 Z2386 126),Z4364⟩,⟨⟨(R u65 Z415 65),Z6910,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1743,(R u119 Z2645 119),(R Z5141 u84 84)⟩,⟨⟨(R u7 Z720 7),Z7581,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1903,(R u57 Z2946 57),Z5468⟩,⟨Z1070,Z2079,Z3613,(R Z5601 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1484,Z2449,(R Z4434 u32 32)⟩,⟨⟨(R u76 Z481 76),Z7121,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1762,(R Z2714 u84 84),(R Z5190 u84 84)⟩,⟨⟨(R u76 Z803 76),Z7705,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1957,(R u127 (R u121 Z3045 121) 127),(R (R Z5510 u29 29) u32 32)⟩,⟨(R u7 Z1132 7),(R u121 Z2128 121),Z3776,(R Z5621 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5665,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1223,(R Z2238 u108 108),Z3859⟩,⟨⟨(R u71 Z326 71),Z6798,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1600,(R u121 Z2542 121),Z4614⟩,⟨⟨(R u76 Z586 76),(R Z7270 u52 52),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1818,(R u126 Z2816 126),(R Z5270 u22 22)⟩,⟨⟨(R u90 Z899 90),(R Z7821 u52 52),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u71 Z2012 71),(R u127 (R u119 Z3257 119) 127),(R Z5542 u29 29)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5755,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 Z1279 121),(R (R Z2320 u46 46) u61 61),(R (R Z4200 u22 22) u29 29)⟩,⟨⟨(R u71 Z363 71),Z6857,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1703 65),(R Z2607 u122 122),(R (R Z5113 u29 29) u84 84)⟩,⟨⟨(R u14 Z653 14),Z7461,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1860,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z5438 u32 32)⟩,⟨Z973,Z2067,Z3422,(R Z5587 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5812,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1390,Z2401,(R Z4382 u29 29)⟩,⟨⟨(R u65 Z424 65),(R Z6969 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1750,(R u119 Z2652 119),(R Z5148 u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R Z7595 u28 28) u52 52),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1919,(R u121 Z2957 121),Z5474⟩,⟨Z1105,Z2083,Z3651,(R Z5608 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6740,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1495 u94 94) u125 125),(R u44 Z2472 44),(R Z4444 u32 32)⟩,⟨⟨(R Z514 u12 12),(R Z7150 u52 52),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1773,(R Z2718 u84 84),(R (R Z5223 u22 22) u29 29)⟩,⟨⟨(R u1 Z823 1),(R Z7736 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1965,(R u127 (R u121 Z3055 121) 127),(R (R Z5514 u29 29) u32 32)⟩,⟨(R u71 Z1158 71),(R (R Z2161 u46 46) u58 58),Z3784,(R Z5627 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5673,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1230 u84 84),(R u44 Z2243 44),Z3866⟩,⟨⟨(R u71 Z330 71),Z6810,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1653 u94 94),(R u121 Z2550 121),Z4658⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z7281 u52 52),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,(R u44 Z1823 44),(R u127 (R u119 Z2856 119) 127),(R (R Z5418 u29 29) u32 32)⟩,⟨⟨(R u90 Z910 90),(R Z7835 u52 52),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u71 Z2021 71),Z3335,(R Z5549 u29 29)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5772,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z1328 90),(R Z2342 u125 125),(R Z4226 u22 22)⟩,⟨⟨(R u71 Z367 71),Z6863,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1723,(R Z2612 u122 122),(R (R Z5120 u32 32) u84 84)⟩,⟨⟨(R u30 (R u14 Z660 14) 30),Z7494,(R u30 (R u14 Z660 14) 30),(R u30 (R u14 Z660 14) 30)⟩,(R Z1868 u108 108),(R u119 Z2914 119),Z5444⟩,⟨Z1023,Z2071,Z3430,(R Z5591 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 (R u76 Z1423 76) 90),(R u127 Z2430 127),(R Z4408 u29 29)⟩,⟨⟨(R u65 Z431 65),(R Z7014 u52 52),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1754,Z2663,(R Z5158 u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z7616 u52 52),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1924,(R (R (R u121 Z2964 121) u122 122) u125 125),Z5481⟩,⟨Z1115,(R u121 Z2112 121),Z3708,(R Z5612 u32 32)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z6746 u52 52),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1553,(R (R Z2501 u108 108) u128 128),(R Z4462 u32 32)⟩,⟨⟨(R u76 Z522 76),(R Z7186 u52 52),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1793,(R u119 Z2748 119),(R (R Z5231 u22 22) u29 29)⟩,⟨⟨(R u65 Z847 65),(R (R Z7746 u28 28) u52 52),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1971,(R u121 Z3059 121),(R (R Z5518 u29 29) u32 32)⟩,⟨(R u71 Z1167 71),(R (R Z2185 u108 108) u122 122),Z3801,(R Z5633 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5641 u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u119 (R u71 Z1175 71) 119),(R u44 Z2194 44),Z3827⟩,⟨⟨(R u71 Z318 71),(R Z6762 u52 52),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u127 Z1588 127),Z2507,Z4562⟩,⟨⟨(R u76 Z574 76),(R Z7236 u52 52),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1805,(R u126 Z2803 126),(R (R Z5238 u22 22) u32 32)⟩,⟨⟨(R u65 Z856 65),Z7769,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1976,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z5524 u29 29)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5715,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u90 Z1265 90) 121),(R u44 Z2250 44),(R Z4142 u84 84)⟩,⟨⟨(R u7 Z337 7),Z6832,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u65 Z1689 65),(R (R (R Z2582 u52 52) u54 54) u58 58),Z4704⟩,⟨⟨Z637,(R Z7375 u52 52),Z637,Z637⟩,(R u44 Z1833 44),(R u127 (R u119 Z2865 119) 127),(R Z5431 u32 32)⟩,⟨Z958,Z2042,Z3373,(R Z5566 u29 29)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5789,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1341,(R u126 Z2377 126),Z4348⟩,⟨⟨Z387,(R Z6876 u52 52),Z387,Z387⟩,Z1739,(R u119 Z2640 119),(R Z5132 u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z7529 u28 28) u52 52),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1898,(R Z2930 u128 128),Z5465⟩,⟨Z1058,Z2076,Z3521,(R Z5596 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5855,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u90 Z1433 90),(R u127 Z2441 127),(R Z4428 u32 32)⟩,⟨⟨(R u76 Z470 76),(R Z7072 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1759,Z2703,(R Z5181 u84 84)⟩,⟨⟨(R u76 Z791 76),(R Z7690 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1951,(R u57 Z3032 57),Z5497⟩,⟨(R Z1127 u94 94),(R u121 Z2123 121),Z3756,(R Z5618 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5661,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1212,Z2235,Z3835⟩,⟨⟨(R u71 Z322 71),Z6788,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u127 Z1595 127),(R u121 Z2535 121),Z4594⟩,⟨⟨(R u76 Z580 76),(R Z7252 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1815,(R u126 Z2812 126),(R (R Z5243 u22 22) u32 32)⟩,⟨⟨(R Z888 u26 26),(R Z7801 u52 52),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u7 Z1992 7),(R u127 (R u119 Z3254 119) 127),(R Z5528 u29 29)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5745,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1274 121),(R u44 Z2259 44),(R Z4180 u84 84)⟩,⟨⟨(R u7 Z344 7),(R Z6843 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u65 Z1698 65),Z2598,(R (R (R Z5102 u29 29) u32 32) u84 84)⟩,⟨⟨(R Z647 u78 78),(R Z7442 u52 52),(R Z647 u78 78),(R Z647 u78 78)⟩,Z1850,(R u119 Z2874 119),(R Z5435 u32 32)⟩,⟨(R Z967 u84 84),Z2059,Z3388,(R Z5575 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5800,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1379,(R u126 Z2388 126),(R (R Z4372 u29 29) u32 32)⟩,⟨⟨(R u65 Z418 65),(R Z6915 u52 52),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1744,(R u119 Z2646 119),(R Z5142 u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z7586 u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1905,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5470⟩,⟨Z1072,Z2080,Z3641,(R Z5602 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6723,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1485,Z2454,(R Z4438 u32 32)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z7126 u52 52),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,Z1763,(R Z2715 u84 84),(R (R Z5208 u22 22) u29 29)⟩,⟨⟨Z804,Z7713,Z804,Z804⟩,Z1961,(R u121 Z3046 121),(R (R Z5511 u29 29) u32 32)⟩,⟨(R u7 Z1135 7),Z2131,Z3778,(R Z5623 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1224,(R Z2239 u108 108),Z3860⟩,⟨⟨(R u71 Z327 71),Z6799,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1638,(R u121 Z2544 121),Z4624⟩,⟨⟨(R u76 Z589 76),Z7272,(R u76 Z589 76),(R u76 Z589 76)⟩,Z1819,(R u126 Z2818 126),(R Z5277 u22 22)⟩,⟨⟨(R u90 Z907 90),Z7824,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u119 (R u71 Z2013 71) 119),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z5544 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5759,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2325,(R (R Z4204 u22 22) u32 32)⟩,⟨⟨(R u71 Z364 71),Z6858,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1704 65),(R Z2608 u122 122),(R (R Z5117 u32 32) u84 84)⟩,⟨⟨(R u14 Z654 14),(R Z7466 u52 52),(R u14 Z654 14),(R u14 Z654 14)⟩,Z1863,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5439 u32 32)⟩,⟨Z976,Z2068,Z3425,(R Z5588 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1391,Z2402,(R Z4384 u29 29)⟩,⟨⟨(R u65 Z427 65),(R Z6990 u52 52),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1751,(R u119 Z2656 119),(R Z5150 u84 84)⟩,⟨⟨(R u71 Z739 71),Z7605,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1920,(R u121 Z2961 121),Z5475⟩,⟨Z1108,(R u57 Z2086 57),Z3672,(R Z5609 u32 32)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z6741,(R Z270 u22 22),(R Z270 u22 22)⟩,(R (R Z1496 u94 94) u125 125),Z2482,(R Z4446 u32 32)⟩,⟨⟨(R Z515 u12 12),Z7153,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1787,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z5225 u22 22) u29 29)⟩,⟨⟨(R u65 Z840 65),(R Z7741 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1966,(R u127 (R u121 Z3056 121) 127),(R (R Z5515 u29 29) u32 32)⟩,⟨(R u71 Z1161 71),Z2171,Z3786,(R Z5628 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5678,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1231 u84 84),(R u44 Z2244 44),Z3868⟩,⟨⟨(R u71 Z331 71),Z6811,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1654 u94 94) u128 128),(R u121 Z2551 121),Z4662⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z7297 u28 28),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,Z1825,(R u119 Z2857 119),(R Z5419 u29 29)⟩,⟨(R Z913 u84 84),(R u119 (R u71 Z2022 71) 119),Z3351,(R Z5551 u29 29)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5777,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z2344 u125 125),(R Z4316 u29 29)⟩,⟨⟨(R u71 Z368 71),Z6864,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1724,Z2613,(R (R Z5125 u32 32) u84 84)⟩,⟨⟨(R u14 Z663 14),(R Z7499 u52 52),(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1869 u108 108),Z2916,Z5446⟩,⟨(R (R Z1044 u22 22) u29 29),Z2072,Z3489,(R Z5592 u32 32)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5841,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u90 Z1424 90),(R u127 Z2433 127),(R Z4414 u29 29)⟩,⟨⟨Z436,Z7017,Z436,Z436⟩,Z1755,Z2693,(R Z5163 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z7625 u52 52),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1925,Z3018,Z5483⟩,⟨Z1121,(R u121 Z2115 121),Z3712,(R Z5613 u32 32)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z6751,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1581,(R (R Z2503 u108 108) u128 128),Z4478⟩,⟨⟨(R u76 Z523 76),Z7195,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1794,(R u119 Z2757 119),(R (R Z5233 u22 22) u29 29)⟩,⟨⟨(R u65 Z849 65),(R Z7749 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1972,(R u121 Z3060 121),(R (R Z5519 u29 29) u32 32)⟩,⟨(R u71 Z1169 71),(R (R Z2186 u108 108) u122 122),Z3803,(R Z5634 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5645 u32 32),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1182,(R u44 Z2196 44),Z3828⟩,⟨⟨(R u71 Z319 71),Z6772,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u127 Z1589 127),(R u57 Z2509 57),Z4582⟩,⟨⟨(R u76 Z575 76),Z7241,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1808,(R u126 Z2806 126),(R (R Z5240 u22 22) u32 32)⟩,⟨⟨Z859,(R Z7780 u52 52),Z859,Z859⟩,(R u7 Z1981 7),(R (R Z3121 u108 108) u122 122),(R Z5525 u29 29)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5723,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u90 Z1268 90) 121),(R u44 Z2253 44),(R Z4154 u84 84)⟩,⟨⟨(R u7 Z339 7),(R Z6837 u52 52),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1692 65),(R (R Z2585 u54 54) u58 58),(R (R (R Z5059 u22 22) u29 29) u84 84)⟩,⟨⟨Z641,(R Z7381 u52 52),Z641,Z641⟩,(R u44 Z1836 44),(R u127 (R u119 Z2866 119) 127),(R Z5432 u32 32)⟩,⟨Z961,Z2044,Z3382,(R Z5567 u29 29)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5791,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1358,(R u126 Z2380 126),Z4352⟩,⟨⟨(R u1 Z389 1),(R Z6881 u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1740,Z2642,(R Z5136 u84 84)⟩,⟨⟨(R u7 Z716 7),Z7547,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1899,(R u57 Z2940 57),Z5466⟩,⟨Z1064,Z2077,Z3550,(R Z5598 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u90 (R u76 Z1436 76) 90),(R u127 Z2444 127),(R Z4430 u32 32)⟩,⟨⟨(R u90 Z476 90),Z7100,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1760,Z2704,(R Z5185 u84 84)⟩,⟨⟨(R u76 Z801 76),(R Z7692 u28 28),(R u76 Z801 76),(R u76 Z801 76)⟩,Z1953,(R u57 Z3033 57),Z5501⟩,⟨(R Z1128 u94 94),(R u121 Z2125 121),Z3763,(R Z5619 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5663,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1217,(R Z2236 u108 108),Z3854⟩,⟨⟨(R u71 Z324 71),(R Z6791 u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u127 Z1597 127),(R u121 Z2538 121),Z4602⟩,⟨⟨(R u76 Z583 76),(R (R Z7255 u28 28) u52 52),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1816,(R u126 Z2813 126),(R (R Z5245 u22 22) u32 32)⟩,⟨⟨(R u90 Z895 90),(R Z7806 u52 52),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u71 Z2007 71),(R u127 (R u119 Z3255 119) 127),(R Z5530 u29 29)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5753,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1276 121),(R (R Z2316 u46 46) u61 61),(R Z4182 u84 84)⟩,⟨⟨(R u71 Z361 71),(R (R Z6846 u28 28) u52 52),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1700 65),Z2599,(R (R Z5105 u29 29) u84 84)⟩,⟨⟨(R Z649 u78 78),(R Z7448 u28 28),(R Z649 u78 78),(R Z649 u78 78)⟩,Z1854,Z2878,(R Z5436 u32 32)⟩,⟨(R Z968 u84 84),Z2061,Z3413,(R Z5579 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5805,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1388,(R u126 Z2391 126),(R Z4376 u29 29)⟩,⟨⟨(R u65 Z421 65),(R Z6922 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1746,Z2647,(R Z5145 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z7590 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1908,(R u121 Z2955 121),Z5471⟩,⟨Z1075,Z2081,Z3645,(R Z5604 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6724,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1487,(R u44 Z2459 44),(R Z4440 u32 32)⟩,⟨⟨(R u90 Z486 90),(R Z7130 u28 28),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1764,(R Z2716 u84 84),(R (R Z5209 u22 22) u32 32)⟩,⟨⟨(R Z808 u78 78),Z7715,(R Z808 u78 78),(R Z808 u78 78)⟩,Z1962,(R u121 Z3047 121),(R (R Z5512 u29 29) u32 32)⟩,⟨(R u7 Z1137 7),Z2136,Z3780,(R Z5625 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5670,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1228,(R Z2240 u108 108),Z3861⟩,⟨⟨(R u71 Z328 71),(R Z6804 u52 52),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1640,(R u121 Z2547 121),Z4650⟩,⟨⟨(R u76 Z593 76),Z7273,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u44 Z1820 44),Z2821,(R Z5278 u22 22)⟩,⟨⟨(R u90 Z908 90),(R Z7825 u52 52),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u71 Z2016 71),Z3319,(R Z5546 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5766,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u90 Z1316 90),Z2334,(R Z4214 u22 22)⟩,⟨⟨(R u71 Z365 71),Z6860,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1706,(R Z2610 u122 122),(R (R Z5118 u32 32) u84 84)⟩,⟨⟨(R u14 Z657 14),(R Z7472 u52 52),(R u14 Z657 14),(R u14 Z657 14)⟩,(R Z1865 u108 108),(R u119 Z2910 119),(R Z5440 u32 32)⟩,⟨Z982,Z2069,Z3427,(R Z5589 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1392,Z2428,(R Z4392 u29 29)⟩,⟨⟨(R u65 Z428 65),(R Z6996 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1752,(R u119 Z2657 119),(R Z5151 u84 84)⟩,⟨⟨(R u71 Z740 71),(R Z7610 u52 52),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1921,(R u121 Z2962 121),Z5476⟩,⟨Z1109,(R u57 Z2089 57),Z3675,(R Z5610 u32 32)⟩⟩,⟨⟨⟨Z285,Z6743,Z285,Z285⟩,(R (R Z1497 u94 94) u125 125),Z2489,(R Z4448 u32 32)⟩,⟨⟨(R Z518 u12 12),Z7155,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1790,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R Z5229 u22 22) u29 29)⟩,⟨⟨(R u65 Z843 65),(R Z7742 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1968,(R u127 (R u121 Z3057 121) 127),(R (R Z5516 u29 29) u32 32)⟩,⟨(R u71 Z1163 71),Z2180,Z3787,(R Z5630 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5687,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1233 u84 84),(R u44 Z2245 44),Z3875⟩,⟨⟨(R u71 Z332 71),(R Z6816 u52 52),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1655 u94 94) u128 128),Z2556,Z4666⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z7341 u52 52),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,(R u44 Z1827 44),(R u127 (R u119 Z2859 119) 127),(R Z5421 u29 29)⟩,⟨Z926,(R u119 (R u71 Z2023 71) 119),Z3352,(R Z5552 u29 29)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5781,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z2345 u125 125),Z4334⟩,⟨⟨(R u71 Z369 71),Z6866,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1726,(R (R Z2634 u52 52) u55 55),(R Z5127 u84 84)⟩,⟨⟨(R u30 (R u14 Z669 14) 30),(R Z7512 u28 28),(R u30 (R u14 Z669 14) 30),(R u30 (R u14 Z669 14) 30)⟩,(R Z1870 u108 108),Z2917,Z5447⟩,⟨Z1051,Z2073,Z3498,(R Z5593 u32 32)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5845,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u76 Z1426 76),(R u127 Z2435 127),(R Z4416 u29 29)⟩,⟨⟨Z440,(R Z7020 u52 52),Z440,Z440⟩,Z1756,Z2695,(R Z5170 u84 84)⟩,⟨⟨(R u71 Z748 71),(R Z7630 u52 52),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1931,(R u57 Z3020 57),Z5489⟩,⟨(R Z1123 u94 94),(R u121 Z2117 121),Z3733,(R Z5614 u32 32)⟩⟩,⟨⟨⟨(R Z298 u78 78),Z6756,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1582,(R Z2504 u128 128),Z4486⟩,⟨⟨(R u76 Z529 76),Z7199,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1796,(R u119 Z2758 119),(R (R Z5235 u22 22) u32 32)⟩,⟨⟨(R u65 Z851 65),(R (R Z7752 u28 28) u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1973,Z3071,(R Z5521 u29 29)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z2187 u122 122),Z3805,(R Z5636 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5648 u32 32),(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1205 u22 22),(R u44 Z2198 44),Z3829⟩,⟨⟨(R u71 Z320 71),Z6785,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u127 Z1592 127),(R u57 Z2512 57),Z4590⟩,⟨⟨(R u76 Z577 76),(R Z7246 u52 52),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1813,(R u126 Z2807 126),(R (R Z5241 u22 22) u32 32)⟩,⟨⟨Z864,Z7798,Z864,Z864⟩,(R u7 Z1984 7),(R u126 Z3207 126),(R Z5526 u29 29)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5736,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u90 Z1270 90) 121),(R u44 Z2254 44),(R Z4162 u84 84)⟩,⟨⟨(R u7 Z340 7),(R Z6840 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1694 65),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z5060 u22 22) u32 32) u84 84)⟩,⟨⟨Z644,Z7416,Z644,Z644⟩,Z1847,(R u127 (R u119 Z2868 119) 127),(R Z5433 u32 32)⟩,⟨(R Z964 u84 84),Z2047,Z3385,(R Z5569 u29 29)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5794,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1363 u28 28),(R u126 Z2382 126),Z4360⟩,⟨⟨(R u1 Z392 1),(R Z6891 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1741,(R u119 Z2644 119),(R Z5138 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7578 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1902,(R u57 Z2945 57),Z5467⟩,⟨Z1067,Z2078,Z3572,(R Z5599 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u76 Z1439 76),(R u127 Z2446 127),(R Z4432 u32 32)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z7105 u52 52),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,Z1761,Z2713,(R Z5188 u84 84)⟩,⟨⟨(R u76 Z802 76),(R (R Z7695 u28 28) u52 52),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1956,(R u57 Z3034 57),(R (R Z5509 u29 29) u32 32)⟩,⟨Z1129,(R u121 Z2126 121),Z3775,(R Z5620 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5664,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1222,(R Z2237 u108 108),Z3858⟩,⟨⟨(R u71 Z325 71),(R Z6796 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u127 Z1598 127),(R u121 Z2541 121),Z4610⟩,⟨⟨(R u76 Z584 76),Z7265,(R u76 Z584 76),(R u76 Z584 76)⟩,Z1817,(R u126 Z2815 126),(R Z5268 u22 22)⟩,⟨⟨Z897,(R Z7810 u52 52),Z897,Z897⟩,(R u71 Z2010 71),(R u127 Z3256 127),(R Z5540 u29 29)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5754,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1277 121),(R (R Z2318 u46 46) u61 61),(R Z4184 u84 84)⟩,⟨⟨(R u71 Z362 71),Z6856,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1701 65),Z2602,(R (R Z5108 u29 29) u84 84)⟩,⟨⟨(R Z650 u78 78),(R (R Z7451 u28 28) u52 52),(R Z650 u78 78),(R Z650 u78 78)⟩,Z1857,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z5437 u32 32)⟩,⟨Z971,Z2064,Z3420,(R Z5582 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5809,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1389,(R Z2396 u78 78),(R Z4380 u29 29)⟩,⟨⟨(R u65 Z422 65),(R Z6936 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1749,(R u119 Z2651 119),(R Z5146 u84 84)⟩,⟨⟨(R u71 Z733 71),(R Z7592 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1914,(R u121 Z2956 121),Z5473⟩,⟨Z1103,Z2082,Z3647,(R Z5606 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6729 u52 52),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1490,(R u44 Z2461 44),(R Z4442 u32 32)⟩,⟨⟨Z493,(R Z7132 u28 28),Z493,Z493⟩,Z1765,(R Z2717 u84 84),(R (R (R Z5222 u22 22) u29 29) u32 32)⟩,⟨⟨(R u1 Z814 1),(R Z7716 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1963,(R u121 Z3048 121),(R (R Z5513 u29 29) u32 32)⟩,⟨(R u7 Z1141 7),(R u44 Z2151 44),Z3782,(R Z5626 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5672,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1229 u84 84),Z2241,Z3862⟩,⟨⟨(R u71 Z329 71),(R Z6808 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1649,(R u121 Z2548 121),Z4654⟩,⟨⟨(R (R u76 Z594 76) u108 108),(R Z7276 u52 52),(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1822,(R u127 (R u119 Z2853 119) 127),(R Z5285 u22 22)⟩,⟨⟨Z909,(R Z7830 u52 52),Z909,Z909⟩,(R u119 (R u71 Z2019 71) 119),Z3326,(R Z5548 u29 29)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5768,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1322 90),Z2339,(R Z4218 u22 22)⟩,⟨⟨(R u71 Z366 71),(R Z6861 u52 52),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1712,(R Z2611 u122 122),(R (R Z5119 u32 32) u84 84)⟩,⟨⟨(R u30 (R u14 Z658 14) 30),(R Z7491 u28 28),(R u30 (R u14 Z658 14) 30),(R u30 (R u14 Z658 14) 30)⟩,(R Z1866 u108 108),(R u119 Z2911 119),(R Z5441 u32 32)⟩,⟨(R (R Z992 u28 28) u52 52),Z2070,Z3428,(R Z5590 u32 32)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z1421 90),Z2429,(R Z4400 u29 29)⟩,⟨⟨(R u65 Z430 65),(R (R Z6999 u28 28) u52 52),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1753,(R u119 Z2658 119),(R Z5155 u84 84)⟩,⟨⟨(R u71 Z742 71),Z7613,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1923,(R u121 Z2963 121),Z5479⟩,⟨Z1114,(R u57 Z2095 57),Z3677,(R Z5611 u32 32)⟩⟩,⟨⟨⟨Z289,Z6745,Z289,Z289⟩,(R (R Z1498 u94 94) u125 125),Z2495,(R Z4456 u32 32)⟩,⟨⟨(R u76 Z520 76),(R Z7156 u52 52),(R u76 Z520 76),(R u76 Z520 76)⟩,Z1792,(R (R Z2744 u54 54) u61 61),(R (R Z5230 u22 22) u29 29)⟩,⟨⟨(R u65 Z845 65),(R Z7743 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1969,(R u121 Z3058 121),(R (R Z5517 u29 29) u32 32)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z2183 u108 108) u122 122),Z3789,(R Z5632 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5691,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1234 u84 84),(R u44 Z2247 44),Z3881⟩,⟨⟨(R u71 Z333 71),(R Z6829 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1658 u94 94) u128 128),Z2560,Z4676⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z7357 u28 28),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,(R u44 Z1829 44),(R u127 (R u119 Z2860 119) 127),(R Z5424 u29 29)⟩,⟨Z938,Z2030,Z3357,(R Z5557 u29 29)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5784,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z2346 u125 125),Z4340⟩,⟨⟨(R u71 Z370 71),(R Z6867 u52 52),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1729,(R (R Z2635 u52 52) u55 55),(R Z5128 u84 84)⟩,⟨⟨(R u7 Z707 7),Z7515,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1871,Z2920,Z5452⟩,⟨Z1054,Z2074,Z3505,(R Z5594 u32 32)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5848,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u76 Z1430 76),(R u127 Z2437 127),(R Z4422 u32 32)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z7046,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,Z1757,Z2697,(R Z5175 u84 84)⟩,⟨⟨(R u71 Z751 71),(R Z7647 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z3021 57),Z5491⟩,⟨(R Z1124 u94 94),(R u121 Z2119 121),Z3735,(R Z5615 u32 32)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6757,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u127 Z1583 127),(R (R Z2505 u108 108) u128 128),Z4548⟩,⟨⟨Z545,Z7208,Z545,Z545⟩,Z1799,(R Z2770 u125 125),(R (R Z5236 u22 22) u32 32)⟩,⟨⟨(R u65 Z853 65),(R Z7754 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1974,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5522 u29 29)⟩,⟨(R u71 Z1172 71),(R (R Z2188 u108 108) u122 122),Z3806,(R Z5638 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16552 ok16552)
