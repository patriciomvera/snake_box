import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s35143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 1008911880453062800) (lf 126456051843126) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12953575601) (lf 8855301945472603127860) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 9371972926716181774420) (lf 15369789635) (lf 15369789635))) (node (node (lf 13490069641) (lf 3539301) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 131956831289446) (lf 1400875) (lf 1400875)) (node (lf 13893165251) (lf 8855301946572114755638) (lf 13893165251) (lf 13893165251)) (node (lf 131407411765419) (lf 1071957875511640072) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715081) (lf 16644137080) (lf 10805715081) (lf 10805715081)) (node (lf 16174817457) (lf 8412670146501176623132) (lf 16174817457) (lf 16174817457)) (node (lf 13758922892) (lf 8412670162993851039802) (lf 13758922892) (lf 13758922892)) (node (lf 811091) (lf 101165405175834) (lf 811091) (lf 811091))) (node (node (lf 8043618172539944263818) (lf 1116998270033264704) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 1008916279237279816) (lf 16711688377) (lf 16711688377)) (node (lf 8120967253) (lf 9150639008433912496192) (lf 8120967253) (lf 8120967253)) (lf 3449251))) (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 116561118134336) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 9371864822732938641460) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 9150639022727563657306) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 1116987276057837596) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729796874309) (lf 9371864823832450269238) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 7010429357724455305228) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013756563) (lf 123156845821963) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 9150611967044938924060) (lf 12282388627) (lf 12282388627)) (node (lf 16040714439) (lf 9371972912422530613306) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 882806693175001126) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537361549) (lf 1117015862219309152) (lf 10537361549) (lf 10537361549)) (node (lf 1581243) (lf 1144030865128407124) (lf 1581243) (lf 1581243)) (node (lf 122610245001371) (lf 9371927884122838220872) (lf 122610245001371) (lf 122610245001371)) (lf 3211535))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 139651399532616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 8634085131775761973300) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 9371981942711529554020) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 7527091322972686172188) (lf 7449468971) (lf 7449468971)) (node (lf 1663051) (lf 9150593966940080570422) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 7453205258689818394636) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 810733704834072708) (lf 1035926877187244039) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307680295) (lf 1035926881885274164) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698586323) (lf 9371846814931498893376) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 104465953521726) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 12215222326) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956087) (lf 1117024660526923888) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382577569822) (lf 8855491107652069310536) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3162395))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 11879637157) (lf 126458467762266) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 7379535399074901999670) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 855771897982861344) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695919) (lf 12214951990) (lf 1695919) (lf 1695919)) (node (lf 62126769446929) (lf 7379562406379015110684) (lf 62126769446929) (lf 62126769446929)) (node (lf 8634004080183119200394) (lf 8265006138411358617658) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856913457) (lf 828755799856988180) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819742003734659206) (lf 864793392365174842) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322663) (lf 1144014372453990454) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112082825364) (lf 8855419045659984740416) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310388927) (lf 8781532989073698357310) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 53330676293661) (lf 116560312827956) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200551866543) (lf 7379535397975390371892) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338129) (lf 9371981929517390020684) (lf 6510338129) (lf 6510338129)) (lf 3227943)))) (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 139650191573046) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 7822320306140008218676) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 9150639019429028773972) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3342697) (lf 352267) (lf 352267)) (node (lf 10994736881380318601226) (lf 136355548954736) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 130857655943338) (lf 882780300735184904) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1204243) (lf 819740897712504839) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9371900838335818137628) (lf 1466419) (lf 1466419)) (node (lf 6376005711) (lf 9371900854828492554298) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 855785095008075808) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236565) (lf 1008916276754251848) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 1117002670294368328) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 189124053729352) (lf 8265060189303468556360) (lf 189124053729352) (lf 189124053729352)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 126456722931776) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 8486457135990288580660) (lf 14161633475) (lf 14161633475)) (node (lf 125909249589412) (lf 8855464099248444571744) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046286980976582794) (lf 3252619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11611234445) (lf 7379508363183486566428) (lf 11611234445) (lf 11611234445)) (node (lf 57729259970569) (lf 8486457137089800208438) (lf 57729259970569) (lf 57729259970569)) (node (lf 110620845065368920025317422) (lf 666609716033650700) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004465171) (lf 131952939196528) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482805) (lf 9371981903129110954012) (lf 1482805) (lf 1482805)) (node (lf 62127843418185) (lf 9150639005135377612858) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800631) (lf 999900283486847014) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537312397) (lf 102265050841116) (lf 10537312397) (lf 10537312397)) (node (lf 1581237) (lf 1053965469650600032) (lf 1581237) (lf 1581237)) (node (lf 120410617757850) (lf 8855446071655795523656) (lf 120410617757850) (lf 120410617757850)) (lf 3326223))) (node (node (node (lf 4630683653) (lf 3211601) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 126457528238156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 8855464075059188760628) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 9372026978707803340900) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8486322014807327686684) (lf 11879702699) (lf 11879702699)) (node (lf 99739700883462732043010058) (lf 8855464076158700388406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773485263) (lf 101164465848332) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230220957683957892) (lf 1080962874132037643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11437512784544503578646) (lf 1144013272942362676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728707) (lf 9150503900445091135552) (lf 1728707) (lf 1728707)) (node (lf 16712122552) (lf 108863999836230) (lf 16712122552) (lf 16712122552))) (node (node (lf 14966595743) (lf 13691617356) (lf 14966595743) (lf 14966595743)) (node (lf 69823216672815) (lf 7084369478396991160372) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 9372062992111659581512) (lf 15101321423) (lf 15101321423)) (lf 3326235))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (node (lf 11879637129) (lf 125359358771296) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167501956) (lf 8264979114614571089974) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 5460866824533992112136) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 13422878792) (lf 2214731789) (lf 2214731789)) (node (lf 11216124835161333678096) (lf 8855301932278463594524) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1679437) (lf 9150449853951027707962) (lf 1679437) (lf 1679437)) (node (lf 1657386792662138928) (lf 101165002522644) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 85231410240267290920763402) (lf 1035930178205564986) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925158) (lf 1144016571477246010) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14161600663) (lf 8634085138372831739968) (lf 14161600663) (lf 14161600663)) (node (lf 140204243271870) (lf 909831585313407038) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 87046201075363972919820304) (lf 126455917625396) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7084410014100092207262) (lf 8486340042399976734772) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401457250336) (lf 8412697198885266473044) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162411)))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 8855337974269622157364) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 8412724223781565628506) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3457387) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 837764099160358940) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 8855337975369133785142) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856929895) (lf 5534689831825006821388) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812127763) (lf 1116978478555529244) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 8412724189696705167388) (lf 3557187603) (lf 3557187603)) (node (lf 7449731147) (lf 8486511182484352008250) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 855771895499833376) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305635348) (lf 1080976068271767559) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325099) (lf 1053954474534322252) (lf 12819325099) (lf 12819325099)) (node (lf 52232909840411) (lf 8486457146985404858440) (lf 52232909840411) (lf 52232909840411)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3162439) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 112163608428616) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 8265123228703135580212) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 9371981940512506298464) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253969) (lf 3449251) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 8412526031313100505116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7047028745) (lf 9371900852629469298742) (lf 7047028745) (lf 7047028745)) (node (lf 132507192090855) (lf 828744804203675660) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182836931262867980292) (lf 900818886352863239) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1387172460461588500) (lf 9372026939125384740892) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 101553901283135817486237712) (lf 7527172407557188288576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040055) (lf 999900283755282474) (lf 2040055) (lf 2040055))) (node (node (lf 2214846487) (lf 123155772080156) (lf 2214846487) (lf 2214846487)) (node (lf 1482909) (lf 1053967668673855588) (lf 1482909) (lf 1482909)) (node (lf 53332690034719) (lf 8634103157169387765832) (lf 53332690034719) (lf 53332690034719)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 123159530176596) (lf 11745419427) (lf 11745419427)) (node (lf 125908377215173) (lf 9150620987438333214772) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 9150666050922397696102) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 3539327) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9371765730346996776988) (lf 11745452199) (lf 11745452199)) (node (lf 113813212455107) (lf 9371981917422762115126) (lf 113813212455107) (lf 113813212455107)) (node (lf 9372026984762366017742) (lf 7453178241490100633620) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1252017190627065862) (lf 1116991671687872523) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015777091751) (lf 918834391085056054) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 8486457142587358347328) (lf 1744981) (lf 1744981)) (node (lf 3113076) (lf 111063023288394) (lf 3113076) (lf 3113076))) (node (node (lf 12819095703) (lf 15436447846) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 8264961099116549947444) (lf 106115691372719) (lf 106115691372719)) (node (lf 140202833862815) (lf 9371900864724097204300) (lf 140202833862815) (lf 140202833862815)) (lf 3178785))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 12416491657) (lf 136354475212896) (lf 12416491657) (lf 12416491657)) (node (lf 12027736542807803314182) (lf 9150422830154240180278) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196226605860044872) (lf 828750301493461000) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 3288473609) (lf 14630871130) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 8412616103305648078876) (lf 16174686383) (lf 16174686383)) (node (lf 44535388872717) (lf 8486403096093294919738) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175186096) (lf 909828289865531414) (lf 16175186096) (lf 16175186096))) (node (node (lf 120407194837147) (lf 1116994971498381370) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653868811560468630) (lf 1035933478955040832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577519767) (lf 8486529200181396406336) (lf 16577519767) (lf 16577519767)) (node (lf 3162371) (lf 1071961172301643838) (lf 3162371) (lf 3162371))) (node (node (lf 106113677893777) (lf 139650057355316) (lf 106113677893777) (lf 106113677893777)) (node (lf 9371810785588483047582) (lf 7379562419573154644020) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101313184) (lf 8486511196778003169364) (lf 15101313184) (lf 15101313184)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277119) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 131953878499386) (lf 12013887651) (lf 12013887651)) (node (lf 6644392003) (lf 8265060178308352278580) (lf 6644392003) (lf 6644392003)) (node (lf 13134604255219359170628) (lf 8486529214475047567450) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1008900885000749084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028807) (lf 8265060179407863906358) (lf 7047028807) (lf 7047028807)) (node (lf 62129856897071) (lf 6124985642184786214924) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 109962706092039) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 9150593952646429409308) (lf 12148170915) (lf 12148170915)) (node (lf 13893198023) (lf 9371954898024021098554) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 101166076461092) (lf 958565) (lf 958565))) (node (node (lf 88521223397525) (lf 1008926172627337306) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276699) (lf 1035944474071318612) (lf 105015911276699) (lf 105015911276699)) (node (lf 1558297154224209946) (lf 8265123239698251857992) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3293511) (lf 872488965) (lf 872488965)) (node (lf 15369412773) (lf 125357748158536) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 9150566944242804670516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780423) (lf 9372063005305799114848) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385035) (lf 3375485) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 9371756723147742019612) (lf 4228259887) (lf 4228259887)) (node (lf 110514207752328) (lf 8412724203990356328502) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203907735783) (lf 7453178237092054122508) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283283) (lf 981883684142137396) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622741) (lf 918833291573428276) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 8412616123096857378880) (lf 6107603027) (lf 6107603027)) (node (lf 17114783927) (lf 882809992917844030) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228112411) (lf 131951865233436) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 1080990365949755494) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932669026382) (lf 8634112164368642523208) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3211609) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 131955623329876) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289221) (lf 9150666023434607001652) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 9372063010803357253738) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 1409163) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 8486340029205837201436) (lf 16040452263) (lf 16040452263)) (node (lf 129207314784459) (lf 9372026953419035902006) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762097385646) (lf 7010483405318030360596) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985488019) (lf 837769595577647158) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015642841255) (lf 1035927981396901942) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 9371900858127027437632) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640382) (lf 130854232637544) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (node (lf 140200686117023) (lf 8855256909476329340980) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587343) (lf 8855464088253328293964) (lf 17114587343) (lf 17114587343)) (lf 3326241))) (node (node (node (lf 1188989884648439812) (lf 3375461) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96768164659336) (lf 131956697071716) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007083520195) (lf 7822284278442500816950) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098538) (lf 855785093397463048) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436219409) (lf 15435874315) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 7822338307344378200092) (lf 106114751766673) (lf 106114751766673)) (node (lf 13758972100) (lf 8412634134196832010298) (lf 13758972100) (lf 13758972100)) (node (lf 958515) (lf 7010483408616565243930) (lf 958515) (lf 958515))) (node (node (lf 120409073901723) (lf 1026926277485690944) (lf 120409073901723) (lf 120409073901723)) (node (lf 136902151184567) (lf 1144019870012129344) (lf 136902151184567) (lf 136902151184567)) (node (lf 135254024700054) (lf 9371972915721065496640) (lf 135254024700054) (lf 135254024700054)) (lf 3252619)) (node (node (lf 1008894837821505680) (lf 112162400469046) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 175926223028272) (lf 8265006135112823734324) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181475939) (lf 9371954912317672259668) (lf 7181475939) (lf 7181475939)) (lf 3309873))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 128655075131446) (lf 1335331) (lf 1335331)) (node (lf 12953575585) (lf 9150449850652492824628) (lf 12953575585) (lf 12953575585)) (node (lf 15369789603) (lf 8855473099850629562452) (lf 15369789603) (lf 15369789603))) (node (node (lf 900799099506311300) (lf 3359079) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (node (lf 15503777987) (lf 9150449851752004452406) (lf 15503777987) (lf 15503777987)) (node (lf 129207851638955) (lf 7231979435594699227144) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456905) (lf 17046757502) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 8486457122796149047324) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 8486457139288823463994) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 1071941381092343834) (lf 811059) (lf 811059))) (node (node (lf 8043618171440365453450) (lf 1144019867797536832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1116998273120780468) (lf 1035937877001551944) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120868937) (lf 9150666030031676768320) (lf 8120868937) (lf 8120868937)) (lf 3482023))) (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 1315079680977813508) (lf 119859653066816) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13624729795) (lf 8043735278220454035508) (lf 13624729795) (lf 13624729795)) (node (lf 15369781444) (lf 9372063002007264231514) (lf 15369781444) (lf 15369781444))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1144008873822109724) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120437257) (lf 8043735279319965663286) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 7231790286609372577804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 126455381057638) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 9371972895929856196636) (lf 12550824099) (lf 12550824099)) (node (lf 16040845519) (lf 8855473085556978401338) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 891813892429758502) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223348365) (lf 1117021359777448042) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532085) (lf 1008926174841929818) (lf 1532085) (lf 1532085)) (node (lf 122060489244874) (lf 8412724213885960978504) (lf 122060489244874) (lf 122060489244874)) (lf 3244303))) (node (node (node (lf 2483134469) (lf 3457357) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 116561923440716) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 9150593965840568942644) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 8855491123045232099428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (node (lf 4228243495) (lf 7822239228152575868956) (lf 4228243495) (lf 4228243495)) (node (lf 50033081294923) (lf 9371954895824997842998) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773485287) (lf 828753600296828940) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954848892909928580) (lf 1035926879670681652) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 1053941280394788916) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 7822338327135587500096) (lf 14295916739) (lf 14295916739)) (node (lf 8121147497) (lf 1071961177267748926) (lf 8121147497) (lf 8121147497))) (node (node (lf 10805829787) (lf 12483657786) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956079) (lf 1144046258291196016) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101321435) (lf 9150639012831959007304) (lf 15101321435) (lf 15101321435)) (lf 3195163))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 12416508069) (lf 131956025983066) (lf 12416508069) (lf 12416508069)) (node (lf 8412634141899923931268) (lf 7527109351664846848054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 101166210785318) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7600842271574581133446) (lf 12483387450) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1369129474381430800) (lf 7822284264148849655836) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8634058124478226456714) (lf 8412580091001303466042) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856716849) (lf 828759098391920660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 900822189115768890) (lf 1269787) (lf 1269787)) (node (lf 135802505322647) (lf 864793394579767354) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295793812) (lf 9150566950839874437184) (lf 14295793812) (lf 14295793812)) (node (lf 140204310257855) (lf 891817185193279550) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 53330676293649) (lf 119858847760436) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551866527) (lf 7822257255745224917044) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338081) (lf 9150666036628746534988) (lf 6510338081) (lf 6510338081)) (lf 3260711)))) (node (node (node (node (lf 155655) (lf 3522871) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (node (lf 12953460897) (lf 8265042163909842763828) (lf 12953460897) (lf 12953460897)) (node (lf 15772442819) (lf 9150666041026793046100) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3359083) (lf 614411) (lf 614411)) (node (lf 90068884532267569981440010) (lf 139654083887216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120453701) (lf 8265042165009354391606) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207784521898) (lf 891787498379329544) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1543675923) (lf 819740897712504843) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8412697168098940895260) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 8486484160886587736122) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 101165807829024) (lf 2023635) (lf 2023635))) (node (node (lf 18143888236557) (lf 1117002667811340360) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 1144024268058640456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 189124053827656) (lf 9150503904843137646664) (lf 189124053827656) (lf 189124053827656)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3227973) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 131954281152576) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 8634031088580233429044) (lf 15235375299) (lf 15235375299)) (node (lf 15369535652) (lf 9150612004428334268512) (lf 15369535652) (lf 15369535652))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 7527082315773431414812) (lf 97318390243469) (lf 97318390243469)) (node (lf 7047094345) (lf 8634031089679745056822) (lf 7047094345) (lf 7047094345)) (node (lf 110621361578709332567638062) (lf 8191020978444014092300) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801122323) (lf 136350985707640) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 9150638988642703196188) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 9150666026733141884986) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 101166210678822) (lf 7986798647) (lf 7986798647))) (node (node (lf 720662262378037388) (lf 105563585773596) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581229) (lf 1117015864433901664) (lf 1581229) (lf 1581229)) (node (lf 1826911) (lf 9150593976835685220424) (lf 1826911) (lf 1826911)) (lf 3178773))) (node (node (node (lf 4630814725) (lf 3244369) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 131955086458956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747322053) (lf 9150611980239078457396) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 9372063007504822370404) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 8633895967397272535068) (lf 11879702695) (lf 11879702695)) (node (lf 99740291179273090748661770) (lf 9150611981338590085174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485231) (lf 6272586620770541846548) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087519248516) (lf 1080962875944468532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015777091763) (lf 837769597792239670) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 8043735284817523802176) (lf 1728659) (lf 1728659)) (node (lf 16712122552) (lf 108864000032838) (lf 16712122552) (lf 16712122552))) (node (node (lf 10671579287) (lf 14228488276) (lf 10671579287) (lf 10671579287)) (node (lf 96114251522628260181950494) (lf 7379517383576880857140) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114603743) (lf 8486457149184428113996) (lf 17114603743) (lf 17114603743)) (lf 3375389))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 126458870415456) (lf 12416508041) (lf 12416508041)) (node (lf 1630279) (lf 8412553067204515938358) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 828739306377019400) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 13422911560) (lf 3288473613) (lf 3288473613)) (node (lf 1369155863667154960) (lf 9150449837458353291292) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 44535388921925) (lf 7822320309438543102010) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 1071957876316946452) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 85232590831888008332066826) (lf 1080966172666970119) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925142) (lf 900825490133680192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716423) (lf 8855446067257749012544) (lf 16577716423) (lf 16577716423)) (node (lf 140204243140798) (lf 999903577189777470) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10625756967207516225552) (lf 128654940913716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9371810785588751548590) (lf 8855274923874838855732) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1843422) (lf 9150566961834990714964) (lf 1843422) (lf 1843422)) (lf 3195179)))) (node (node (node (node (lf 286739) (lf 3506491) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 9150485879449511854132) (lf 5033730115) (lf 5033730115)) (node (lf 57731139264549) (lf 8486511200076538052698) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1663115) (lf 3162479) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 864785696924631068) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436416071) (lf 9150485880549023481910) (lf 5436416071) (lf 5436416071)) (node (lf 69826572574827) (lf 5682263784414951669772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 1116978478823964700) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8486511165991677591580) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 8634085135074296856634) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 8191210140623480274976) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305635340) (lf 1080976068271767563) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325083) (lf 1144026467081896012) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 8634031099575349706824) (lf 50033349713947) (lf 50033349713947)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3211591) (lf 1597603) (lf 1597603)) (node (lf 11611185285) (lf 116561655005256) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 8412697181293080428596) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 9150639026026098540640) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385041) (lf 3539321) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 8486313007608072929308) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 8265123229802647207990) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735787) (lf 6272586616372495335436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981046450943836164) (lf 900818890580885556) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101716973740181) (lf 9372062967922403770396) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461298487312) (lf 7822320312737077985344) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 101166479114282) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 125354795368476) (lf 4228128799) (lf 4228128799)) (node (lf 1417373) (lf 1080989266438127716) (lf 1417373) (lf 1417373)) (node (lf 69825498701855) (lf 8855464086054305038408) (lf 69825498701855) (lf 69825498701855)) (lf 3326229))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 125358553464916) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853765) (lf 9371981916323250487348) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 9372026979807314968678) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 10470088732) (lf 1433739) (lf 1433739)) (node (lf 12819226795) (lf 7084387479601361141788) (lf 12819226795) (lf 12819226795)) (node (lf 129206509478091) (lf 9150639002936354357302) (lf 129206509478091) (lf 129206509478091)) (node (lf 9372026984762366017710) (lf 8781343814799604269076) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1252030384766599174) (lf 1116991672963498036) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015777091735) (lf 954863188104085558) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933397) (lf 8634031095177303195712) (lf 5704933397) (lf 5704933397)) (node (lf 2089087) (lf 122058139484240) (lf 2089087) (lf 2089087))) (node (node (lf 14966579351) (lf 16107536496) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 8412535051706494795828) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070927) (lf 8265123241897275113548) (lf 14967070927) (lf 14967070927)) (lf 3211553))) (node (node (node (lf 1188959098322862084) (lf 3342687) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589961) (lf 139653010145376) (lf 12416589961) (lf 12416589961)) (node (lf 12027736546106405347334) (lf 9371783759039157452854) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 828752500516749320) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (node (lf 12953460909) (lf 8486403079600620503068) (lf 12953460909) (lf 12953460909)) (node (lf 1495239061920104516) (lf 8855337977568157040698) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175186096) (lf 101165136740374) (lf 16175186096) (lf 16175186096))) (node (node (lf 120407060603027) (lf 1144016569262653498) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719541) (lf 1053947877464555584) (lf 106115288719541) (lf 106115288719541)) (node (lf 135254830104774) (lf 8634103152771341254720) (lf 135254830104774) (lf 135254830104774)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075))) (node (node (lf 123705863938193) (lf 102266795671606) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371806279240076607646) (lf 7527136372163099492404) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843360) (lf 8634085149367948017748) (lf 1843360) (lf 1843360)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 136351925076026) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 8486421107193269551156) (lf 13356277955) (lf 13356277955)) (node (lf 13134604255219359170596) (lf 8855473103149164445786) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 9887797105876965343236) (lf 3342703) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8633859947400709554314) (lf 1026915283510263836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 4899528713) (lf 8486421108292781178934) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574767) (lf 6272559594774731063308) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403111059) (lf 109962706640968) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 9371954881531346681884) (lf 12148170899) (lf 12148170899)) (node (lf 14966972619) (lf 8486529196882861523002) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 828755801064947750) (lf 958549) (lf 958549))) (node (node (lf 88521223397517) (lf 1117012563684425818) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911211163) (lf 1053958872580833364) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558295504352788506) (lf 8412697192288196706376) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260685))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 126457259802696) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 9371927873127721943092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 8634112179761805312100) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647179) (lf 3391869) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 6863008536317934354460) (lf 7449485359) (lf 7449485359)) (node (lf 110514207752328) (lf 8486511180285328752694) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192058063) (lf 6272613637970259607564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108525670533) (lf 1008905279020367879) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148056213) (lf 954862088592457780) (lf 12148056213) (lf 12148056213)) (node (lf 6107586627) (lf 8486403099391829803072) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 891817192172601406) (lf 2023655) (lf 2023655))) (node (node (lf 6375596059) (lf 136349911810076) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244511) (lf 1117019162968784998) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 8855473093253559795784) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3227993) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 136353669906516) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 9372026952319524274228) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 9372063014101892137072) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 12080701492) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 8855274910680699322396) (lf 16040583343) (lf 16040583343)) (node (lf 129207314800843) (lf 9372062982216054931510) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372022478413690945710) (lf 7453205263087864905748) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 900819990092513334) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 1053942379906416694) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295908548) (lf 8265123235300205346880) (lf 14295908548) (lf 14295908548)) (node (lf 1720444884563509310) (lf 7305793463174249873470) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 35736342749213) (lf 105565196386356) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911309487) (lf 9150404814656219037748) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114587295) (lf 9150611993433217990732) (lf 17114587295) (lf 17114587295)) (lf 3195173))) (node (node (node (lf 1188989885118226438) (lf 3391845) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 101166211170440) (lf 136354743648356) (lf 101166211170440) (lf 101166211170440)) (node (lf 13893181639) (lf 8265006136212335362102) (lf 13893181639) (lf 13893181639)) (node (lf 1630361895557480490) (lf 101164197216264) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9731940489) (lf 15704612970) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 8633995046589074866204) (lf 132504104607917) (lf 132504104607917)) (node (lf 112713499443340) (lf 8855355991966666555450) (lf 112713499443340) (lf 112713499443340)) (node (lf 974947) (lf 7453205266386399789082) (lf 974947) (lf 974947))) (node (node (lf 120409073868947) (lf 1035933476740448320) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 918844286689706056) (lf 16711622839) (lf 16711622839)) (node (lf 135254830006422) (lf 8855473088855513284672) (lf 135254830006422) (lf 135254830006422)) (lf 3260675)) (node (node (lf 1008911880453079196) (lf 116560447045686) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 175926223028256) (lf 8412580087702768582708) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181492323) (lf 8486529211176512684116) (lf 7181492323) (lf 7181492323)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 131953610063926) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 9371810779537410097204) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 9150621005030519259220) (lf 15772475619) (lf 15772475619))) (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 139653412798566) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503843527) (lf 9371810780636921724982) (lf 15503843527) (lf 15503843527)) (node (lf 130857656139978) (lf 7305766411889671651336) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 11879587985) (lf 17046790270) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 8855392004271011168284) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436465227) (lf 8855392020763685584954) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 828753601639006240) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 954873081225707592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1053952275511066696) (lf 1531963) (lf 1531963)) (node (lf 8120967241) (lf 9372026958916594040896) (lf 8120967241) (lf 8120967241)) (lf 3547567))) (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 1315106069256880132) (lf 123158187999296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14161600707) (lf 8265096207105371308084) (lf 14161600707) (lf 14161600707)) (node (lf 15369781412) (lf 8486529217773582450784) (lf 15369781412) (lf 15369781412))) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 6715425576528734748700) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 8265096208204882935862) (lf 7047028805) (lf 7047028805)) (node (lf 69826438291535) (lf 7305577262904345001996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 131952938975239) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 8855473069064303984668) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 9150620990736868098106) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 909828290939273254) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805813397) (lf 11544002588) (lf 10805813397) (lf 10805813397)) (node (lf 1532077) (lf 1026943871886327904) (lf 1532077) (lf 1532077)) (node (lf 122060489244826) (lf 8486511190180933402696) (lf 122060489244826) (lf 122060489244826)) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3490125) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 123158993305676) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 9371954894725486215220) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 9150639028225121796196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 3539325) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468967) (lf 8043600157037493141532) (lf 7449468967) (lf 7449468967)) (node (lf 50032947060803) (lf 8486529194683838267446) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407411994831) (lf 828755799320117260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954862087519248530) (lf 1053941278180196404) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65425170161703) (lf 1080962878159061044) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 8486421113790339317824) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 107764488208452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805829783) (lf 12886310976) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956063) (lf 1144050656337707128) (lf 69823350956063) (lf 69823350956063)) (node (lf 140202833862875) (lf 9150666034429723279432) (lf 140202833862875) (lf 140202833862875)) (lf 3244315))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 11208532105) (lf 136354072559706) (lf 11208532105) (lf 11208532105)) (node (lf 8412670170696942895236) (lf 7822257256844736544822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 104465953628222) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 12885426183) (lf 1187857) (lf 1187857)) (node (lf 1369155862660497424) (lf 8265006121918684200988) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 8634058123378647646346) (lf 8486367067296275890234) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129454063665) (lf 855785094202769428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50031738724379) (lf 954865384912748602) (lf 50031738724379) (lf 50031738724379)) (node (lf 135801968320663) (lf 900822191598796858) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967005383) (lf 8412724209487914467392) (lf 14967005383) (lf 14967005383)) (node (lf 140203773386943) (lf 891817186803892286) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10625612834976808796176) (lf 123157382692916) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200551833775) (lf 8043618184630142189620) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 9372026965513663807564) (lf 53332689952801) (lf 53332689952801)) (lf 3309863)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (node (lf 869299194036617376) (lf 8412616116499787612212) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 9372026969911710318676) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3391851) (lf 1155211) (lf 1155211)) (node (lf 129204361732267) (lf 139654620758136) (lf 129204361732267) (lf 129204361732267)) (node (lf 4899528773) (lf 8412616117599299239990) (lf 4899528773) (lf 4899528773)) (node (lf 1071985919098699946) (lf 891787499989942280) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1812111379) (lf 864776899690758172) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 8486484144393913319452) (lf 3959857203) (lf 3959857203)) (node (lf 5302214727) (lf 9150566947541339553850) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 999900283084193824) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 1117002668079775816) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 954875282731991116) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1549304248956256328) (lf 9371864833728054919240) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3260741) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 9150539922645040398388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 8855473106447699329120) (lf 1892455) (lf 1892455))) (node (node (lf 139275) (lf 3408249) (lf 139275) (lf 139275)) (node (lf 11879686285) (lf 7822230220953321111580) (lf 11879686285) (lf 11879686285)) (node (lf 5436416009) (lf 8855392018564662329398) (lf 5436416009) (lf 5436416009)) (node (lf 110621361578709332299202606) (lf 666609717644263436) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801187861) (lf 864790093561856052) (lf 46732801187861) (lf 46732801187861)) (node (lf 1387172460461703204) (lf 9371999917527620468764) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 62128917192777) (lf 9372026955618059157562) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114800375) (lf 1071957877524906022) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 109961632350236) (lf 1302559) (lf 1302559)) (node (lf 1581213) (lf 1144037462198173792) (lf 1581213) (lf 1581213)) (node (lf 53332690034767) (lf 9371954905720602493000) (lf 53332690034767) (lf 53332690034767)) (lf 3195157))) (node (node (node (lf 9463472261) (lf 3260753) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 136353133035596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840344261) (lf 9371972909123995729972) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 9150639029324633423974) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 8855256896282189807644) (lf 12819243183) (lf 12819243183)) (node (lf 99740291233317385855918090) (lf 9371972910223507357750) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773452495) (lf 828747003763834900) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 1116991671687872519) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 864791195556511798) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569923) (lf 8265096213702441074752) (lf 14698569923) (lf 14698569923)) (node (lf 16712122552) (lf 1071965575314260038) (lf 16712122552) (lf 16712122552))) (node (node (lf 12819095707) (lf 15033794656) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405487) (lf 7822239241346715402292) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 8855392030659290234956) (lf 15101321375) (lf 15101321375)) (lf 3490077))) (node (node (node (lf 1368199) (lf 3244383) (lf 1368199) (lf 1368199)) (node (lf 12416589989) (lf 128657893703776) (lf 12416589989) (lf 12416589989)) (node (lf 12027628456416746422278) (lf 8486340043499488362550) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642313) (lf 828743704423596040) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957261) (lf 14228185172) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849709) (lf 9371810766343270563868) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388921869) (lf 8265042167208377647162) (lf 44535388921869) (lf 44535388921869)) (node (lf 1974510) (lf 909808493958610964) (lf 1974510) (lf 1974510))) (node (node (lf 85232590957988797898440714) (lf 1080966172666970123) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9076626847213796245654) (lf 954868685662224448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 9150593972437638709312) (lf 14966907031) (lf 14966907031)) (node (lf 140203706269886) (lf 104460584615998) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 123705863954589) (lf 131953475846196) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588751548574) (lf 9150422829054728552500) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15101313184) (lf 9371927890719907987540) (lf 15101313184) (lf 15101313184)) (lf 3244331)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 9371846808334429126708) (lf 5033746499) (lf 5033746499)) (node (lf 55531981545509) (lf 8634085152666482901082) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155085) (lf 3260783) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 900814493943660572) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874311) (lf 9371846809433940754486) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929871) (lf 5903624713299868942348) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 98967590363188) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 8634085118581622439964) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 8855446063959214129210) (lf 7449731143) (lf 7449731143)) (node (lf 135255098540210) (lf 828753601907441700) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1279038238836817932) (lf 1117004867103031372) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12550824107) (lf 1008922876307046484) (lf 12550824107) (lf 12550824107)) (node (lf 1558297154224275530) (lf 8855392028460266979400) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347237) (lf 119860189937736) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 8486484157588052852788) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427989127239) (lf 9150666047623862812768) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 647185) (lf 3187075) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 8855247889082935050268) (lf 3288719403) (lf 3288719403)) (node (lf 13490503876) (lf 8486484158687564480566) (lf 13490503876) (lf 13490503876)) (node (lf 132507192090831) (lf 828747003226963980) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981059645083369476) (lf 900818886352863243) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148170917) (lf 819754099771097140) (lf 12148170917) (lf 12148170917)) (node (lf 101553901350691461298454544) (lf 8043681241621995257920) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114783975) (lf 855777394668585002) (lf 17114783975) (lf 17114783975))) (node (node (lf 6375612447) (lf 126454307012636) (lf 6375612447) (lf 6375612447)) (node (lf 864793395117523100) (lf 1117018063457157220) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 69825364451407) (lf 9150611991234194735176) (lf 69825364451407) (lf 69825364451407)) (lf 3162391))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 126458065109076) (lf 15503515811) (lf 15503515811)) (node (lf 125907571875973) (lf 9150639001836842729524) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 9372063008604333998182) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 10470121500) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 7379535384781250838556) (lf 16040452267) (lf 16040452267)) (node (lf 120410282221763) (lf 9371999931821271629878) (lf 120410282221763) (lf 120410282221763)) (node (lf 8855513644349823500462) (lf 6272613642368306118676) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1252030385236402182) (lf 837769590141796359) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 101717107859607) (lf 1008906383632629814) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 8855392024062220468288) (lf 5704818709) (lf 5704818709)) (node (lf 69826438225983) (lf 12348883024) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966841503) (lf 16644407416) (lf 14966841503) (lf 14966841503)) (node (lf 140200686117047) (lf 8486322028001467220020) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114587355) (lf 9150593979034708475980) (lf 17114587355) (lf 17114587355)) (lf 3244321))) (node (node (node (lf 9740205138888510980100) (lf 3408225) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 126459138850916) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736546106338197510) (lf 7379562420672666271798) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 828753600028393480) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 15033524320) (lf 3288604689) (lf 3288604689)) (node (lf 11879686289) (lf 8855337961075482624028) (lf 11879686289) (lf 11879686289)) (node (lf 1495237412451287052) (lf 9150485882748046737466) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1974448) (lf 6272613645666841002010) (lf 1974448) (lf 1974448))) (node (node (lf 120409073885339) (lf 900825487650652224) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416639157) (lf 1080969475228827712) (lf 12416639157) (lf 12416639157)) (node (lf 122059885166742) (lf 8855464081656258527296) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195139) (lf 108858631127110) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 105565330604086) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 7822284277342989189172) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 8855446078252865290324) (lf 1859683) (lf 1859683)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 1138821) (lf 1138821)) (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 8855355988668131672116) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 9150621008329054142554) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 9887797112474236461066) (lf 3408241) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8633913991695816810634) (lf 1053936881274535964) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729259986953) (lf 8855355989767643299894) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 6493920523659648335884) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 116559776407636) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 8486529180390187106332) (lf 12550856883) (lf 12550856883)) (node (lf 16040714443) (lf 8855464078357723643962) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 828759099599880230) (lf 958517) (lf 958517))) (node (node (lf 86322065875085) (lf 1035951066443415559) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1080980470345105492) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 8486484168583169130568) (lf 122610245066955) (lf 122610245066955)) (lf 3326221))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 131954818023496) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904068) (lf 8412724202890844700724) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 8855473108646722584676) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385031) (lf 3416479) (lf 385031) (lf 385031)) (node (lf 3154468903) (lf 7084369465202851627036) (lf 3154468903) (lf 3154468903)) (node (lf 13490503816) (lf 8634085132875273601078) (lf 13490503816) (lf 13490503816)) (node (lf 132507192058031) (lf 828750301761896460) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136348821) (lf 1008905279020367883) (lf 117110136348821) (lf 117110136348821)) (node (lf 828761849185206420) (lf 1008905284121002036) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107586579) (lf 8855337980866691924032) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 909831590682116158) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112407) (lf 139648446742556) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956091) (lf 1144040760733057126) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 9150620998433449492552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293463))) (node (node (node (lf 13221666949) (lf 3277145) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 139652204838996) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182341) (lf 9372062981116543303732) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 666609718516678668) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 12080734260) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 9150422815860589019164) (lf 1450033) (lf 1450033)) (node (lf 129207314768067) (lf 7379562422871689527354) (lf 129207314768067) (lf 129207314768067)) (node (lf 1974385) (lf 8781370836397368541204) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 954863185889493046) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 1080963977670688822) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295908500) (lf 8412697187890150195264) (lf 14295908500) (lf 14295908500)) (node (lf 1720444884026638398) (lf 882809985938522174) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 53330676293663) (lf 109963242962996) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911309471) (lf 9371765743541136310324) (lf 105015911309471) (lf 105015911309471)) (node (lf 9371954918371161129118) (lf 8855473095452583051340) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162407))) (node (node (node (lf 9731907717) (lf 3424613) (lf 9731907717) (lf 9731907717)) (node (lf 101166882275464) (lf 139653278580836) (lf 101166882275464) (lf 101166882275464)) (node (lf 127007486189767) (lf 8412580088802280210486) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411962059) (lf 999900281473581064) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715085) (lf 16107266160) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 8855355975473992138780) (lf 132503030833297) (lf 132503030833297)) (node (lf 13758972044) (lf 9150503897146556252218) (lf 13758972044) (lf 13758972044)) (node (lf 974931) (lf 828753601236353050) (lf 974931) (lf 974931))) (node (node (lf 6862900449933387776138) (lf 1053947875249963072) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 954873083708735560) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568218308758) (lf 9150620994035402981440) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3318163)) (node (node (lf 8265006124671624773776) (lf 123157516910646) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1441187619047604256) (lf 8486367063997741006900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 8855464092651374805076) (lf 15504023779) (lf 15504023779)) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3408183) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 136351656640566) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 7527172400960118521908) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 9371981933915436531796) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3309929) (lf 221195) (lf 221195)) (node (lf 10994736874783047434250) (lf 131957099724906) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8486430125394151096454) (lf 7527172402059630149686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139946) (lf 855758701360300040) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 792721505079361672) (lf 810733704162213916) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855301943827497320592) (lf 9150539909450900865052) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436465223) (lf 9150539925943575281722) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 747685504442744864) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1286173) (lf 1008916274136809479) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 1080973873275338824) (lf 34638576050203) (lf 34638576050203)) (node (lf 189122443116616) (lf 9372062987713613070400) (lf 189122443116616) (lf 189122443116616)) (lf 3383707))) (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 125357211287616) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 8412670159695316156468) (lf 15235342531) (lf 15235342531)) (node (lf 125909249589412) (lf 8634103170363527299168) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611234469) (lf 7084360458003596869660) (lf 11611234469) (lf 11611234469)) (node (lf 4899512329) (lf 8412670160794827784246) (lf 4899512329) (lf 4899512329)) (node (lf 69826438291503) (lf 7453151215494289850380) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 131952938975243) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 9150620974244193681436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 9371981919621785370682) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800679) (lf 101166210482214) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805813389) (lf 98966515908636) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 1035951071141085280) (lf 1532061) (lf 1532061)) (node (lf 122060489179290) (lf 8634085142770878251080) (lf 122060489179290) (lf 122060489179290)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3178833) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 125358016593996) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 8486529193584326639668) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 9150666049822886068324) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3359103) (lf 1187979) (lf 1187979)) (node (lf 7449600047) (lf 8412535038512355262492) (lf 7449600047) (lf 7449600047)) (node (lf 58829979623499) (lf 8634103147273783115830) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 101164465651724) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954862087049461892) (lf 1080962874132037639) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578662) (lf 1116991675178090548) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794259) (lf 8855355995265201438784) (lf 1794259) (lf 1794259)) (node (lf 2040054) (lf 107764488405060) (lf 2040054) (lf 2040054))) (node (node (lf 12819112095) (lf 13423181896) (lf 12819112095) (lf 12819112095)) (node (lf 69823216705591) (lf 6863008549512073887796) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 9372026963314640552008) (lf 123710025195679) (lf 123710025195679)) (lf 3277083))) (node (node (node (lf 581639) (lf 3473755) (lf 581639) (lf 581639)) (node (lf 12416589991) (lf 139652607492186) (lf 12416589991) (lf 12416589991)) (node (lf 8412670172895966150788) (lf 8043618185729653817398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 1071961172771455038) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 12886007872) (lf 1140957193) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 8486367050803601473564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8634058124478159274122) (lf 8855301948771138011194) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662138960) (lf 909828289731313684) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 50031738740763) (lf 1008908580441292858) (lf 50031738740763) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 1080966176693944378) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967005335) (lf 8486511185782886891584) (lf 14967005335) (lf 14967005335)) (node (lf 140204243271902) (lf 8781541996272953114686) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10625756950164884652048) (lf 125356405981236) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551833759) (lf 8264979113515059462196) (lf 140200551833759) (lf 140200551833759)) (node (lf 6510223393) (lf 9372062994310682837068) (lf 6510223393) (lf 6510223393)) (lf 3326247)))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 8486403092794760036404) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 9372062998708729348180) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1269899) (lf 3441003) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 819749700650844188) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259987013) (lf 8486403093894271664182) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 74773770665992) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 1026906483658555403) (lf 5570207763) (lf 5570207763)) (node (lf 3557187619) (lf 8634058096983858167836) (lf 3557187619) (lf 3557187619)) (node (lf 6375989323) (lf 8412724206189379584058) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 101165808025632) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 1144024265575612488) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325107) (lf 1008918478260535372) (lf 12819325107) (lf 12819325107)) (node (lf 1794139) (lf 8412670170690432434248) (lf 1794139) (lf 1794139)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 139650862661696) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 9371900851529957670964) (lf 1613893) (lf 1613893)) (node (lf 57731273482311) (lf 9150621011627589025888) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 139271) (lf 3424633) (lf 139271) (lf 139271)) (node (lf 11611185293) (lf 8264952078723155656732) (lf 11611185293) (lf 11611185293)) (node (lf 57729796874249) (lf 9150539923744552026166) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361574202983892762670) (lf 8781316788803793485836) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46732801122309) (lf 864790093830291508) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461703188) (lf 9150666010240467468316) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 101553310987325458780586000) (lf 9372062984415078187066) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 101166478917674) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846491) (lf 116558702215196) (lf 2214846491) (lf 2214846491)) (node (lf 1482925) (lf 1035953270164340836) (lf 1482925) (lf 1482925)) (node (lf 69825498701915) (lf 8486529204579442917448) (lf 69825498701915) (lf 69825498701915)) (lf 3227925))) (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 119860995244116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713432342661) (lf 8855473082258443518004) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720846534) (lf 9371999958209550696550) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 9150404801462079504412) (lf 16040468655) (lf 16040468655)) (node (lf 99740291233317385788735498) (lf 8855473083357955145782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773452463) (lf 7010456383720266088468) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256632915856606773254) (lf 1116991672695062580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101717107957911) (lf 900819992575541302) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 8412670166292385923136) (lf 14698569875) (lf 14698569875)) (node (lf 2039992) (lf 111063023091786) (lf 2039992) (lf 2039992))) (node (node (lf 14966579355) (lf 15302230116) (lf 14966579355) (lf 14966579355)) (node (lf 140200686117051) (lf 8043600170231632674868) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862863) (lf 9150539935839179931724) (lf 140202833862863) (lf 140202833862863)) (lf 3522845))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 131956428636256) (lf 11879620745) (lf 11879620745)) (node (lf 98531217785703672605851654) (lf 8855274924974350483510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960349040712) (lf 828744803935240200) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2214731785) (lf 14228217940) (lf 2214731785) (lf 2214731785)) (node (lf 12953460911) (lf 8265042150715703230492) (lf 12953460911) (lf 12953460911)) (node (lf 42336231399437) (lf 8412616119798322495546) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175186096) (lf 828753600967917590) (lf 16175186096) (lf 16175186096))) (node (node (lf 85232590957989897410068490) (lf 1116994970222804999) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 1026926279700283456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716375) (lf 9371954901322555981888) (lf 16577716375) (lf 16577716375)) (node (lf 1148553160883421374) (lf 1071961172301447230) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123708011454623) (lf 136351522422836) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751483038) (lf 9371783757939645825076) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15101313184) (lf 8412724220483030745172) (lf 15101313184) (lf 15101313184)) (lf 3309867)))) (node (node (node (node (lf 548899) (lf 3244351) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 128655343566906) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 7822338320538517733428) (lf 5570617411) (lf 5570617411)) (node (lf 57731139018789) (lf 8855446081551400173658) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129205167022243) (lf 954857689472204828) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453641) (lf 7822338321638029361206) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574823) (lf 6051198665889813790732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 100067101990966) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 8855446047466539712540) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 9150593969139103825978) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 101166076264484) (lf 991349) (lf 991349))) (node (node (lf 1279039888305586188) (lf 1080980466318344203) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550824091) (lf 1026937274816561236) (lf 12550824091) (lf 12550824091)) (node (lf 1558297154224275482) (lf 9371900862525073948744) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195149))) (node (node (node (lf 1089541) (lf 3260743) (lf 1089541) (lf 1089541)) (node (lf 12148056197) (lf 123158724870216) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 8855419039062914973748) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 9372026976508780085344) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253963) (lf 3219847) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 9150395794262824747036) (lf 3288719399) (lf 3288719399)) (node (lf 110514207752328) (lf 9150566945342316298294) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192090799) (lf 7010456379322219577356) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 918833289358835764) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170901) (lf 900818893063913524) (lf 12148170901) (lf 12148170901)) (node (lf 1728595) (lf 8265042170506912530496) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 101166881570864) (lf 2089207) (lf 2089207))) (node (node (lf 2080595991) (lf 128653330300956) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 1144039661221429348) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 9371972920119112007752) (lf 69825364451359) (lf 69825364451359)) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3178841) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 128657088397396) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 9371999930721760002100) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 9150666053121420951658) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 1409035) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 8264979100320919928860) (lf 12819226791) (lf 12819226791)) (node (lf 129206375243971) (lf 9150666024534118629430) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762365821102) (lf 828750302298767380) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10256632915856606773254) (lf 837769590141796363) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 1026920782142144566) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308434414017740820) (lf 9150539929242110165056) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884563640414) (lf 130854232637520) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 8191210140627843104918) (lf 17047060606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117039) (lf 8633895980591412068404) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070879) (lf 8486529206778466173004) (lf 14967070879) (lf 14967070879)) (lf 3277089))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 128658162139236) (lf 101166882275492) (lf 101166882275492)) (node (lf 13490512067) (lf 7527136373262611120182) (lf 13490512067) (lf 13490512067)) (node (lf 1630363545429098570) (lf 828755799051681800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 15301959780) (lf 5436088337) (lf 5436088337)) (node (lf 16174686381) (lf 9371846795140289593372) (lf 16174686381) (lf 16174686381)) (node (lf 112713566560397) (lf 9371846811632964010042) (lf 112713566560397) (lf 112713566560397)) (node (lf 958547) (lf 828750302701420570) (lf 958547) (lf 958547))) (node (node (lf 120407194820755) (lf 981890281211904064) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526455) (lf 1116998272247857216) (lf 12953526455) (lf 12953526455)) (node (lf 135254830104726) (lf 9150611986836148224064) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227907) (lf 111057654382666) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745649808) (lf 109963377180726) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 8043645206227906461748) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 9150593983432754987092) (lf 6913040483) (lf 6913040483)) (lf 3260721)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 109964048269376) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 9150503893848021368884) (lf 14161584323) (lf 14161584323)) (node (lf 13134604255219358924836) (lf 9371981937213971415130) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 112709673787525) (lf 3441009) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 1080958479038808092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436416069) (lf 9150503894947532996662) (lf 5436416069) (lf 5436416069)) (node (lf 61030076833839) (lf 828743704692031500) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161207443) (lf 123156845821959) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8855464061865049227292) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 9150611983537613340730) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 855785095410728998) (lf 2023543) (lf 2023543))) (node (node (lf 10537361557) (lf 1117015860944044043) (lf 10537361557) (lf 10537361557)) (node (lf 855786745484361882) (lf 1117009267364134996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 8855419050058031251528) (lf 122610245066907) (lf 122610245066907)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 136352864600136) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342723) (lf 8486511179185817124916) (lf 112713432342723) (lf 112713432342723)) (node (lf 108203214755541699262988326) (lf 9150621013826612281444) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (node (lf 4228243499) (lf 7379517370382741323804) (lf 4228243499) (lf 4228243499)) (node (lf 13490487432) (lf 8855446061760190873654) (lf 13490487432) (lf 13490487432)) (node (lf 140203907735759) (lf 7010483400919983849484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117110136283269) (lf 1026919680415924276) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 1026919682630516788) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 9150485886046581620800) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 104465953325118) (lf 2023607) (lf 2023607))) (node (node (lf 6375596055) (lf 12081004596) (lf 6375596055) (lf 6375596055)) (node (lf 35738356211759) (lf 1144042959756312682) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913288357932668928030) (lf 9371981927318366765128) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3326231))) (node (node (node (lf 13221798021) (lf 3342681) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 123159932829786) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 7084387493895012302902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 720660610626617370) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 9371783744745506291740) (lf 62126769446959) (lf 62126769446959)) (node (lf 8043708269824413548682) (lf 7822284280641524072506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856913489) (lf 828753600833699860) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282224791) (lf 1035927979182309430) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 1116992774689718326) (lf 105015642742935) (lf 105015642742935)) (node (lf 117112082825364) (lf 8486484164185122619456) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204310388959) (lf 882809987549134910) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 35736342732817) (lf 112162266251316) (lf 35736342732817) (lf 35736342732817)) (node (lf 140200551866551) (lf 7084387492795500675124) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 9150621000632472748108) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 13490004101) (lf 3457381) (lf 13490004101) (lf 13490004101)) (node (lf 101166882259080) (lf 128658296356966) (lf 101166882259080) (lf 101166882259080)) (node (lf 15503794375) (lf 8486367065097252634678) (lf 15503794375) (lf 15503794375)) (node (lf 131407411962027) (lf 101164197412872) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456909) (lf 16644104312) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 8265096193911231774748) (lf 12953460881) (lf 12953460881)) (node (lf 112713499443340) (lf 8265096210403906191418) (lf 112713499443340) (lf 112713499443340)) (node (lf 974899) (lf 855785094605422618) (lf 974899) (lf 974899))) (node (node (lf 8043492070650799079562) (lf 1116998269764829248) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 981894681473007688) (lf 16711622837) (lf 16711622837)) (node (lf 6510256201) (lf 9371981922920320254016) (lf 6510256201) (lf 6510256201)) (lf 3416479)) (node (node (lf 1008911880453079184) (lf 125356540198966) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926222913568) (lf 8633941016587685855284) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 9150611997831264501844) (lf 15772459235) (lf 15772459235)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p35143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4336088834320ad432e01c809aa16f03c428690b6a18f14140308415218d432603090c7892e11ba862c8470a611ea63d480c4a1871d542e050c18eaa0f2a85fc0c50f3e22d43c48076a17b01840a850bb8bca3e7a85cd079109542de24e906b80c241aa85ac79f0189407680e82e8a04b409412450ad80c242b2859d0790fe942c607790af80c201ea856c03d00e5417e1fb82e8a067179429a47e580c2417c43887e5048e004c0039032a0bf01843c887bd20bd416682c824ca15701840aa4819912e206281dc0c5207607aa821d05b0f891dd600c80c520861dd23f7c8710fdd42a60e88368a14f0b3c36d482b915220aa41dc81b10751f763ee80c48f431e840625045870e031482281689f3f031429a8f9f0f3d429616786eca1470184073809700ea428683c8798a13f0b341f7509d9c32131c6eb428581120a127fec7171ff9426e1de83f8a13306fc0de900f071622f6465880f917a203a84bd05b0fa94256428881b0f3941be04680ff055641ba52bc8af104126de52b812d136d424e3a288bb8ea222b445e88ba8f731c743dc4ffd8e421d12431c8bd10c520367fe880c915f22c445747a78f4e0312848c30d065d423e186832d8e3a0cb2846c1cd07e5422e32e8f8aa1130c4c1e3838a918f2324463900e8f5b1eb445b878aa10f1c5c186838b101a23244558744a10b148c2ee477d81f61df2841c06b03a20d4c0b05081820207da3dcc30d0f7141fe06290430fd51fa645a87e8a0fb22a43f0507b8faa41e6454878c9f2301947c8505780c6415a83bc0f901891ee6196886107151de6464880c82af1de43dc8156a03f1fac82e82e49f8f013c7e34f91807601ca3cbc8b70f2d229680f82e48e0f1c1c3a88f91114941d6804875aa0271c5c80950739f0221e2838cfbd0c3541be02b80a2a0c722dc3f55059a0b21f8282ac06520c51f763cf88b50f291df6046804d01451dce3ee87e50ee61df43c4883920a941b63d180c4a0d703143cf87a30ee61de43c4883520ab415403b5069915220d2833c7e510e220e2832c7f905c9418e1048248a0c3105423a505f80e600140a7505d916e1fca82bd0570189416e45487b8a0b322a43d150578f4a3f0c0a747f98efa1fe282ac00908dd1ed645a87b4a073018c81c505380c600f4077905180e6406e062901b0f111f1e44b87c6a05f40bc3ee504f836e053a826c2d706d9412e45a87dc8f8722dc3e14831916a20c2824c0c50f461de441a846ca08f0314822c7c3208722dc3d0504188120fba81fc773207b1f440f3503ba0361f420c0c08f030140e60889037818a1e8c3bc87b902a140d608981608f771eec44b87e2a067053c03990318f6a40be45a8788a05b079409887d38fa640ae45b87aca04702448114fb981263ee2814c77d0fc9401e2fc8677200e222a813c8cb111b22f444650258fca03143be87a6a0470b4c14e50218412091a80fc0c5203b1fc480dc8b50f3d228606580cd07e51e0e3c188a0a0331c9c80bd0090eb1061604781849f071c847c143ed91961d621f5c3ed01ba0faa7fac6b90ed1202e225855a8f0b1e1440548619fea203240ec215042e1c523c3c81d0f0e2034430901587161c142cb5013a012403a808c1650321403e390875a9f2f22b43bfc77f11763e5a7efcfdf1019403645687ff917a1ffa400c7510bd2200445d500b8e661d1a804c8c7200f1e1c45cc8b90ea140161088034a00714e42cb50018e521d6a7ffc13d0ab93ff63c3881d903a0fea7fdc3fb06923fe640e88059192201245fc8bf0ea1200645e88748f0320041fd878110413fde4638ff591921ff27f9c32f1f771d447dd88009fe307847f7c3fb1fdb207c7f5c77f11761d42453c8a70e0d214e45888529fd3218446487ca9fcf048c7f2c1210e293f8e46488609fc321847efc8c911553f763c0880906913f6e45888009fb300bc018860e9faf086c16a829a9fab0b4c14c477188ae13e229ec5390a7a10e400c8829116a1dc27e9c4d909f13f4639483c1068d3f3e00f803108c13f2e10682a705313e6e2b6856502493a3e2118f9a9bbb024c28c842309cd3766089814099f733ec67eccfd0cb6199c6ef4cfd9bc619746ee4cfb9bb637643308dd699f333e467e866719f53a2e7e58e8f09323a2a7e6c2e50fba22d43f84fcb8956124c7464fc19f8215e27e4c06f0e76121a7e3c0690202020a000c009000a0004283849308da05447e2c8371f87225c3dd4fc183921cdc2ee4fbf81aa036c01a461f8e32187c7dec75110fa3eee45888be8423083c10887148aeb1cec2ba806f0a32121a7dcc51b09cd3ede39887469f6b04040e281f69f671bb437a82cf1f63148c0714faf8e121c3c2bb474d8e5e1d327d6c5050a653eae08081c503f13ea628485330b7e211c435c8b510d50806089814283f7080406581fa9f4f2ddc1d28ce89f4b1cb43a54fa3820a0c1a7d0c52f10623e7e45a88469f3b0b3c36c4f9b8126146426f457b8af61c2c2ba4f99847218aa11fc75107f222ec45e881e845f08fc11780349f2f1c5c3a84f95898e16547c9c75110c23e4646488b89f1f0b5414e4f8d84260a627c5c7170e8a186c456887b917a21ea7c4c5110ead3e1e263859a9f0b192c7bc4f838e8a1d644558f819192231a7bfc12302fd3df62a1854500693dee18983b907113de610982d104bd3756294852d1ba9) (ReplayFast.packedGroup 6 0x156a200c401060d46367d985eaa3171afc3b35189840a42b48178246a30f1c243a45067a0ce092a8c2c50910ed460e03581d101c5460639b85cb0ed545fe01c84a309e201d48bed0a1013145ee0e98160a2f310141f4503d8f6a40f28bbc5ff0c4545d60e882cd080a0d4c1f451738d661a228b8c3a707dd448615e82090112019483687a720fa1fbc89042f385e61df2873c06b21cd45be073803900e61e2c3cb8096a2db163c0b7516b8fd20a228b4c1d507d105a61c381b902d1459e0ea8fb08033079c3eb8018a2cb1814345480b8a7e202a8b1c5e70a5d4586208846ca2bf1ad4071515d80be11828adc62d090d45668648464a2af092400b846ea2ab0d8c1ad8714a2a70adc31986e10d513ec616d8fb0a2a317fc3455067a0ce11ca8a7c09702621ebc3cc514d8f7609328a5d0af217214ba8a4c4ad0bce42bc83d81e6a28f1f040b5512da25a04c28a2c30d0711450e2788098a2831e243da9108a27f0cb43ff881f07f144f62f381e6a27705447e18018a2730e2c89bc779117144d620d8460a26700cc2315131896242ba897c00908d9425e2f181e7212e05427e6c2b70c661b847e68248a25b1ed43d5512b90ee40f2862c877218944a62aa8132a24f0fcc1d083f0a0870544821816aa21f443c1f451259f760cb2891c1a303ed4486123828b067e0e141f4511f838e101c0fb83a707620fac1c1911d8e5a1d1a88dd0a3215d44661088240a22f40bc86c5115a0f201d2889c5212223106c243510f85b61d9a886c41108dd442e39b8766a21306dc0888150a20f17dc7c5510585b6440e29080e2a03f0ad480f8286a203211c29750ff9f86054287ec76505b60fc287dc38507ea0fa287cc41b08c943de03990f58f121ed444d50d3868e43367f58806a19720941fd50c98842107c38a50c3837621da85ec0732062413a85bc3e907d60b6c85ac7370b961d9a851c7890f6a054284cc8050ff9421e3f18fc3029d40fe02b81a7207d418639f8370a0bf1cfc1b4436f834e028a1b3c3670e1a0dba82cd06708dd01ee030807a8fbb02143ee502580ca4092829c06520b114f639290868a7714ec29e5033811642da464c1b721311dce0338772918b06c482945758aea15da3f0c0650fc1230e07990d2916f142481948b58572417a458c517218522a616190cc914f143c83048a3810a428a44dc1b12179226628390c8912f0214865407380c201ca03cc06100f101d603080748c3b1c6430e4169810e05a2123c065048d026e042809a850f0224143416b810e05aa0b7c08702dd11c6033847088df019c2374097810a025a265c08b099511b6033846c88eb019c23a447380ce11ca125c0650495093e032824e849b0194126415180c605420a9c06302a505560318154829f018c0a744c981161322266c08b099902660428098813b021404e44f38a5613ca197c71d065d0cc638e83308aaf1c6c2ab428b81120a2a267c08b099d1d1638b874482db021c0b646198e32186230dc7190c35224e45888a6901322c4404487d916221f23bbc8a90eed216e454885a8f5f22a43d74877916a42d241ec8b51125209e45a883c904b209c4124815904e2052401c82710051f3e41387ce90d321dc434485590ee2152422c87710891f3643b87cc9123228c448488591462212421c8a3108521fe451887e9117232444548839192220a40dc81b1135222640d888890e7206c439485f9036217a428c81b10a120be40d882e90e321c444c488790e2221a437c89710dd217644b885c8faf225c3eb47db916e1f6a3a8c8c50ea1230646187508ef723043a840198ef600623bbc7770031436603290d8a09f0444031904ea1db06bc87650918e3a4242879c7310e953f5e0488fd69fab02447ea4fcb81223f2a26fc09309bd02ae04680aa814f02340534f8580da3e12270c09309c1139604984e484bf01b412f42a181220a8214cc09105310a6e048829a853b024414e4f8d81223e3214fc091053d121e037848682c301ac0b0408380d2020a052c08d0149028e04680a2815302340544f7f811e3dfa0bfc08f02fd05f6047817c8307023c0c150f18e5e1d1a7bcc06d1ef143be0e2903580d640d2876c087021a06240b4407b8bce12b403d50778c1600d23c6c78d11521fd41714f9181e23e4282ec3ab03ed40fe07e808d055e028a76dc06b038a0582760cec1031606247534ec19d82063476d5021857203d481047eba0ba1faa0abc08703720e1c0888065058608241a1815685130224144502187ee0b8a0abc28b02ae1fb240bc5470b511f8616181b9070e40841e587e11152205a778cf2506863bc2420c81b10811f0645a87c08f3f03d404590770bce40fc3cf50eb8062119a874c06d038a0d540b050e7838a038a83fc47f0af1407683f828a9f1f02447c740c5818a1b8c80e424980ca09223d2c7a5018941de2829076a1cb01941a190588fbb1f7404d4ad395760f0456950e385e2038a3d8c8970f6143861fb81e4a1bf105482450dd90621e2286dd09703d5416682c80c4a1b30af4810483f916e20fa41ac0910592038a271c09309c501de03080c50f3e22d43c48077000e409217ec2fd01c51e8e062879f0f4622d44548789106a01d4004846ca1af0d7c1f944e78126139a86ac06d0596038a869c4a30a5d01ee03d90d1a0f607aa866c1b9010e4332867c3430fc9)) (q (ReplayFast.packedGroup 6 0x922999c55b028d4cc6297932fa22a212a996c04d01f6020a995cfbf090d4ca62908486a64f181434650d785ae435a992c4f72647107426f5321821a06340b5531f8e721da22cfc59f03094c762c8816ea183070416390c0a637018c0df87a6a63315242158714a62f16847475315857a093a989c1bd029d4c460db81110312410a3bac7750d514c3e38a930d8a3a19f421584e0a6074c0c40948679122219a985c9e713664c260968a5291a7234c476812d11b54c1e500865d13fd4c16456887b0c314c0e43485969fd33fa40c953018d724bfe39a8766a5fb14fc97dc73f0e290dee1bd874aa5f310d497bc5f90c314bd639c83d50ed54bce2a385a308d215f2978c4330cd61862977c1c724ad4bb626c84fea5d717f4311522f8c4a188c02f922ea5d31cfc2b952e78b5e1652972c44308aa00d2875c01f21d54b8e1e083fa815701640555165812602448b252e18e3a4b2296fcf1b1e4a19d4796489f90fa227a914c5f90c3622069148880a5bb11fc32a502fa05e01d296dc72b0bf61c1a7fac7351fe94b661db8768a5af199c84952d58b56404a969c6b10ddd4b4611c8624a59f3b5c766818b1d3d4b361d588d8a5970c2c197507f8e7641fa3bac8710f4d131638b87508987130c26287749f071c5c1e38f82832b06543a8495f8e4a1c8c4af52c99f76423a76ac093011a13f275dc5f90c353ace0488eb31d76062c0c68ed49d773acc04680911d36062475d52c7898e1652962c093011e4b12477c8d511ba04b447752c58a8216a295ec0d10052058277ac77b0f061b9a765c77b10fe1862759c08d0122023c7598ef5031e3b2a33cc8910cf1472628691c8a54f17f438a517386924af43a25139862644e276cc093012245ca75fc08d011e3ade75b92a71db2063475f4fdd9fba233275bceb71df14b0e0b292c18a724afe7c985969d9f200c76752bd8f0a22ca89cc16522714aee1868ff2a573024c0478816a56f00e403a90a1112d42663928313065e42641a452b58b564ace1de9012a5631c9418983b91ff54abe1dc8feea55b3fac44e52ab8b9617b2954c6b30de53b3e45987449d6f3b3c0c78eb6a54f06240c58ea08b27164c2fa8706a54b40c40a752a380b2029a950c71d1fd5406634e9018a53f22e43bc83888433086410d8714a53b022415a87a6a5370ecc05252998c7611ca94bc2fd09cd4a56045850f10ed4a4e16181c120d94a462f085bea51f03fc15280a6a51b07341cd817ca5171c9c3ac5289820a4a1e0e380e2a50b0414941c1c901c54a0616482a324ff083414c527d838e496a93dc051010536ee33586671b7549e633086650cba36ca463c8c7115549de23b8034a4d701ac9354fff8a7e3ffa93ac5f90c3949ce3878654a4e313b42758ea2a4df1c9c83a526da1ba11b23d6c1310f5a01d2935c06f0af549a62908766a4cf03f475452658a0e125c931d0dd08e5498633a901ea4bf00e42768098a4bb192c12f525b859a0fa2894c0492251496633a86aaa4af024416980e2a4ab1a1c6ee525381e201ca928c5550b0d492e2538555249601d2927c121073206142ea83eaa49b042c0888e92a4971eb4099524982420612923c81f07f540de0319036a48b017c01a5243819e03343b286d68fd70ad417187eb0509490615a8207050d48fe37182e888d31464234523d839a0e6c16983e8a4770e6c7ea523981fe029a91bcfdb104148d62fb861a87030e043a7414b822a05f20a2c14b003e0512919c44d0c4548c62a0855a88d3108c24341958f9e065222fc45f004611a2917c41d08c148b63848624a4570c2c914c8030659489e2a0855ca44b1c5c3bd522388ae1582910c73f0af9487e39f836aa43b0c04377521b8a7e157a90cc4510ac5485e18583c1069119ee3bd88910cf5485638786250c46017c20f8460a42708ac01a52118a7e1572907c3150679483622b8628a41717fc342520989b2168a903c42f0ab548162288622a407180c01a52018b5e16628ffc2d307dd47f637d8618a3f710bc30c51f9827615828fbc6030c0200d28fac5410b4547ce0ba82fd8a8e1692176c2ed05f947c636080e2a3df07cc0f680e2a3db04140fb51eb85b61b528f4c42f09f1479e1488686a3cb1f3c3a851e38bfe18928f0c71d11720c343bc838ca3bf1acc37651dd861a0e328ecc08b01124762447c8af111d476e0f08192a3b317e433d508d85a60e6c84651d78e6e1dba8eac065107241a4814906d001e09228e9c08b0a2221da8e8c08d01fa038a8e7c05901490f2e1c383caa39b138c273841d0a01472e3cb8832a393105424e91bc914f018c4538fc5029d471e3da8794a38b063c04b51c3807e03c42548074a383181434251bf81d613bc022809aa37b11bc86ed0dd00e946ee02680a4a373046c76d51b78ba646d62a385a2a367072c08d817ca363167c7bf51af8dbe18c435451ad8e6e1da28d5c121062e05f28d4c715042200d43008240a34f06f41a1814ea34b151c2e185a2a34704540e1819902f94686076804509e2026a8cfc17d0302048c2d1501f840e407a8cec3a70145466e0e2840903fd0bce1798fb4a0ef183483b51998c82191c38a5197859a0c1a8cac5cb0bd5109621384250e29464e41d846ca08b022415f9044a03b022415f8387203940be81782489e7b0d0c085908721b13bc67788f3ca3234324230518f8a7e) (q (ReplayFast.packedGroup 6 0xddc1b3548b8e2e1c6462551a3a34617b2a44c8c7131d262e463898a92eb231c4ba548789ce037c0b05485839a0fbaa41c127212151de0139476a903152401a547f8e7615cc38793bca8fb1ca41e08758a8f71c943a2547984b6194aa3bc0db09cd504e09692baa28b504c8a2486190c2451295dc71d25753f7e7ef9144a01b42448068ffca8eb147416a9472a8cb10aca325473854200cc2734da78b02160c6d354718e1e1c242b9546f876e405aa36c1cb023605faa35c3c117ad51a60a6857aa8cf1e049655465883a188aa31c6670dd14de67f588bf115a3f6c9bc8744a8c31474a2fd31909cd3e4e7c99454a8bb223444e86e6a8b71c9c34b8756a8b3097c13d472f8e5e193aa2bc12d1379515629c92e6a8a700d419294518a961c52a27c54b02ba4882a26c12d1355512e71985af1c41431607c90c4a89311fc9f054479fda0ff2a22c3b7061a4a7a32bc12d0cad510e22684b8a8831c0c197543f8e2e1c6c616543d8d2e4a2aa1dc1c301c550e67f588ad1ff950de09689b0a86b1c6c09694328f730ef43dc4933918e24caa19cfbb066150c611a862aa85f15fc2c08db4a85b15fc2c08dc2a85708d4312542988fe194a4c2c8c71309509e33492f8a84b07840c8542384260b441505421819a032c150802f02f9507e396876aa83b04540a4541b83c2360aa0cd0911f4d505e0e181fca82b0bdc37a5413917a1d62a08c705065d503e2fc867aa81b0b5436b540b8e421c945ee54098afe160460954078b0227ba998c0f32661425e0da9096a08b06e4822514981e6452280ec1b9203901ee079807aa7d701249f553c38a3a4f0a982c65d260918f6393863ca68b03cc9a2523f81f248fa949c0652525501607781e6a5231424948526581e64992927c1d5249d229e0df88a687970afc1e551af8a2a46ba79ec1bd1e7946f638891bc9f6302347d8519b820a466aa01c04301353dce24d8f72a63b06ec98e52998a2a4a626ddc65d1b75450e0769142a5130b3494451c5808247128bfc0ed22fd22de07b88b6916b03d445a48b1838222c2451c03911454f1628293c4a803073c9d553b981fe4ee29ccc0412731435e0e890d6a7ff196c91a525d85b249729fec3c1200143f60ea90fc912f039c44b459f839e167a7e5c2d31f9546c60e791b09faf19fc7eb4f8d85a23e329fdc41d0ac14fe631d82e6a3bb021c04491dca7ef148c16a80e282eb05d49e553f5863a0da29f9c5c30bd54fc697490eea7df0f3c3b453ed87aa4c7a9f5c55502691e8e3d18003002249b28dec39f074a3f5a1b7c0fd06dd092e8de824aa7d31c4432a53e781e20b9a9f2d03100e91dce28e82d50d021b52173d1bd0ee5077642586e3057641b429a81dd05cd4f8e29181d50eca177298ac20926294f8639b85470baa15ca9efc5d505f9346e33386611a354f7633386611c754f6e4d789ad0b0626ea9ecc6690cc619b471f53d78bfa193a7baca3f0cc228ea745ce8b09363dd29eac73f0ada0db26dec65b0cd2199c6de52799b6a49e46d7459f8246167a7d8c06901f63ec29e9c7bb02a94f4610282c3048d46ee07d91baa79f013c10053cd974a10dc5ca53cb8a8216920a5c1cf02954f2638a90c9278f182401a53c5882613ac26453c38d024a5a9e0c5c923dd448e0e280fd224510ee02584a10c2e10ea9dfc60b09ae1a12929c03b24a54cce011841d26320c5499953bd8e76193a369c20b04bd1b4636880e10da54eee15c80f91f3f1b947cf53b9854a4ede02c80a2a60b1c8c2fb9304a76b0c2c3835305a60a1d1299ac63b26694ece0cd80a4a763049c90d53af824e48429d6c4fd08c14eae2d0817e9f970e447e553a583624e929d4c33f24794e9e2c89310a74b03d481b53a3a73a3d4a9d0c1b1273f042c0a8539d837e05429cdd22708c143de08580ef007643da9ccc18f01d202629cbc1330f5e1f129cac70f0ac14e4e037806d0e7619529c8c5bb10e61efa9c7c7a910e616ea9c6c205048d18f634b863ca71701bc035870f0e1215f29c4c3a702fd4e1e3df88730b7d4e163a2900d065d4e0e07882b720ab21dc81b8789000a01ca7b9c4a709623dca463c8c7093641529bfc02500360ebc9bf53818412409282ac8c700de3dd2746c2bd20a9231e03780691d151fce4638ffc8fb71f6c3f94e899d1a1234744537f876605029bec1b103d54dee3928ecf25954de637f832e9eeb12b42588f74a1eb43d48565377906e41a47e1906d001a05429bac3ad02814dce2fe8624a6e31c3c3848578a6df0b0c86746579f764b2a329c6570e12194a9b6c01108e9488e29f9222a6d71c843ab536989b21a1299fc205267d4d9e1de900ea6cb10542645039836e40e29b1c7ff065946f600b800723794d862fb8618a6bf1e24418846ca397472c04c43798e660de43a4535da15a1e241228876a27f0c2c89f50b3a1660b929acc0db01ae01bc03593590bb94d6e037806b0a7e15e29acc5470af1421e843824ea6af07fc1d681f8a6ab050c9a9c3b1028d4d461e09001269f0fe49a6c82511a14d2e18583c10e521d6c46588d10ffe209419683f9043e0b7413c5349821640da9a3c5fd0ca94d163c78837092e11b40048074a6871a04341864ea68340c40aa533f856e40923b9c77304913fee0db81b91ff54cf6387871304394cee15083a505354ce6208848d08d94cde1029335858a) (ReplayFast.packedGroup 6 0xdec1d28c55211613041d394dd0e362c445918f9316152dce34e87270ead2d6e37f832c96870e84619837b074a2d0c5df94bf09ce10a46ee908b16e604b45d481e128ce4ba45ad44f5831a13d2619d1251865422e2f794bf09ce422c8e65125825a1c6c26088bf11723f6c44586ed0d1e510433b50a781fa028a665c37b199542961cb94b0a117008c1b74c338e361304a6d8c329ad31c34388864e999752fc2714c338e360dec26088b91fc630cc62ad465297e139a619cc33189a51542f58c3c97af0c2c38e9124911f13045cb8b9f173217e45c8888f0ced0dee1bd873727be0e4c3b54a9b8bee1c8c84549858d1e261254bc3030de9261680394b6921f1c8c5ea48918b0230fa1bdc3a506f622448f98a96912322441bd8093074a2a6ca5c890f09aa261461581870dea41bc5eb8500985718ac312845b240522462f5889096434c24a33900b194d22461bd83a509822e844488b2121e22e6c593c71d172e530c5cc4b219856309c38c90070d3a43c4614489189820e941bd8ba116421c745cb8b9b173e2e5480385850d3a2df44488b98964330ac6138c25185a50fc803869d1852161460488918a8e53aa1bdc3a7074231541bd4397a14a1bd21bdc37b11220e5a488d0a70de9224654d83a5012652e44879212872f332c1d28a9b06f60e9c04994b9121e0e5c6b488910b06160457748918e3652e426a809309822cac48887510ef6200c44894e3164e17f49b98623043e116c5d88035159e0c8c5904d69963615fc57b4ccb86f60e9c1cb83a11996315662a85ee99970e9454d83a7012652e44878aa90afe2aba487c3a7121d0e5e1cb85ef0742061c62acc5505fa05e40fb4c55820a1bd2620c73d06d92eae10f8624872f024c1d28a9b29720dec0c3890f07421c6c2608ccb175631541cb8d691ada1dec44894e321e2359a1cbc3a515360dec1d080932972061c4878ccb18822eac8d4812d0e3652e426a80930a8e1cc417e83970e2a180c9c5803508b618ac953c21f286546a62bf8d3e98ab35bc2bf8d40975731041d28ccb18aa3edc5d54c55825a1c6c62a4c41874a2a6c665809329720dec0c3890f0e3613048d492a7188631043bd889129c643c461f52a7a81243c42a3873108d215ca909d00b0a8e1cc417e817902c24bcc1cb92a6a35331142bf8c149a6f16042c18d369997024c1d28a9b29720dec0c3890f0b02160c5c0490f889a1404311877d0e22510c037890e97af116c9094b218a8e4ba439f92a708d12a762fe873d2995243e22685010c4618ac387870900ae46a2351c0dd03ed0dee1bd83a50d460e9c1d08a928d470dec1d286a323e62a72351cbd706f6537c8f9871b15622c84591890f0ea222e441288030f0a3e048058ac706161ca41e092e328fa0d2419783f90d461a8408593a498af0c0437a4bd786f617ac1d3858113610dee1d2837b17ae315c665946b025a2efc5ad946703b207842f78ba89997332ca35c3a116e5332e2f5812d20161c6c62a8e3298af16042f58a6c97af0e941bd871b09822f5ca6d8c57025a1c6c26088bf0ef63f6c44892cb19963334a7190f11989315e26094dd20162ed262ac7510f9e52eca124bd786f604b438d8bd7117e3f6c457885317ff0cc419787050dfe155c30b874497af17ac2c08a6886f71c6c1bd8c571fd6232c62a8bd707422ffca3594d528f9536616e823e98ab1c6c3a8882529b2402c62a54d98dea0b74a6c83a117fd53662c08c410bde07641ff437b86f6537c26094e929ba1c6c6268bd31fd6232ca6c947ca1c70c0c87154eb8e7611fc2b954e987422fea1bdc4c129ba0deaa73c1e113c90dee38d84c1189a1dec44894e3188e1cf4a73837b1895539e3a085eb1896160461e472b8e56530638c93e18cba424a54dca9b296a4f82a5bcc47189617ec3bd872d11224f363b3868f0ced2e4639194b695370e9454d8b9b29822a6c1d28b3b0e3a1304a6d8b9695370e9c1d28b91153a53041d28b9109822a6a7ddc68f28f92ec6185832c95370e9ca6e8a9a972353041d293cd168652d4096871b17222ec421b8fbb11824b2c42a8b5b0aae14dc97453cda9824f32a72c77b1122538aa70d3730ca6098437853cda9c20e949e6871b0ef6224426094dd176e2ed4a7190f1175d4f362f593cd0b022e3a9e6c71b118221543a88803025a160419793cd298d5386a7094c1a8ca5302a71c5fb0d3a19daa70c3a5167e537e26094dd8e36536e80394d98d1e1bb2a6bd22b0ea152f618594bca9ab08fca69c68f05ba1bbaa68c1e1299f0f047f754cd915a223433b868f2215532e12d8654a993087c31554678782519aa63c7050aad531639e857d06be194aa61c69d200d530627094bf8a3a1bb2a5ec21f06593b76a3284e09da73b4c76e818b1d5d52ee0b182fca973153c0bd85a4a96f19743a25411a822155aa35d46b18ad52d6211851909c152ce25a8053097952c628e86da9bdb328c1e08deca95f058c2cc54ad98462fd45e68c25185a30bca55c5af0782404aa54c68f200d26264638988a94f17e483854a585b61bcaa51c09523b54fc69f8857aa9431cdc38a5473819a033ca39549fa1220cbc1858c6aa93b0784534549b82ca2bc2a4cc1370069525e333866b18214fee049803502824feaa4aca692927161451c54918dfa1d6a7f0cfe10b35523e33386691b8547e622c91f8a91b)))) (q (q (ReplayFast.packedGroup 6 0x55ce1908034aae328cc2c08a36a70701949c14ce985b2097a641cce9078e320aab7cf3f0bce3c22ab4c36906da07441f754558e7e152c1908714a0c33df401a81370ab936b6ab48dad28a938be9f185dd03a6418270ec75d251638742d78e2eaadb4ba4ab5c73f0e260da2660ccc1195d34de2c08c649a6734cc69f8d570afe35b2699cd371a6555a66e48e0f0afe38e26d6c5830b0236b2ab0d47d2ac21d62ab3c3b914391e8e03387a2aacb337c1e38c78aac70f04ab0c3bd18e1557e0af9220aabb358c2d78d6caab7045c08c8714aab3033c06f81feaaaf06140d54861a11e0ef44305555861a0c2c63455538bfe50aaaa8c11d0af14076104901caa9f01ac06b83ef06cd55362a785a4a8131d147fe9408aa971fa43e855498a9a1382a1cc7192871134627e91cd09a23ee2aa3c9cb0b06271aaa2c73b0ca1550e2bc917b0ae55506390872519b154fe32e8667189d54f606680cb07e154ee2f585f30b9e47baa9ccc590cd2304aa9bc5f90ced49ee13e927b04ed54d632f8e50aa6711fc25d553187820fe2a97c5cb260154b62d585eaaa574d343ac552987824024a1e55278a7e54961859363a6c61572433c67710ce1662a91c4830c9d2206440861aaa431cec38a93c78c0e4f1aa8fc44b09f152fe30494beaa3b11142b0551b90a21f62a8cc229046e00d2a8bc73d04b6181c23c8654aa2b0c2c3948892aa2711fc25a52d78e4a1c6496b5511a12a14baa87c6b90dd9543607c86e305762292a85c3030de153b6a7687fc9b1310dc21a8d88aa134ebc62a461d8bea1872a83c5ab20e9541637e8596aa0711fca3c5501885e1872663c3c1198d53fe9fe8ff7176153f638c8fea9047208c1fc46798ef617e433c5237a46e0cba93acfbd24e9440e0379102a9f70dfc7d254a78e32529aa7cc5770af2147c2ee48238f06208aa7bc2d5235953d639a8768a9e7152438a54f18e2e50e28f4c4c123d153be8158832a9db3f8c2cb54e9a5ca188aa6fc69328f953767f588cb0eb9536e28d84e0a5cf16ac97353cd8b564f32a6acf8126d5533635f86eca9974b6c2a98c54a98b11fc25e54c386163152a5fc2550ca952ee34794b788fe4ef296ec73d25b952c634785ab26d552be29c8f86a95b00840198460a953014c13c547f847618aaa3bc5810b0628daa35c5851be1519e3928723195151566fc85851b2d3306660857f1925510e1858725068d34ce6998d4ca8131c8c6294c25984a304c621857f1859309661294090b0a3022612cc0b0b063092699c5851a6551066528583191550965388a3f0afe296a474c8c711d1507e39087250e463342a07c58513b94fee32a864f04b21b5a9f0c66d181d3dae0ec8fee9e233c447b585e71e253c462f185e11e210c8e191832500694f2609987d303cd4e2e45c8fe31f0d4d8e0938c54a69f1a4c9b552f3a0121d5a973d00926d5484e9a78758a407180c2fe932aa1171994a1c50278caa147416c86d6a03304b4a124fed9fda0ffa721c03506464f226e0cdc10cce19b46d84dc19c8619ac6e04cd58e421c9466a4ccb9f1622b4381936291031bfc44049858b5e41d21bdc37b130a332a7f9c127244d3e4e38e91e49c031cec9e44deb8db61bc2665d477074e52fc27380330062008c21493fa98ab1c747f94c338e322c52488c9110dd92efe02a80ff01452e6e041827e968700c40118140964f180c11586249643115c2ad422d8c0608b43124b018e761c524c2c37b297205d43b6c5410ab6489c02e81408e670154280472f83ee17ba396c42f024e158233dc73d279110ae093855c87c70784971437b8eda0dec1d28b9a871f0f0411f437b86f631541d089850e3a0e94665867b074e1db41bd8ddd098252fc273842b21160e3c980872f0d1e401c7008d4f1bde2c040f08b20871f52fc273842908561ccc38e84c107c61a3c593872d071e507a593d0071c02353c6fd8ca7078240621f1d4bf07c613045938ba0930b1db433d837b184e1c646ee84c1297e139c215898529521cba4c2c76d0cf6332c1bd94bf184e1c643a084c118522d0c4c283e296871c6426094c3185d1cce18e87330e292c2e7ed8bb08cf70e8433d488f8e3a424a33dc37b18aa19ec3b6837b074a4c045df8b0b0d1e223a585d4bf07c519ee1bd8c550bd61db45a1837b098230cc2fc867b1a9635646ab8d4d0b5e2c2c6a88f930d1e37aa7c9c677204e4daa6f5c37b1bba51fa33dc5f90e3a37742608f931bd6383c6fb85af161619ec80388c111723814140868f10d23e0490092e727fa058c29b8caf298a47ce18e839e9f2737742608f930e3a4494803513f878244fa8d4c6f10ca609a425e51258d1e51fa7c9c71d17522952619c76d14a52ea639193e096870dec5d4876d185a0dec2608b43260230a46198c55184d30ce2fd94cd17212d0e1bd876d184630946ee84c1185e16bc5a1946509ce1474a708b0b18512d0e3b68c2506f6308c61785af185a1c84a1f84c1184e41d4a0794ad11820edc140831d10d252bc1cf4b0ba9c6409c5b9438f871e1c523b6c37b161637745a184e708521cdc2b943e389ce1074a3b80930eda0f841f180e30de603fc2804bbf89c62d0e39b918a965b1c6c7f54b159f7a4bda587c87110712c2e1bd8ba906f62c2c5a184c1165a0e9c38d8b151f262c3a596c3a716592ea61d2908a96b7200c5ad4b0b9686) (ReplayFast.packedGroup 6 0x479a46dc8ed11ce1cdc39f926b0b56240c46f88db00da01a49a54ff79fee4242af1c3b926e9416628a820520b1578634084e0abbf203c9ba55dd825a4b2a9bac30d071523fe407838a91db23b4012801b26ea4842476c8f311fe160447648ff8e6223faaedc12d18a9576639195d79f2e1d12aeac71729ad574e18983b9068d5746359920aa9170b5410c933aa68b141c9a2523f857648fa1e5c1b9079551d634094749f6307547d8540381d6500a8e2c0e923894cce38e948a83bb1fd40ee442988524cca9dac71d27694d76032935c8987022c2614ffb835e3fea9bbc06326ed416631d9059266955e6251803f00e955de3f1878f00e6001c124526da68a125c7e1889b002a00149365039810e40e2968c05d1f9e050a91bc23526e5484e0278082a3e31cd436787689be7188c59392e49b4f04b48484d9380ba11824c7c6bf23e1262e167928487b30f641eb80e292eb48dcacd49638bfa4b42463c5c31b4e364c2c28df28f0316bc80040d981ba037c36b406b8d0e3e3432c402787620ecc1d383ad0dea1bb416e868f004e25d44c588c7131e258c39083bd2425009e013806b0dea0c0c1cb86ed1daa03642e4851d0bde069c27e40d9a3de55e4071406b804e4f0459383a7075a55dc22b895b0c56188c10f870f0e221c242b081372b9a00d403580d701b20fbcab68780ab9b023404984feab97023c04985a8ab8f11a427c55b782ba4dc2accc15d0af256842bb557582ba0db2ab6c36b04c60dc2ab4d5732b05558e389921eaaaf0bc435e86f0a9131c2c3868124a783116ca3f539385e21adc37840278766009a995c0fb014d256e30084490c45009e01386f481b71174a3f4027804e036c97593730bfa112422e822b12b646468c8921092b714fc39d939324221c5483081270612245c62a8952922f23d42c288ea8f73180c1158253063e087206dc3a706020bc448b80db0c56188c130826d2b95036e48b83a70f7256ec17880272912117422482f10602035406d80df2ae60fbc4ad80db0892117406a95731f7e1cfc0ae921f04ce0dc2845c36704c218946f3c7110e120daa4adc6030456094c10e4917804e245c31189338e1e156a48bd3c104de09b4aab823b004e0e9c130822b043e0c041f587b905ba11243109569026e15640d2819f1f7e4cac19385ed1dba1c542d585a90ade245c4c58de7006a558c4c0491793ae245c01a893312ea231ca7f895a922f422c9a88916aad348440135557a78208ac11d87b905e2009caab86230e1e18042b081371f7e5222aabd3c1043e0c043c0822b04761ee417880270892418406a94898db61bb29e0c2f106060c04013862b0c4a1174301825f0706020c13d47b98602009c1d385ff0c461894224845d043e08acacc8541278224cc4ba88c729121ee44b153c1a58a4182013c0270de926261b6836b04ae0fba013c0270c461c24388862b074e0c04178826104da55a44c45191834a17ca4c4c027074e48bc975862b043e0b74180898905e21bb42f585c90db546363e1878a804f009c37a46498c921c52660c5ab0bd9009e0139557074e463466040278036009c230518d85e20c0c18085f303da0fbc9e086250e221c248c8801d23194f0611d826104da1184016841b278255b2660c3032aae330411d8461005a009c2f981ed231927ce1de89f2aaaf1bd4ae69135074e0c0cadb92a32aad44d69b985fd04b6309411d9134aaaf0bc490a95570476571caba55cf83aa0fbaaabc2f106023f3c90a86250e221c248c8805d0dda1b6c98695c70b46555aa34c5ab28d1573637a82dd0602330410f8988a27f168c2d491b7039e038a660c30105e24dcc31287110e12180c8c8825f00a60e0c13d4c258e7a19524c4cc251a6636b489f8c888f0324cc4ba88c7131e256c4c483c129fe0c2c2f187809913322466055cb8e221c24ab4555781be5564aab55c980ba051aae3c6ed0a461b6aaced59d1b0d53ce39f94f2ab8b170c17e55ad8b561d6aab1c3eb2ac63cec73c849b147d380629f8e00a1171c5c5b5908b16e156a6358868690c31bfc3ad47b9877a21843dc908f0502058c3fe86870b4a3e043aec68f0b561d72accd5992b52569c10695aca8a31ceca2855c39f1a5512ad7c0932b5d2d2e1e083bd169557061de838aab7f55cc97d55bd8e2e3fb2aa6c1732a9956ee164829ca5f7151c97d55b985920b3c34355b7874e48be91791e2ab6b0b2414c55b380be188a8a1c045228556c60e5811b02c148be2ff922f2b3156be20e8034ab135624676858319fd56262c09588ab5b038414c55ab82a2003443b55a98bfe1a1c34586b52b4f519426f55a58cea0a1aa20c42909bd3226a20858519111e063c0832ca87f1c74a1f55a385b61b6aad0c51f090d567e3949216ab3b34bc1dc8cdaab370ef41fd55998bfe482c345820d2b01565e18a92faab2b152c09255938a9e05ccac994db0b51564e2d185a509c205cc7df559182224e920b8c1710b4932266448c8b0b02324aac7c03d24c93bc639e95730e29320eab18c829bcf336c72c8de71c46131c778558d877a3182ac5c41b2af956262c28ceaab0f0db408f8714ab0b033406583eeab071cfca2855818d161adc14c557f970216045be557d86320c6c01a5573863e55caaa7c06d01b2553aabdc0cd019e1b6aabcc5cd0bdd55deaa39424aaeb1cfc230841b0ae5)) (q (ReplayFast.packedGroup 6 0x79ab56c25b0caa1c441b456858e6a1814b4256ab88d213f2b1cc03300620c9a9cac457272a48322d4c0310a9a16a4b1c85a2ad5302440499150913f19a444f552b8baa442a188c3bd2a56566a094c31102520cba481c3bd1206566ab53c43725ed5a9639189e8ad4719745404c47aa7e311c3308c48ad43071c90f569f830e472ab4ec40721f95a6e08581529d9f1c947678bb0ad3313dc8e74b0f961e11cab4bc83110515a5628396939f4257aab48c5092661472e07695eb09da472ab47c25f04e95a2e0de939ead0317dc765557981e655e2a17c4ed266138ae6ff942f1c5559e62c19678acff368ca178d8eacf316146f755df8d1e4daaa3dca3d0cce28e2a31c5c90bd5511653a94278cc229e296cc58114d54b0e2c08a6e9c0b37fc705865b1c094a7e36086ee9bf719843338dfa9bfb37f432e8e02a0cf16045824fdf93161bb27d2c0492bbd031607c80c494db1cf41b84867898e219a499c729078e405a1bec6050d0d0d2e30286c30d0d0a4688e82910e6a24cc53686050d8627341be83af0ed21d9c1c1834b06a21c542b2865886fb29b4361967f14d2543c5378291223a29c430286870502273446f8a110cce1cd41bb837d0ed227941db8fdf28f524ceb3f8a692a1e29bc88e8a710cce0a44499837720cd24ceb3f8a692a1e29bc88e8a710cce0a4439a893306ea27344f285f9074a0ecc508830d1f4a2944a1b8c549f4b599c29f857908fe509a52fc719212524ceb45838285233e944998a6d0522279494f89fd074628443028735062a1c5436191c12cfe29a438c87670b56167452f83b125fa26c49618a50a53f0a444f2893314da1b0c3028687050259fc534950f14de199c38c873525b228943b483b7079e2844189929ea5b31c941408745115a203c7bd83a314210a464998a6d0d86181434382812cfe29a4a878a6f0cce1cd4a2289fd28f60c2c45689cd101e0a4450892d9071151164998a6d0d86181434382812cfe29a438c89cd05222844a22825b0d861814b488366a84f28dc38c8fbd0c3210bcb3c50678e325a02499d67f14d2543c53786670e325a04b4589e5139a59fc53485f92a1e29bc33387190e6a18b447a833f2d1e186c10f822104b64ab4a31836d06d20f944998a3704ee3cac17a91830a0611f48338f4a9267199c97b842f284e294449992fca8c717e412d86670c36087c38886510d1e518c16e8276ad231cd432c856d0edd5a3eb3f8a692d1b1c647de568b875e2732b3dc5a90296168a7d2cfa514e159e6b3c85832cf55a26302968788fe1b0c9de56858d86193a899c02122655a0e07890acad0322eca3d567f8bfa59faa3dd47b13f959fea1589ccacfb04040fc567b8ab62942ab4d5690069262e291898aacf3160c29f8a50acef1cdc2ed876aaceb0e0c13b56738e6a1b0c32856718a8e5102187c30f065d088e07882b5040e00f417187db044558c607886e52c6159be2f281e8acdb018407882b50f491e363c690acacd7199c58e56698b5e4daa9e4c10b03624f22995c04d2655599e29f92110ab601746ec5665a42201742ad565f878e0c4c1c455a98a46593a77bc6052b513ad6b2f8ef71d69598e08a81190b49598635891c0acbf063c75a4f3b9e7618dc78f565da0e62a32126c2c30499596e31b9628acb31ceca5f960d0069595e6bf8ce5078e31fa9fcc51527f159560738074aca706cc07b87a8aca31b4436a85230ed5541616a82a0a69b0ddc12d82768eaf16bc7c08fe32a0a1d5a75ed34d25c53ad675e81891d693bde0c68ef6ac9f0b6c36b564d8fae1fdab25c039012d4b2638b92c8ac93556c0a0564784320a62b22c21907560a62b21c51b0b424c8ab20c51b264558fe3c7885d0b0d58f620a850d08dd58ee0ec85f2ac6b007cb1a4b6786260e2a5a2cb4521222d9ab1cc1cf02f958de3fc88b4818b0aec06247eb840e1faab1ac03108c5055e7508e911d263a640ab8e9aac6700cc01883272191436e0d890db029d58c615a82e8ac5f20bc3ce513d81ee44f2b16c04f1bb158ae0278146a66f04040ff4e3f9c4a37ec2c08e3e911318cc99b87e7111219bab14d1d508de589e0089625802e4092b11ca2f14e607844de51638926458ab10c41d29b52c3e58786a8ac3f197431f561d89b216a2665c5c50b49220666586fb1101332e6658744ac3703c48598074ac33141429856178a7e11442ad5615810212f2b09c05f0481461e1bf8239230e1892b08c1390ab9583e2d585a2ac1b181c2418654ac170a0434456098e6e1d9c2ea96078a36137ab02c7130e1a15dab01c13d244d58064e6858113953e0e34b86611f05227e29484330dce227c30c55ff8cc253c2afed4fd115957ee3028650abf33df42ad48cf87a61032442c885119d57de57283ab153151762a58578a0e750f483993fe8f970c4c8ed83b90f961de41c54677a8ba19daafac05f2b5d46d62ea91b48cf31c6433c53e7856e4f9a7eec7291fba4002af9c1c302f941060e39040a17f018485f518d807604340c480ef02d6463403a443b89d610eaaf8c1bf273d4ce62899338abdf141c99c55ed81220b4407155eb8a1a1054236429d821a06bc0b5421b853a0a6410d8684abd3178c0da9404abcf046ca00524b8076492aaf2c1bf029d577e208848d2697155421c51e78bfe1a1a481d5df103d23b6078807491cf1e3c03a48df8c0a) (q (ReplayFast.packedGroup 6 0x141c0338e5d259e11bc41c9069110e21c4425866f0ce246bc356853529fa22e4465888b23b241b41e285b3201d4b3e37182bb01f218c424a850700ce0044239883920d2221c438884b20da19c43568535078a16cc80947f58c62125428387f520d211ca8cece9d057603e424b93f91d323ea67d4911f84c63a7a7d4cead0c62563c74b449989323ab2786c1ad1e1a3a5476d811b1d2606ec0dc8eab1d42101c88f80cd2a7a0fa42e583a703f53c360d795b11d253b5e99a8ea4912b0b1c28584870ada18b4755875503821ab4948886f11293ad636f8ea89cfb263c3794e77a84a3876ab894770293161452840479c3a011c0ea81c71f6e17c40a44e1d808e192c16c852108d2121c019842704be1a2c1f386da8293011c068864b05b21484036847702920f9c36d8e1d0e1e151c2a5868b1d1e39c412980349ce3113c03f84be9c3b011c0ea958d029106ae3ac87211c39052602381d503a2052439b81ab042f14fc2bb41ab9d6206ac13486f4835749740178021028e01b406580d1008e14840a483d9070611dc0e681d50d664a5c3a9864b05b207440e381ad0dba075c17b8b27042e061c0d580a709d239dc73e8e711e163c3407985e11f5139f673e8f4f1e023bcc9d38f529cfb03dc2f391491f5239f273bcee91cda452476b421788ee028c25f84fd08cd052602381cd24ba085c325852105b21b6c345802f0042071c06586f504ce0bdc18083eb07460e9c73b8149233a515c75a92cea8af26bc4d8858113752da65b48c6b199a4c14ace4ccdacae349c1dc8cd098d733346bc83b91a412da66418b4d260a2d8e5b18c7d078e338a5b1c3c1077a31aa5a6d65707820ef46364b4b96962d345b183c716f12d2e5a58b6107722da2788c5650ad6207273cd2b706e74ae4ab38a2e83af1b4c13f404785b2192ca2b842308d21484b3b86db0cfa39e47db8047101614fc73b8e8f2b2e0e8cb019231244e175c2d2842f07520ce40e185eb1e22075cb1192b906e60f0450541d783ae3c342f08f0aa57325145044f119e22075e5348a71260a29aa023c2d90c96011c0eb802104be0dd40af8315243d075e16c864b28ae108c29096770db619f402383a301a201b4abe81d724ba1b4c01792b90762050c19e56199906567295bcc831a6f4adc1de8939078234da95bd5650b02496663d83c719c13cc62fb961e9d8b35646b785811b0d2eb65e28bad0b022e82758c3af1cd50dce1e3894483af108c068957d02be565cadf921f2b0615941b983b10bd607ec0c181d69cf3034403686250c46115436982632c3139de3258469101614fc7479231244e175c229966302e205020f2c0ef03c9011e325945708d2108c068806d008e074c2eb85650ad63a3c37a826704d212fc22795fb2d81011e02386f49ce7355c575812d180539be09694c29cd758044ea493fa60e281a10ac93f14b9011e133804702be581490f404784d2515c290864b08d212fc133826105b259dc36d867d035a4974010802f042a496427484f70912051c023856900f315c438a4047808e3ba474f8e6d01e64ada023c0471d8a3cbc7988e7700821784b48404780f239ec73c8e731cde39ac73e82bf008e018c07685090fb901e601d80790f121e2c3da8797273e225c75856c1903a4972b0cc15f2bf755cc90f558d82be531e39f8576934b272c4d2812d137d3bb6a638eed09de3aa2a63c4f109d63a9a997c0f3265e3b42a2bc64b05b21484b3b86db0d161c4410b825f02be487c95cc2670de9496601982170c4a119a8c5c5070bce124c29a50958b9e462a77dc0e7256d3b4e2758ed10cea212441f84ca9da313acb0c4ec1858a01da75cc0f3095a4cbc29a4eb3a12a14c2519c41d08c927ce160925892cb1ac4afd495da06e4ddc4a5c01508d925164f989f4927f515c4f84939877a0f046344937824205f2494c555091a28ca491c3c12b1924766588d090772356248ac103120f014c04149018456478a47ec12d298e315247dc1e1202123be29f8b0091b31c5c11f485584b609f22abc9010aae215446c88ef12961984b6148ef91b2215448083af125219844b1892291b323f442ac855076221542ab83b31229215695c88d911de3b542ab96c1120200a400e8091028224fc42a865d1dee250a477ced50aae5b04014801d2d5223640a0885491b30ebc46c48559272241c49b8945098e024c046808f1d823b4477d818f1d71155e2ab83292d82023404788550356049c1d392bb11c52156014801d2d71155e194801d0052051c2ab96c1011a023c0d588ef12021c5c47b8feb1182315445f88ad10aa0c347ed8bff12ca0e9448e455792025b04194801d0052051cb54808d011e06ac477871711f623547688eb32d520354069808d011e19d44608ed318aa22fc42a8705061a0c2c7ed8331043e4dcc31586db085e155c4b291f312b93b46049808d011e3b0476856c588ae5732b61c9430bfa50ac48a56c181a2031c96681f70766236247ec8fd1202199c47b56bf8e42405a54ec47f153947968f290109d7b3af49fe56bd8b564bd2480cfb712015aee217918ead73050490856b787aa4602803c719200d402638e90088e9b0dfc3a65327812602449934eff878e3bfa4bac30d12e93fb60f08fecad6b1c7411f53e98e1a4fa2b59ce970c2e3a8a8f9c091011e0f7c8f956b18126024434556af8316) (ReplayFast.packedGroup 6 0x164475390bf264600fc75156d38f1a3a640328ea911523a440e28e9501ee141c0e58e93010e06b40e88ea1058641b483480cb2da6020c0298ea309164582b69cea90a0e22a474881cb1d26021c0d6878d1d3201940e28e9501ee074475082c30f4a21bc836906903a63aac06f80dd091242ec36e929108e64a643a9862d0db23aba454cea911523a5407b85070f1a3a6403281ad2e163a840e68e93010e5c34b69906d20d25b8423956d38f1a3a6415b8e9d1d5222a474a850701ee49b4b69570d8f1a5b7474c570b9d5222a474a850701ee1e3474c82c32dba4312454cea90a0e1e3474c81570386071c7348e931d4203cc45456d3ada639a2b84d031215d5c063c68e992e0e3aac25890af0f1241e43da92932e023a82b81c78d1d3201940d69051010e3a4c0e581cd2e053b061628ec0ae0f1e3474c81ad03a607547489705a6de3a82b81c8871d4145b615084e7070a45b2b7dc4af2df51e363c69566adff03d407896fd9d2a1f6c734478d9d3e09ac73496fd0f221fe4b818ea10f1a3a440e296f7a0423a523c6ce9f04d65c0cb7b8eab2dfe1ed43c68e95038649349ce5703adfe1ed4b80c1ad03a20734748924d02a15bfe3c496fd2d65454e15d9152adfb3ab4ab380f1226151de0e881cd28ee3a42b63d6c71d415bee28490beadf31efc41d8472adef07540e4878d1d295ace1128e68aacf4eec74e478da7761e32a3bd04f1d251e3674e8e691d420fdc15c80ef223e1e3474b53bb84ce3a7a8a9c6e105d14416037855701c6495c15982d7059a3a6c74c8e9d0412441412480f10fce206c8a986752ace3a9a2d9c2c50a06147c28c86ad1d563aa475384af01e646bc2d98534a71b03cc85f52ef8a5607ac1df823ea4ab041487348c78a0a104c265488984d25b3474e47db82ae08961358e9e82af3aa497788891d323ab42ab810100d24eec752852124aa3a6c15e8209044a038c87381c703863a447508e9302ae0d0c46387e10ce618b43a986da844b222474c8ead059e3a7407c86e528ee082415e8ea31d2e5acc02582e50fb60892444c88925df014c7568101010612cc75493bb1d4922267568e991d5e3a8c97784a528ee2222977cead0dc25b52444ce972d6622228a6d14d02a912a624484a9090e106c75152558a420404034809125de0b5475080e321ce0b0c0e18e911d260d0c82787bd20524e34b7451058aae18dc3198ea5220a3aba6e1c38702dd225675786e30a1603e431682b301c211fc44a8e9100c606f48628e9905a2191474d929d10e21aa435686750eaa3a9c7558dc324a943160de80630686421c836905720fa004c1275087801a003c8434895890622526e1c5c3244e43c473b48c7849e1eec82746a18dc643122bfceaf0a2a145c2888ea51d563a9c1be847f1bba48442e185d521e236b435088c71b8638cc2bf8e08adeb3a441af8ea0a4cb192c7528ead01ca033c06580cd018e499473481012dce3aa474a8e9d0dca0ad417287fb10a2462a932c64b1d4a3ab4072803d093a01d43c4879124ca1fe474e82b505ca1b9475452659d524994283850b1d4a192c75752659d5200f431696f524ca3a92b7ac1051d2a039403080890c963abc16088c510ee3a440da92ceade73aa42838509259e3a92b78c5070a123a947888eaaaddf101487e56ed82c23a4287dc2b50f1a43ec14251b9837e06ec0da8e911d2646e474a564585ae00bc09096450e2a560c39d825eac8b00bc16b86432d8e097a7c2c8312d8e3e147bc8ea50c5a11cc24e8eaca177142485d5473a15e39a28bcc39b0b3e075416983f307d21d8cb22479f873601bc0ea851f24ae0394169879f1d3a040c9408e691d2e51cc74c9189067e45e474f547385ea3e327f2ce9f04c63a5a3cfc39b0b3e147c0ea92570f3e3a9c2d094730ad606143418fe48f3f5bb41cd859f0a3e07543cf9256a84319cc150479f81ca018c282808b0f4a1f5c1cd80910bce1e7c0f5818707ea4a34a10923d003e00c43028ef0addb018c23495a11d4e00c494681870f3d5bae3198eacadd351dc74b55ab9096211c82d95aa8497125cb6e824aadcf01a408180e2adcb022415f906ca48b432492256e39d3e0d5474856e1892a3ab2b6fc46f2dbb18dc75656db892600f4b6b56d98a163abab6bc0f300e95b3e15c8ea0a777155c080849300d2141c03396d70022105475396d92d9e1474b6d86371d320b6407181ad0392071c7558ea10bc24eecb6a56db8926141c23956d7adae5b66757866f2da95b5e249850708da5b3e2ab8101092601a4283883920d240a442596d72da63a74b6796d0adaf41a442584930a0e148c75585e12da25b5674e96d384e63a7ab68c0f90dca14d2b67c5e11d56072407182b305aa0b6474d8e99041218dc12456cd8cde3ab2b65c3551d3d5b2628a8472ad8f0d4474f538181124e02b61ce9b247a3a4ab60c63b0a2a41a483e846f2d23005c99a565781f20b1424b93f8ac3f155c75656038b423772acec789215d563e3199571001e3f32ab8c2b7204a4cfc1048e97205f3f2c74d4ec18c6640bc76055678a3201bc92b8e9b04123f32a3bc2711d3d5096438884ea74f3a44967c56d1d55476674a81070366459c750502f8006003c81751af8116141403b50cf8ada3a42443d0cf1d211fd67868e9e8cdf1fd4337923e8ce30fdc750466f8c62125415d86e301f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa23fac3650fe941ae339933b1d351fd6757811b1d2606e405e8e9900ca021c05987770f4a41b443790690fea3a9431d88a7ac4a11d23fac11b1d2606e42b68eab0eaa4a447544777823a046c28b85151d563e6c75240bdad96047c08e802f04be02f475286498c8a193438a40bd823e0474017825f02363a4c05980bd06cb22a475442f9899e0e14a1040bd844a39a405c8eaf0a2a18b40438ead093a1fd483540b3805e0acc05982f91d5e0d9412f80bd1d22047408f80b8817b02fc0848151056600bc059836504be3ab431680bd1d4a030c3df883b1d521254239436581664eec74e82b92d8d02f605e80b306ca3a9c21d82f91d5d10ee017925d0cfa515217cc2f901650d9605983652d8e0c8405e82c7057e3abc74d867f2b050e461cd8e9286cb130405e80b3056600bc12f925d238102f605980bd1d5e0be615d956685470d940a740bd81660acc084802f017a1484291851d1d523a947558ea70546097c19f96e105f23a44af283659f8a57aa17cc02f01660acc151825f023e0d941af8ea129164932151c0bd0a423a9428e8ea7082a148c7558ea90166030c0848031003e0094014862d1d5a125423788330f860a8c1c28323263a02e40918e92854702f4366862d0a3a3a9c2918eab0a423a9405982b3021200bc03b82a11d360afc75083f321ae0cfc4538e90817b02cc1598025005200bc03b80e3017a0a8474d82b51d3a0a6c9328fe485370c0c36a40bd80520acc012807701c602cc018801f005e0c8c2a580b904be1b5436d830307be5b3c74e40b98c861922059ce9905860af47508e9b07223a6415b8e9d00ee00a415980b305863a8401280e3057a3a6c1628eaf005e0a847ea867f05f251541f440b39d323aa415e8e9b056e3a741618ea1058a3abc05982b3021200bc03b85231d5602e405e83f320820fbc150833f06423a541fa84050cfe1794ac3836321b63a4205ec2c51d5e147475385211d4a10542918eab1d520af474d82c31d42030c084838507363a4c98e87c520d25b84b6f40b9858a3abc28e8ea70a423a9420a85231d563aa415e8e9b056e3a741618ea1018602fc05e80b90566042401787530d920a6c15082a3070a0e6c74b8e93040a164498e87c50f921ddc439803d0b7a39a42f2843aa52f147433e9296a7a7070478683531d414f0e0da90ba8b6718cc16282490fce214440d85b2a6ef142c754524d857e3a6a8ecc62d0c96226475251a78a160b1c836514d90e620ec75190cf2bde3a92867c4890bce22a43388eab0a1206d4776c52f09d2431474746718912179c75696d10a1619c475747f791523a9c77685050a5d19c60ec806f05ba3ab42ab87f723b219c23fbcead0aae01bc3fb8ea10102459a3fbc6e50bce22a41fb88b50fee1f5c9be90ce8ce3076416e8e69020e459c338807aa1cb148403b82cf2c3e5b9a862c58f0b7528c607780748f3f0b04ad2478da6ee11b2126cead049a108c20d8ea31d5213ec77684a11461093628f87db1d2a56842b68e91049a3a643258eaf1d5a155c3c68ea907db142c1f6478d80ee0acc15d878c87db06c403188a90bce1b7c25595ab0a690936756824d1d52147c3ed8e9500ee155c1f682b3056e1e36b738e9c87db5684316856d1d2206c41228ea111524e0481c8e9b0f3e3a4a126cea90fb63a542b68e9103621594ad0862d00d201dc061850b0a0a3abc75391990126091475091670eca0b6c8a6833f07e601f4191424586864f4c1264077848a39a403b84891d52032c04180531d461284756424580ee06b67548157895e3ab203bcea9115201dc2848eab02ae5c1c73441578f1a3a6475480770a123aac0ea8ea103a63a441a181c91d2a073c92688a90bce469c86d40779d5222a43c68e99035a09140ab8e95218a01dc75081d1039a0754748924d1d56179481b8151058a1efc42f88730b16161c9488b2d0e420fb203bcea91152091403b8e69218a055c74a878d1d3201940d682c30f4a1f5c8728e9103a63aac2f281eb234f0fdcb6a50e58f1a3a6475488a9218a06b416190e4a18b3aa4454878d1d32021c05c8e930396073474890c51d4101de75488a90f1a3a6403b80870006003474981cb039a3a4475093e5234d01de0ab8e951d5222a4122878d1d3206b472e970700ee3aac16182b70bca42bc3c787d7047e07aa0abcea9115209143c68e99035a055c0e181c71cd23a4c7508087058601da454c0f301ee5bf221dc7db1d29091631688a91d4a3aa43c68e9901be03741228e690fb63a54a3b84b31d5a3a8c31985e71d5e5b4c4548ea51d521e3474c8065035a10ec9e187a510ee21bc423852f09d23a3c2c785d70b763aaa9e1c8a91d4a108c3c68e9905860af47508e9b039a07549e1443b9d521e3474c8065035a03747538eed082614bc4258849108e20ac41f88770876132c15e82b71d2e19cc74d8e9d041a0a8c14d547791523a9406f80cb090e008c0414245ae021e3474c82c3048a3a84b849476ae033ab4b8080032e055b4e044808b010e3a6c7538e930d020734b3b86da91531e3474c88a91d22074475082c31d52071474a80f72da639a424b850705ce18ec7578ea911523a440e28e9501ee141c0e58e93010e06b43c68e9900ca074475082c310ee211c0e98eab0bca5b4c73484970a5e13a485d86dd0f4a21bc06f80dd0c5a1b643a985bd0b1e) (ReplayFast.packedGroup 6 0x3a4c0438079017a0be475782cf05b60b5416c8e9d1d423a6c74c96ff070e01941a08ea50ada3aac94b8ea7263a143c823434180f20be475782d91d320b5474d820901660d04b6e8248868301e417c8eaf05b23a64032811b1d260b6c75082d51d360e1c10482cf1d3a5bfc05e80e1010e02cc08480310fbe41f483187c320da0a2c0b7850d0ce60d0217cc07905f23a7416482cb1d363a641a287df099a18b474644cd868a1f7c03c82f91d3a0b2c74c82c91d36082476b807905f23a741658e9902363a4c1668ea105923a6c1c3811d073e1a3c7cd91d71d563ab43aa86331a4d0d1608d8e9300f20be474e82cd1d420b2474d838705963a6410480bd01c202cc084803120c61f0c145816f0ce619d41a0c58f09ce3a9a17cc3451d4a0be474c83411cd2018408d8e9300f25bfc05e80e1010e02cc01882590eee121c836848908df41e4857434585f23a641a08e6900c2046c749807905ae3a841688e9b2dfe02f406680870166042403b85150f4e41143fc8187068a0fd41fb81f71d290d16b7f91531d590d0608d8e9300f20be474c82d71d420b4474d83871d421f6c74a83f72dfe1fac1328e9685f35bfc05e811b1d26021c17c8eab0a2e0d0473496eb2dfe4cfcb744341817a06b47608eac85f31ddc03296ff017a01e408d8e93010e02cc3d387f920520be475083411cd21f6c74a88b50dc23ab21a0c0bd00ca046c7498087016641b42b68ea509365b0217cc2d31d36082499a90da817b01e4066811b1d2602cc0128029016206ec0d781b91d563a5475091670fb60b5c7578e691d3215b4752849b27f101e608d8e93099a3a9403c81bb259d01e6014802500ee0be407180791d2a499c1a28eaf24aa3a7428580e506823a8405e8e9902363a4c04385932ae101e61a28eaf0eee046c74981af0b2611bc75383451d5e00a4012807705f2038c07280bd1d32019404380b3021200c401787a50f4e1f1c438807927021abc74d867322d9164e1a28eaf017a5bac74c407982363a4c0d780bd1d320d1475787532dd602f474c806502363a4c04380b30052009403b82f901c603943d287c7099a3a942378ea706823a8408f811d021200c48299381067e3a6c1f9838502de163c273868300f113361a28eaf0052009403b82f901c6039405e8e9902363a4c04380b30c7614542c98e95035e4754453446f868a3abc014802500ee0be407180e5017a3a6408d8e93016614442378ea50c76164c74a81af0999164e07287db24ce133e24993f91cd111be2678753068a3abc2888029004a01dc17c80e301ca02f474c806502363a4c043811d01663e6c75581bb08dd133e1a28eaf0a2200a4012807705f2038c07283411d4202f474c806502363a4c043811d016604242678ea502ba3e6c1f98eab070a06ec823931c899f0d1475780bd1d3218ec267434580ee0d04750834502ba449a267c029004a01dc17c80e301ca02f474c811b1d2602cc28684cd035e3a543ed926709260b9c73444cd893258a21a2c029004a01dc17c80e301ca0d0475080bd1d32019408d8e93010e047c08e80b300621d4c3b087650e2a3aac0dd83451d4e143c237c5910f4a21bc2e043458cfa508217cc0bd1d320d9417c8e9b0412140c08d8e93010e02cc1a28ea50a3e14847558eaf03765bac81243459d5202f474c836505f23a6c281806502363a4c04380b3068a3abc291851d1d563a9c0dd96e121bd0f2e83495ea868b0824281811b1d2602cc00f93350c761f9c9c0883b03760f2c75584150a363a9a17cc3411d420be474f83531e190be628180bd1d32019408d8e93010e02cc00f87a50f4e41b43d487c7205241a442082f91d5e0d1428c8ea51d5218ecb4883cb8a06033c23788990912020c734434582363a4c04380b30a0602f474c80650f4a1f1c3d4884105f23abc8369069021200bc753834505420e1498e8eab0a3e3a9431d8415093211ba1a2cea71d5e140c04380b300ca1ea4420906d20f241a43d388710ce6482c1a285911d56147c7528ea90c761054354846f0a52132a1a2c5030062007c26784cd082a104c2748ea51d46118c24484b328e50be62818109005e1484291851d1d4a3aac7538591263a105417c4341817a3a64032811b1d26021c0598109005e06e43fa836524ba1f1c1a085030a42148c28e87a91d4a3aac75388410b224c7420a838720d6133a1a0d25d0f8e1fd41b2811b1d2602f474c811f023a00bc1a0862d23323a941e583451d350f2e0dc80b3021200c4104838727023a340b7850d0fbe163c753906309ce19cc1454345a67619fc5804341a4ba1f1c3fa836502363a4c0dc80bd1d32047c08e8109006200bc926947706823a9c9f2933b1f723a6c2c78dc2868300c43fa947706ca046c74981b9017a3a6408e811f249a497440c87c7021200bc72e901d26761b6c74d87530ebe0e1c1e5871502de0d141a08592a03b0194339856f0e2a19fc80e54778fea0d9408d8e93010e02cc0dc80bd1d320194018811d023e49343d4884124ba1f1c084802f1d5651dc7538591263a0e1c74d933b0cfe19cc38a84cf082a15c475254779d264f94a10c5a509cd4f9603286730d02407680e8e9aa49b493475585130a1e3a947539297a52e01e2932c5071d5149761b2811b1d2606e405e8e9900ca021c05996f30f494936754850721b715b475250d78a12)) (q (ReplayFast.packedGroup 6 0x5bc493396f684c703341318e9701ca01dc1a8825f1ef2080c87d8e9a899f3f9423ac03d01ca01d2237d6ff08dd0fb6b688eac878b3a440de8886853717fc3144245a51a3a4a0c2ce692dfe3a7416782cb05923abc74c8e9b0c663a343f3883b030a3a9424e9298830b5bfc74e82cb1d320b3c757863305923a6c74687e310de20641668ea1048a001c03b81610ada0cfc7558755218222c43f083850b1e0612122ce912dfe3a741658e99059a3a841678eaf0c6602c4122424f80c23de43698e9b1d2e022415f803d20a106160c28e9282f701dc03695ed1d361e443fc8789107a01842ab80e321aa0b6416b8e9d1d5e3a84b7f86e10a22474c8a983c513e502ce0da929480f34dbc74c4007800e3a949328ea906ca05ec74c80071d4a01e474880b3049e3a540d883f2849f001c752817b1d32124c0148025049e3abc14d8eab13163a743ed8e692dba4f9a127cea9000e3a940bd8e990c760d9403c8e9101660fb40d88e950fb6133a0bdc17b05963a74b7f80791d220b5c75081bd05a23a6c044864682f7093c7498123024201e474880b3021200bc1b284751d5e02e40bd825f067e415c0de96451d4111d675484751cd2001c7d48ea488eb001c4448ea48537170474c829b2dfe559a14dc24f1d2616ac14d8475067e00bc2e08e9905ae097c091812101721a0c74d80890c991a0e97f908c88eb170474c829b05ae01e474881bf000e3a941278e93024604840598109005e57943df883b06ca415c044808b00223a6c7538475073618b4a11825f0d060d8438a429b86ca3a8435780071d4a042403c8e91053657943df883b20b6170474c81bf049e3a4c0908063016600bc82b96e500223a6c23a82d10c5a487c12f46af8536001c752810900f23a44af287bf1076170474c81bf0166099c3578e9d08da5bfc00890568537170474c80791d2206fc0038ea501660cfc9dd8e9d1d3e5bfc13582630d5e39a474b803d00ea1e4c14d90bf107618b49b646af84d63ab424e8e688b830d942e0417b849e3a4c018802f0112022c74d817b1d4d193603c8e91037e191e0598109206d191634095048b8301e474881bf000e3a9405983f3adba0fb20bdc51d0d020a840bd84e687db4754b138474849f01e40b19489000e51720a9c3f521f9001e03c8e9100c602cc003824f0c5a0fb40a98e990c963abc75682731d26021c0db83650f4e1fe443883f31d424eec74e86e122a615fe1e086ac87e701e4748806307da093c0a98e9904e63a4c0db80b3010e3ab43258eaf04b21934322862d000e0cfc018801f004a00a401780771d6a514c1f987530ece1ab428f881b01c603943d442738242048c324415384e639a4127862d000e0cfc03c8e91068615fc7508e9f016206c40db8e951d26101c91e8e9b1d1a412c3c481528aff00c40148025003e01e4748800706863a84059824f0c5a0fb42bf833f00ee3a7c2e08e9d080a0fa41918ea911524e0474d923d2b29170603c8e9104e639a4127862d01660424b7f90ff2aed15fe16682d31d3a3a6cb7f938084e7001c03c8e910b82089412783ed00f23a443ed8e9503623aa4454862d1d3e09cc1388e9d1d2e3ab499f958f010e3abc74986470c823f9a1f6c3ed1cd2001c03c8e910afe17067508343044b089474c457f87da39a4281824f004a00a403b85c101c6495c16d857e8b83020412685939d52142475543ed87da02d40a943ed818201e474881092145093e7548031049e121c003833f00f23a4401280290b263aac1f685c1036206f40db8e951d423a4c9448e9d22f21abc74d4531807e22a499785311d4e13a498b46af9cd222a42448e5d1d5a42bc3c887f91fde58c22e0c031049e01e41f68e691152121c2448e910212446a1f6c031049e121c24480791d2202cc08487db09663a547568ea30362179c1f681511d5e1efc872885110e63a7486787f68b2722a4018824f090e12242a580791d22018c05981090b5606fc28485931cd21f6c74a8ead0aee17c481b95ab116e178c39888f90cc2267a2c9c031049e121c24480791d2202cc0848151206e3f0c00188e688770e6c74d429b81663de474d8089217d093e03c8e9101660424281851f0a323aac7538ea9037e022c4549036800f01e474880b30212001c281851f0a323aac7538ea9037e022c4549056800f001c7544153a2623ab2003c0310876121c31680b31152164c755824d1cd217040a984ad1d3a1ef47e1829b20521e3c74c8075000e093a2e0c1531f8612b43c783448b2722a4018843b090e18b42a580791d2202cc08481bf0a12415c04390871d263a640908648887712240a98fc30f1e164c734843b1d320a6c74e8345adfe42ba14dc02900ee0d1416590d526ee0a6c754443b8b2639a40a98fc30f1e1ef481484890166133421d8e9d016a0d122c9c1530f7e214424487db09663a547548ea30bce1fdc8a68e9d068a4394b6c443b891202cc21d8074899b23b421dc007048d054e03c8e910212054a1a2c0791d2204241a282cf05960b341648eaf1d323a8474d8ead0c664c4c3dd9314868b01e474880b302120094014807701c65b9c07281051d5239a474a81b1029e415c7e180030f1e055c03a4341a7763a6214dc5051d5e3a9c325843b05350be628f85191d561644753411f84be0cfc82740bd8686091a03cc0b3021200c408d811d023e) (q (ReplayFast.packedGroup 6 0x243c4883120961264b6e8249002e11c2004c00700ee05840328e691d3a02ec74c806d01ca03240638007067e1cfc0048eab0ace126c23a80751d2e00fc1428211248a3a8a004c2b700ca39a40368513018a06d474a926709260d04266800923261f9a062c06d01ca0fca05dc00700ee5b2c0b0406d82f63a9403680bb0a3e098c75540bb81763a84036822502f63a9403780651cd201dc0628e91036e06fc7498eab011e459c1278eae818b3aa4112817b1d4a06140328e690ada3aac25685e108de212c1f640bb80da05ec1518ea480db3aa4112817b1d4a01bc0c2806d1d320adc0328e692dfe001c03b80c51d360824751803f094655e485f87890116003c8258ea7048e146419f925701763a82104c0c51d360244754822502f63a94037818500da3a6415b80651cd25bfc030807708360824836808b1d4e146492b80e31d420b54757889500da3a64b7588f88413031474d80911d5205ec752806f030a01dc1738209090e495c0718ea105aa2252104d07d00ca39a403081852dfe08940368e99056e05ec75285191d4e022c3d087c30a3e3aac94a87f11d52148475786e305d20fd407080c51d3601dc1048ea105d61d4c1f891ff067e0e141cd82471d26004c17c816e85d706140368e99056e5bfc0328e6900c208940bd8ea50a323a9c04587a910e63aa428f92911d5508260c2806d1d320adcb7f80651cd20184112817b1d4a1464753808b0f5221cc28f8eab252a1fc475485211d5e1b8c17483f50eaa22d42df8e950bbe5562062cea9044a05ec752818500da3a6415b80651cd25bfc0308077011208249c0929d20da18b43f7887120f255e4751841b05ce11a499484871d4e3abc07086750dc6031414586ab07ea0ef48908ea085cf01947348185091211ba168c1b11d290a8e0de81c1274d0a16003807702c20d3c74f424fa20a3ab2112cea921ae3aac0c2806d1d320adcb7f80651cd208941e28ea102f63a94037850b0a0a3abc753809322cd08960bd8ea50ada164a0bdcea9030a01b474c82b700ca39a4b7f84970a0e5b74173406d830a0b740328e69049e0b647578ea900da4674752406d80da093c16c8eaf030a3aa416b8ea105a23a6c15996ff00ca39a475684af050a096474b846902f501b612782d91d5e061475486e30a160b4474d808905ae3a8415980d300da5bfc0328e6909120a1474b820b2d9a3a9475682251d5611fc08f422580ca39a4030800703825bec43b8037108e0892142c08900c200f410380750f121e443f487f924820a1425482e307761a5443b417b841606140328e69049e0b4474d82d91d5e0acc07080d300da001c753867502f6470c751805f006a106c2108ea50d1a127431882591b71093e1278ea884c70d9474f424f80da061416e80651cd201dc7568557095e038c175824f1d4a19bc75783450a46147412f8eab1d4e0cfc13196e3054657ac002883b0f260d02175cead05d6121475242eb8c5a140c0328e69095e061437296ff00ee19bc75785230a3a3aac75390c7107241a43fc884b2da222dc2ef8e9503fe0fd417544a9856a0b921b2d3d3037e3a420c2c1851d390d0624b96d6830b3ab41a081850aae01dc31986371d5e3a94126c2cf220506160328e69030a01b403783651d323a9424e8e9f04da3a5c102803d00ea1e24418904b0492030c2394185849a3abc2ab80651cd201dc2548e990b6620d40718e9b030a3a348258789215e01942588e68895312a42ab807721aa121475282611d2e0d9431d44a989520d0231dc0651cd2127401e850324c512a61268eaf0aae01947348077058a16cc41a80e31d360614746904b0f1212a475285150c7512a60328e6909520194a3945b3858a0194734850306ca18ec752851f0a323aa47558ea70dbe12bc8d785b3037607041048e931d423a6c1cd9281040a3a5a31dc49d05cd09362ab80651cd201dc1678ea901c622a428185210a3a148c7528ea71d56431c045883920d240a48e4803d1d2e098474c92931d1a40bc7504225806a106c2118ea31d4e12847684065adaa019475440bb86865bb2032c2251d5a1b943ed8e9500ca3a4431d80bb1d4a09343fd8851095622dc967424d8fb63a5400388b51d42420c74f40bb856e141c24a86372da2212c834907d22ad019615b96ff1d5a1f6c74a81b100ca3a9428384952cb5019631d80bb0fb63a540d882b700ca3ab437296ff0aae01a425590bb1d56093404086470a163abc8b386711d4258dc4274647856e01947cf40bb8fb63a540d882b700ca5bfc75680bb095656acb6844cf8a0e06c424984cf00222572267c493099d18ee3ed85e71d29133e0d8878c86ab141c245910c868b3abc28e8ea70a463aacb7084150116019c454850304263a6c15a904904c646e2127ce9d0dca5bfc29085191d5e3a9c127820b04263a5c9308e9a849f1464753851f1d56148475796ff000e097c13196b3095e093a131c1bf03825bd2127c06101160aec28186a1217e49c401b841b1f7d047e9dd84ad0a3e01b403080771d3a15b47888e91068a1e2483c87b504c6047c749808f049e038a131c8a905ae0b4416c8ea11d363abc0de8089234d093e2678e9d1d3e1e443fc87890fd2001c1318ea10c763a441aa90e9049e06cc74a463b8f121fa41318ea10f221fe43da81bd049e170619f8154849f0394066824f04be) (ReplayFast.packedGroup 6 0x13f4104c41d09cd081638f876b032a46543928cb30e3e11fc2bd92e906be49ca0cac7230329079639186c3032b46547094185a32a385a0bdd2d914a9055e049851b2505053e3ca87890fe2225cb2a852905c9047e29f8b20818b1ebc09940bd8222410a05dc4d90d1502de38d92c080f31c44384836880ef14240e0887680e70b6c943406d80d24182032d2b906e60f041e38a0a806f03dc8c2400fa4f236ec6de8dc480131b4436c851d0d15001e0038e99277601940078076800f3a7c00382bd1d360b0c75082c51d5e01b475482b71d3a002474880651cd2003c74a80c3017e039472e8405006e3a5c01e90ad0f1e1e4c3eb88511d5a12bc03996ef247a3aac74985e5116e42f4977933080e7001c0048e9100ca39a403680e5006e3a5c85687890f6a02fc2e04037800e0adc1368e9c801f001c03681051d3a0ae475082b51d360aec75782b71d32030c0328e69001e3e143c4400f818a01b2003c00900da03940328e69000e00dc03992670a12142c0078eab1d5e3a641e28e9f2d3a3a82039c06500e601de083806c80e700dc00380c100123a4403680e500ca39a49bb8ea91d5e14240078eab1d323a7cb779704806f001c19f80371d3203040048e9100da039403287e51cd100de19f80c100123a4403680e500ca39a488f8e97268242b2007d2651d4a019473485090a163aac757864b023d001e0048e91006e0b4401b814f0f221fe43c488310fd2002474881bf1d5606dc749800f00e63a6405d80791d3a01b4003926700ee0d641b080bd1d4a055c74b817b016e3a6a0bdc06d01ca490425486730dba1b8c9218eae82af01b493380c9018e0194734800702f63a8c2519160817b01b493380091d2206fc75580651cd2047c2b2864880ef01b401b814f0f121fa40048e91036e3a4c00780731d3202ec03c8e9d01ca03340328e69000e01dc0ab8e9b017a3f920abd28d03e248f205ec20721f500de00780731d3202ec03c8e9d00123a4403680e500ca39a40309051006e001401f803d20ae3a8c74b833f030902ee0038089010e3a6c74980b784264a341d9923a80e7003c0048e9100da039406680651cd2001c03b80bd1d2e081403987890f1e1fa482587d7048e0cfc74f80bb1d3a43ec74d80b707ea101c74a81b103ca23140c38087048902de0328e6900ee02f474b820500da0394066800f00e61e248258247067e1fa405d8e9d21f63a6c12480091d2202dc91e935d036e3a4a05ec00f00123a4403680e500ca39a40308e5d02ae0fd403987890f1e08243eb8e950362079443b8087032901ce03680e500ca39a4039814f000602f2104c4071d3d055e05d8e9d001e0024748806d019a01947348077016e02f40db81bf03623a4c7558e9524ce053c3c48793209621440ab8ea52cae3abc87e8765067e0fbc86c843a82af01b40048e9103623a5493381bf1d5606dc74980c9018e019473480070aca055c1048ea30a621b94756420980be106c01a856b0421055e03680091d2206c474a926700ca12b4734414f80da002474881b11d2a03160629266817b02ec74e80091d2201949c18e68816f0024748806d01ca01947348089010e02dc74d8e9327521f9205dc00f00123a4403680e500ca39a40828e9503621f9474f833f080a01e404480872d8501e60048e9100da041474a81b101ca0194734806120a9003e0048e9100da03940328e691d4206f403c956700da03940328e6900c200247488ea1037a003c836907d20b602ec74c8343017a004c98940bb817600247488ea1037a0194734806100da039400788770f12053c7518157006e00f474b8185841601b406680c9018e0194734800704be18b401a95af08363a9c75290331d59055e0048e911d4206f40328e6900c201b4072800f20a1053e0328e69007e055a007cea100123a44001800f029e3a5c0ab8789209602f488f8e9882af01b4072806500e639a20a7c00d00123a44750814f1d320d0c9e887e31f864c4a0a7c06d1d4202ec0ab8e9524ce022474d8f790c5a01947348011001a002474881bd00da0394856814f0f121e44418883d0ff247647578ead0dc215fc91f415780ca39a400680091d2201b407290f4817700247488ea1037a01b407280c900ca39a4003833f01763a640ab80890116003474d8ea70426061475195f51d2e053e0a79031215906160ab800d00060cfc0048e91037a01b407280651cd23aa425192a500e9055e0048e91037a01b407280651cd2018443b87891d52055cabc8ea282af002474881bd00ca39a403680e50192031c0038e9f069a0d5c0bd8e97007a055c85f417b8416491205dc0091d223a840de806d01ca01949b78e6880135bcc0bd904b00da002475480e500ca39a40c2833f0e7e02ec74c82ff05ea43641048e9b063a08941628eaf1fae1c5412585691d49089605d8e9902f6412c0c2833f21b23a6c036800905fe082439f96f3020a3a5407280651cd201848c482471d2e003c136887727ea06bc1c8420981763a640bd904b030a0cfc86c8e9b10d601b400481051d2a3aa407280651cd24a0474b918927a25bcc05f82c51d423abcac287650ea63aac0d6c5e50b7d061603b800702c105ee3c4806d1d52031607280651cd212b4857400980ca39a40d680091d4a15b475580651cd23a74237884b1d5214242f083ec80133a7405d8e99056e)))) (q (q (ReplayFast.packedGroup 6 0x16ac2d08ce10e2e3fac465936b0a8e15e4913868f1a66160423f8cdf1c46582c8f04ce199c20c34aed92271a9922f69b388bd1861064e1d983a51ca2052c7db87fb032634649138e1083270e941d98e5102963edc1d587fb0326489c762419390c20e941d987fb1ca2052c1d78193188a16049138c2e83270e941d987fb10c24b8410f816323c20a041868e510296489c0c98e0f96362c262c08b0883271c5c46087cd0766576c70a81932b7a025416e82b090c30ecc1d28e510296058c7db83ab0ff60ebc4308b331c7231746c381e10e3a23043e692270eee383a430c3a5076639440a585ab02c63edc1d583af10c139a61de88b920ea1de437f95c090c3489ca1f8feb117e22e446088cb1fb61de43e688611a2e3e9c56e8bed2032341a430ce5d077a2184ae04e5d9ce642446014e5187660e948d985470aed39365998c5d1a5e504c7074e478e2255121f1d13721110a7e1f18c71053e4dd21f1c3e32112578c6c343e39a5e3e9c1f18adc9c6b0ee45b34e33a92e54e26e4c3bd07722b42190c711064253a2597cc59165e37246c18e5b1a56382c09689749c5f0bb43774e239aa21a746a94e1783c20c42324c64906e138566fc81e1161116ce6fc85b31949384668485811a5d37ce4d4812d141d374e6828adb025a2faa2d9c3b9062616cc9fe47fb8a8e17549ef8737236615da161d2270a8e1cfc2bc81130ff50afe16182bf1e35372671a941b165d370ea168e329b7b3fdc9b34dbb8312566a6dccbe717f24d9c6224c6bab8a170caf985ee96c72d8c63548db91b64d626ccc3af0766363eb3187fa9ab757142e191a299671acca954c31877a4dd23ddcb67071244243dd8e8c974717649344819835e206231ec65b0c7927ce0d7918c86af00fc1ab44cf81ee133a4cfc1b1215516a607b918a89ab13542d449998e463cc2476c0892cd903c607890ae911300bc44448e78a1a4d92463c4eb118d0d861af836083cb1cec0f248c58eca56a245ac6052ce522c601c965491530b3482048a78e76583214ec18905390b460d182d085cf0664173489f8a7e59920eec0f503b910a639f84289133148c71748958a165432444c01f2b25221e38e9514910b0f5ca7b48418c02480a41dd391273d075e0eb827c907303f48e7482381fa4eca40dc05b2009206607496ae8ff705040a2805d24611fde07588a48feb1aec23e94e08fe304ec09b93c6880b4c042028ff48e5b1c5c3bd8feb10fe22b43a286fb0dfe18643968c548fd7115c4ad86230e1e180c2b091f929310c1618286f48def1bdc7f547e783c23af23f2c81d04f11f8e12b825b0da91f860b292be8daf148c36b47df8cce53c23edc25b29191f4e23f873b0a7e15ca3d4d13525d51e5616c827c8f2305941de84708f07577c3784777825a06423b0ce2302ca2cca3aac7551ca21a7472b47558d261a5c72646e99caa396c3488e588dcf1cec2bc46d3a27e136c07186b78bae05c2357c6c323811a8e38c871b1b1d1a8608e83268d2b17fc91980268d1b1364b3d854f0286017402a92ec8c7b17dca2d88850c791a0e345868505aa1b6233dcfdf0de919e61ba81448aeb150496292110b8657148d29665022a49ac20e85750be243bc8d993f1063a19ec23446718af2044caa1466f9ff20d1a326c7252bad191e2ea8547241118ee38e86279fd6404c40f85e307f5181e02284392c5e02622e7c0bb0e1e58722e0c30d26c516ce7ee88cb11a21ffc40788250b6642422dfc72907820c2c38e8feb0ea241d462a8807103e20542d792170b67566c98895c08b3f41dc34545938cd2199c6e4457f8a0e49b2298c1b103cd140e3888321063e53a2266cb430c1e3f64010814089530f64b3b898e893b1cd42e786cd0ecd1266226862a88eb531c974815d24ed11c6807846f9196116640788632029082628d8208887701bcac5418382fa060c0e785a2880f00840178142880b0b5c8b443f3819a1a8a1f8c05d22b10fb64da8a55025a27a21e2c05922b10eee35993ec8723161c42b885b10621f5423680c1016a079a1b2d10f0ed50d860e882d707d10d661dc83c71a810d5e253834dabd241ec5184345a27a1f4c8944341821a492a17cd0dd2bd50bd606380d103f90bae08c948085d304540bf42e7822a070c0bf42d181fa0b1602a80a4857b55f438a42a38d6646b214fcc8319b5003e00793d9053e19ac3328e3c853f4f64723861127b254d2142c03305320a7c16a93be84c70e6c2cf424fa3ee189a125c52b0dcd0926b308ef71d1e4d0a123c2f1253d09166f98b2723ee4b94a3f42258d62237a102c6b722bd065622c8560830b06143918e13052206520c2c195030a42d20f2c6072a4506160c281958e42299a0c2c68f03ca1d0c0ca86cf0d9a1ae40c291951c2a08146cc822513321c9465988f30dfe1bec1f380e3048a0b745d192371c22227c6e980a1075e30c4914821f05620a0433c42458e4a32cc1ea8d5b076e208c3744225a32a08941d78ba2844b065436781e50e861ae40c29195133223cc366967701c608146cc8e150d1e1bfc61882450dce1ba429482dd1ba62e8c05092371c22089415883a528ea13f2122c717255908160ca86b9030a07943a19195133223cc36686cf0d1e08142ed80e31c2a1c9465986ff244a1e0c37482dd17460ebc12d9237010230c47088279044b087c914420b8a02) (ReplayFast.packedGroup 6 0x3f40828ee5000e3b8c0dc82b900720e2477391cd0ce622541538ee1051244543f648959dc601841589475112a3baa486c5f30766040482e42ed85da24b456983a5075624344b0830906164bf462f496195a648440938c55125924bea2a8140921b2b4c9088127257624b2176c92d07560e945698fb72422465417681270aae25844c0900d13050bb648685ff125e2b4c384935b231e24b41d583a51f6e10bc908812705da25ec95d8ce71a363e9a4bdc71d2576338cb408ce4921b24bc569918f08420eac1d283af076600948ca9211113e243426689798e124d6c29f961723ee044c2bb8977ab424dc2486c08f01a603542ab890d12c225dc4c1897b12fa1b6c0b2869d1e0524be569918f0bea24b438e83ab074a3edc21792110c0a17f44978b090aae25e458a897c96131c249ad9211113e14fc58c492f824e24bc95d8ce6925f049c49792bb19c524be38e81270ef61d4443f88030c32199ca0c492d875e0eac1d98aa7004a2fdc1d28bdf02ca2b4c7db8c03125e24b48ca8c052422227c5848c0105da050408a945507060fac77f8bc885db484444f83b3075e3764384853f0aee17342e482ed0de92c669e381130aee4dc42e685c90c8238ba584d4f10cda199c5f8961717f52b4e56985ea95cb1b1c8e0423da3ee08f43154ad3804a0ecc1d783a5075616ac5698a2295c73edc6b14ad3944226ac505853902ca165c4328fdb1b4e276a568c1650a7253b48484ab182ca14e4558484390861f52558d30316cd11c60b28470902f034cab98816949f04b46834a25978e2aec0968c64943b2fbc56f812d1a1125165ee88db95a204b465848618b822b4a119c3a50756199c3308b63246e2d32113c227046600d2171c0f505c659340f54843a0b644222e0cdc90b822bb240bc73f209a57ea2e0c3c7157916fe527812d13c516ce6f989d8871313b428287dc82cf0764660401981ea0e2c1c48167040e0062012d3f3004914f67c9877686e7296c4dd812d13dd0a7e68d94f08327356c908402587560e941d987fb1f6e151c1d780250e761cfc0c9829f06e614f42d985bf102e1704a928aba902f1c5c2c28ff129e22d34491865d2c2e2d8a2dfc7170b0a156c21785bf1fe20f041de8bc68b7f2acc55493052c2e2ac22d9c37307560e941d783b31f6e009439f8193053e1c5c38f85b317be2f241e39075244e16ac6cc45b38a8e205ca928c5e8a7b0e94012873f032614f41d583a5075e0ecc7db80250e7e064c14f873b0e12151c61f855b285610bc9828c3c8a7b151c40b952518d10dce1d283af0766064c3fd8373188a205c68c4373804a1cfc1d583a507661fec1d785471f6e064c14f83730e2e14f455c8ff1180914f629e9525190914f638b8ff12a4a2b4214fc7fb053e2ccc71c8c5d1b0e34bc66d81e10e3a4aba14fca7119061fec1f5829f0a7a28b47f885be8a7b2adc7f88c02853f0e0c7324193804a1cfc38f8fb707560e941d983af0a7a1fec0c9943f0b660a7c43092b71085218657585bf95ba16fc56748438b0218ec571429f8ff63fac45c881f0ef2218495b90750b560bf40b1829f26ea160466f45b3a87e16cc4218861a56e3fc2421cab70b022ab22d9cc030b022fd229ec3ab074a0ebc1d98fb70ff6009438f873b0e7e064ca1f853d18862fe45578c3f17ce24ec49e8bd112723e0c83a89331fde08fc28b82bb036a077c452453d804a1cfc1d283b32aaa14f456b95db19fd14f6012873f074a55541d78fb707661ceca1f87090a7a576c58c8b1328562ea4588453d804a1cfc1d583af1f6e0e941d987fb0e76064c384858f1a9a37dc6f88ca5127216cc2d582fd2856058c6f7865d0a79064e0c98c45163637e4aaa95da83273934a1f8193100316046ac4193961207847f78581123900967db83a507661fec1d78025100239343fd8843042a064a421c7fb188a16046174801804a0e941d983af0ff6489c09389f103274aec50e4025804a3edc1d283af032620042a38a1b0b8227ba40bc71d117e3f6ca4192269003151c2d28fb707560ecc1d7943f117e3f6c4008e5d1f4d20061d583a5075e0ecc7db87fb0b56205c50d943f077a53744dd868f287e0784400944705ba1b8c3798b2e902f50fc45f8fdb1bee310c68b8da7163113ce7ed8e5c83270eac0c9881709e61604510481783260eac1d28a0b1fe6064c1d583af2576276a279c3ab144a064e0c98547004a16942d583a5075e4acc4ec41938e2e151c01285a50bae174c2d583a507661fecae583af20263faca7883bd11964dac46d868f1c5e064c68a86930cce344caa98d0e8327151cae583af07560e941d987fb004a169446d85d329e2175c2d587171f6e3fac465936b0d1e38bc3bd884320260ef41e08817098216142c08193084613ccac4847f19c113ce2b685ab20260edca788547244e049c62a8309128a1924ad096170587346c50c4193877a0f042a38193141e202c2ad9617058610bc67c84f318dd064e1de8a0c804b0e941d985472b96058c8d98e510b56174c2eb814b02fa0094430871703263fac465936b0d1e2b9473494f10af2489cac48e2f08fe33842c08d150cc23442670cd050cc2340a572c8610e2e0eac1d283b30ff639442d5814b1fd6232c1d78ae519c236e42c0922717e92b965728581244e2b8a670c3ab074a3edc1d991b31ca2052c430819302c6)) (q (ReplayFast.packedGroup 6 0x1c6b6897f13021c7439d88c1117221a43bc838b076e3fd43b5876923e259dc6c185ab0bb21a3c36180e30b32360426084c71a92202c05084ff1a7e115c2968d770cd23bd2158c63d004a08cc8788a65074a286c0b2800714e21c741584761acce15da33cc3b9101a38d231ec3b3046643c44dd44199f6e2baa197c73708362e8c2434233865e106411992ba88330cbc1198717000e0e9420c896711e618f429f952518aa22fc3248c6906123f6c908855b25fa0cc4217805d043e19e467696171a1e4c14688847f2b6e380233cc6650cd634449b98d0e8c931c5c9bc463d865e0e94003841907662b5c1198cff0e2e3fac45f88ad1fb6214c19888fd17fe087c217862b1a1d10661d284190b6f160450745b58e2e2ea22cac2dd2b7910661d283af0766161429f855b085e484402e8a0d0282585c0898a13260a41fc50a43c3924633da197c32f000e00941d783ab04661c5c1d289d913c627944ed81e123c90cbe1d783b3134d08ce19783af04664ebc4f0432f875e001c11982e593ca1d04a0342a7aae600d430692fc846708cc1d983ab289a4ebc1d58a21046708cc0938717000e00941d7921105ca04b452882a705610bb61de82c285cb049c90883b305ca16044d742e5800e0ecc0939211286e2bfa158cfed25c21d448f082dd043e1f3c14094a3056108ce1d283af0766001c093921104660ade6f98be28467160456b812d17cd035e2d7847081930ee418987250e2e201c40f88ad068e0d241fd83f90e8a4e8407a82b70f7a1fe41728661003344dc3dd400787660ebc1d283ab05da001c7db801901ae0ee40648127242250fc119832f06ca1922197cfeb078508ce093921106e506460b283e28193006417680d707720c4c1d583a5000e0d947db802507660ebc0c880c9065e1ff43ff8f81100a1de440f8f7b16ce47743b0872912ea55849fe959f2136145c16095908193317461c8ab702ca422440988150f9a2344064816782ce4ff20c8c01905da035c01283a50756001c1b28fb707660ebc38b812b032208ca1e1c81f11960fec0b3936684670ee455c91391875065e40788090f760d1a097c7bb069104ae39283b90626426419793850ffa1ffc4028779103e510c5b383fb07f20adc7fd811101ea05443dd87bd0cc2419206bc019074a0eac003836505da0ebc06b812b29862fba095c5eb0b5658ec75e40d7874a0bb41d5800706ca3edc00c83b3075e049c9088a1d287e0f0439480d7202e0f041d983af074a1a3c44a85ab26a21fcc16e86e10dde374a06bcbed149e2b7200ccfb7000e0bb401283b3075e0e941d5801901ae049c9088a2481af0bb41d78007074a0eac1d980251f6e00645e3871d01ae17b40ec8fef004a0e9400383ab075e0ecc1768fb70032319c1b28c73178e31c406b812f0b6e16d42f681d92b7a0ebc1d28bc70e3a1d441d28c73078631c41d98abb12ae25543e78197025622b47fe82330fed04be804936b0bda076434792a1103e22b41ff8ffd05ba1b843778c6e81af0bb41d78007074a0eac1d9802501ae3edc00c8bc718e20d9463985ab0b9a1724809900926d61a3c097812b115904be1d28c7312b23ff4717823318dd04ae1d783a525422f1a00cc3650cf20ef43ee85ab025600646de8acf196e059431e8c3080330ef409585df024e484400c412b979e2a942388bda803300640968903195e062445e4019861a50fc1de8ac5121624245678ac30e424d9c29c812b025e232c46688d111261ffc4078863104a0cb42ca959b2136106400c47dd877a17b40ec88d30fb9240e0968ca302ca240a469c127242250fc44acf6b0bd91f764ba8bcf154a2f6c38b91e486cb1cdc2e5876b2556071c1b246798cf2049c90889448cf34aec5ee4649824e484410a463d9026205443488d12922165a06bcfb726fe49ac2e583ab074a001c06b90b707660ebc90888d30706019477245b38b9a5632261c3ef059a5292187c2db07dd0b0e1fd8a571ff90a7e75f8912847b08f431140c99872404455b4007800e0bb401283b3075e402c064829f058617ac2d585cb137a299c52e8ad113e10b0e1d983af0bd6172c10a429f875e0ecc01282ed000e402c064829f06e64ad42f542a782ca16fa14fc00705da0ebc1d9802520160646a96819081931cfc29f889f2422049c0a081130aee16ac064819183221c746de8a65137605947344191877a27bc4d3847113c503268ca89f10087484409392ba800f402c1d2800712e2155ca78919512e5001e2f9838907660eac00380c903ed001e44a810501fa04041d583a50bd6172cac280e507660bb401285ab054e1cfc1d780070a7e227c908918f2cce15e45a1842f125e11acab9867b0c9225e402181911a360a7c5f7872d1a41064669193051a39010e6978d2b1a4a18f468f4007875e0ecc0ec83a50b5619e4a1f89a9118222e47f78751117e16cc3e688691f02209440188af0322001c1ff81b905722764094833118aa0c3c10f80430e0a1bfc15882c31a1a25bc697859509863e243ee42c38e8a19ec13c825b2846478c161489587120ecc82e43898b9a17aa153c2a70b9a057c2f696052d410a9e39f83b3075e0e941d585eb0b96553c153889f24222d0c0a0957302262622153c3ab076617ac2e485cb074a00940c083af028a16cc7668087121a39b403085f31dd2417407984ad2b0a) (q (ReplayFast.packedGroup 6 0x88c7748ef302160ec419483af207e0dbc3be8f1700b239ec7a296830f1640ac9f5401b8246023411183b1074641bc78b833d241e0ebc1d4836f0e1a1c4400d80591e8a18a493e8f3f026a2d8c30b8f54826b1da44c5876a8247088c1d883a31dd23b1c091833d241e0ebc1d4831b2be63c040c681351e6e2a3c5488a93077249f479f41359dd23b1c11183b10746048c19e831b2be63c040c68ef30652165a091c2311dd2088c77983a302463cdc94082611e5e3c9c09a8f3d1e7d04d60e38409059a22a41f483150e720db2091cee91d8e01040428ef307460ca40758123041a3e3493f8fd505aa3c9c06e82b31e7e3d5c0de8343026a3c040c6810b225a413a09acee91de6042c1d883a30302415c28885170cc5048e7638ee904460ec419485ad031a3c040e183a90bf642043cc83b104463ba419485ad031a3c040e183a32be6060407580411de6042c73d8123091201d43c4878b0f6a40ac09a855104e616849d142739dd20104075809b09d23d3c8df8f45047243aa091cf2f1dd201040758799013613a419482230b5a063478083b1074657cc09081c30302048c018801f1de6018c1398f490cde18f429e81bf1ea616847a791bf1e8a1884231463d875200c477983a30e2a515431e466f8a261434331cf530b423d3a31ecf2f00c618f479f81bd16965b9428a85131eae1d7c7a9463d87d60fa416d876301c21a1c27085a284e7060409081230062007c31e8f4f233e46fcad08f4504e6466423186212a8918f62d084690e7615da2fdd0790bf6494c73d45fb838642022d6c0eb1dd20104779810b229d088e7748ef302160ca478582231d8e01040c780e9229d088e1d483af1e160ec41d183290efa39ec2f48f17067a483c18c85ad019a032c07f829907d23cdc7978f3f07ee088a2d6c3af0bd20cf418d87110e1a1c4c9078f0b07621df473d80ef07523ba41d180a30152065402c84f31e8a18a42d681891e0224dc0e694011e7e1dac03245ad9dd239ec01d83b1065226cc2d68435135d17a61d8805701460ec407e8f0b1dd203ec73d803b01fe3cdc07283a3065217a477991b31e0204340c481af026240b43d883f507ee1e3c79f8f9106c23c9a2f4c0fd01f63c2c77490f71cf516c67e291088b5b39ec7748ef302161eb22cbc10b01d601048a7453d81120ad483644ff8eaa1ba211ec6f509fa03fc279422d847a08b497244f389fa4edc27c44598a3a4c8a20cc7390b8a1daa158c5ab1f2902de2ad85630a8a0502012cb210e1e4832003c3b3074a08cc05b8fb7000e2b7418680252a122c1a012cfb7076608cc1d7855106e608cc1d98fb7000e02dc1d292bb15b9001e00382331f6e29c411980251f6e0ac405b83a51a1a0c34aed841885633edc11983a50562059450d42b1816e106415881e10a79106620c82331f6e296a20cc0b700860e947db823314350ff61dc838b8cde0fea158c233000e0eac1588fb71ad90ac61588025075608cc57142b19f6e08cc1d582b1282a360a158c3ab04660e2c7db8d570a7e0ac46be80b70e3a0ff46bb865b240e5a021fec3ab076608cc158838b08323edc7d381651aae35f405b871d2c2e34fc331852d23c23bd4140868f0d22479c6c0438b9f6e154405b8233000e00941d983af07563e9c575816509fe4dd41db83fd0e7e0e2a1fec3ab04663e9c05b83b315d605942a883af09fe4dd41db8007004a0e946418ec50e6e0e2e3ab900309e621921bec1e102ca19e2170c719086a5a02105cbf7154e05945ef40b79f6e00941d783b304660e9455b8c3917da0594170837d056208cc1d78c51004a001c1d983ab18060e945f68ab71886078461c816505c202dc62c838b13d617ec4a9894f11962dcc62e8737299a0ff41db87692cee1a3c4c78867183e028410543fd84660ebc1d583a50766009400382e1016e31641588c5118062fb455b8c4303c230e40b2838b13d6232c5b98c5d299a207c2fd8953129e0ff416e86f30d1e219c60f84590416025405087cb1cfa0f9c5ed445983f61ef21c5cc390716116440f88cb07fa0b74379868f0d6606ac62e438b876e0ef41518c5c816f2fb455b8c3902ca300c62181e1071621d42f4852d0a56304c60f880b016e30b21c5cbed156e30e40b2837d90c61bdc2cb42e1875e0eac00385ab0466009461c8c430b5e317439b876b076e0ecc55b8c0303c2491c1d783a517da0ecc55b8165101e0e2c37c8fea856308cc0038025075e0e941d5873b0c7a43c41588c43180630e45f681e102ca0df42d585ad0b6216bc62e876b26021d9c1db868f0d8627ac170944707fa1be447f881e85c30ebc62c83a517da05941d58c0303c225444a682e105be48dc3d0933318961e5c46091e5200e1f3426391db0082026a1bec3af046643c41d282b117da18f40128c3902ca0eac6018007188607841d9837d0f0d1ef677c8f130eef073c0c0437d97da30e40b28c03188607841db83bd18ba59dc0c080b7185a07ec72f93af23c90ac60038233004a43c431e873b07561c741588fa71ac635b4186816506fa355c27f838b076e4b043abc5ab2aba1dac6c344ff90261f3443487770bc6400a1bec3ab046643c41588fa70c7a00946b18165000e35b427f8d8707563e9c38e91e1118222e414088690eae4804347867506fa360227fc3ab046643c41588fa70c7a00946b18165061a) (ReplayFast.packedGroup 6 0x51ec3824729808632543948c8c8fc304b49c2472992aa53c2382d4f100863254362c3c30c99186ea4d8d9a8b331ca47f59075100e232c2d5834706921d64121814d0b271a3c2cb43c3808636dc2c98dc687771b1436380e286b3003c7a04283850631d4141835919b90a0e1e183b912463252025c7191d95010e7db804313122e22021c7cd07421f34021804b07564bd42ea8b7e8097010c3e68977075625845a78b3716fe1504a92404397921c5c3e6804312f228d41dd83d525ea4fb47fa85ab0d1e0eac4d6816511721dec3f08fe30ef221fc3828599071a022c3808919170a2e0c14188670cba4d8429d804b0c3528d64bc8bc90e2e010c4c489ad02ca2d3c45c877916ce0edc7fa872b170526b64c48a95075a1f324c4c3ab0f9925e64be87cc92c30ea43e6ca3f00861f3469c85b52a1e34ea3e6c0431472271c1d989ad0e2e465451b8feb115a1c5c7f88b91076e3fd451d459b9fd2166a021c7cd070228f451c87cd12ee010c4c489610cce1c643bd887f2bae1bec37e87250c3210bc9188a3512f20e845ed497992f227da5edc6670e5a2f8250fd6510ed1010e02189ac93130ea43e6d11d12ee1f348ca8ba3143e2f6c4b8898897b714fc5ed8988943f0e8c3e6472d8a7e1cb23e6c7cd143d2f7e29f8afe8f9b44743e64bdd935215723e6d195008625dc29f8ba3135a28fc4b88719117e2304aeb887d0f9a1bec30c842f0abe48c40938a0d146e23ec51a4b65819e037c0fb476b8bb2038a2e8c5d10ed5010e1d3911d232a25dc1d88b6512ce2e8c0218e328d5f13643574b6592ee14fc1d889770aba049c5b2897707622f245edc72d13b92f268ca8ba39b6a524c6d14b6599ea4aec609476f9f1e408c3b74b2f84f62cbc13b491584f6245413b4b2f8206020a4b3c96719e91e561678794963709dcb73827a895353342544b1983ea17ca430c0ff015113eea3084fa80d301a443046f980d21be2288c0690a211f2e03487ca8a9b01a42a646f780d21bda153c069054d206e034881a844f01a4113422d80d208b240bc069102d0c8603483208fe301a43f846d380d21b4a33dc0690cf51fae03487ea961301a4871459f80d2167a127c069049d140e034850282af01a40ab42eb80d20baa583c069278d2bfe034952088eb01a423a42bd80d20af2102c069040912a603484a895d701a49224ae580d257d2039c06900e52b8e0348ef095bf01a48fb4add80d2514a56bc0692bf12b4e034965887b301a41ec498f80d2263a4c5c06913150916034824495a301a4ad74acf80d256fa562c06920c12aee034957c956f01a4ab94a9180d25462191c0690645299e0348e4294cb01a46154a5b80d24b9241ac0691069295e034928494a301a492b4a4f80d24a2250ec06923a1283e03491ee93b301a48b349bb80d23eca117c069045d038e03480e2806b01a401a49a980d23df24c4c3a51711260e1d28b4e930301a4a9d45a78b8a332caa485a692ff467c2d3497d87562d924bbd11d12ed25ee1d48be092f35af43f04977a32a39da4bac5652c8d0a86150950509a30b4c3b4436f8bd617cc26880fd06de13cc0118fb880d7181403549738e6a0f5497a837712dd25c63338a3c92df5ab42b687da92cf33bc3338cf292c30eac5c4495d80b20dba4acd1e92a6d255e2aa8648825f0c4c1dc8725025e574a4aacc910cce324a4a9cd3d0cce34fa4a8c6b92439253e17b92a8929b5a1474786ae928b20942624937925a1c52192c325062e0502497c1e1146d24b6034907691bf1b0c46f47678b8a1d9a486c6b32439242e36192fe921317542bb4903888a156a47fc39b03011046208843891e75a3491a48e98a0e11b2469c7130ac122f611c91e280d301a447448a9843e575244bc80309892256217923091274504458406f836a079a034c06f00d212f243ac45122ed219627f8f7085ab1a1434582d52c8d218e40495d28ceb3dc47b486751e692186aad85591035204e1f39676895312a41ec91ac901b13b444b47f789f246ea3eecdc11c8a523c72b47cb811e50ea3ded2110f1b4dcc232401192ba00443c6459d8b3a146ca2047adadf20542059c5e501651e1e068875787460fba356c691284a142c15d86e30d59077628581dc8eab1c6438d8dfe8df33df42b046f7a9e655a2374c4791ad1153e0c394008a9b153c2a680348d23142c37185348cdf17fc57286828cc738dc72d85811c1918f61298274851f183414786868bf71b7c53c96a3151117a67bc86868b834e241cf45ad8a3a57822cbcfaf2a89144604893f6810f021c86140b38a0a03dc059910086c307341cc8936868721842e08ade84e725dc7d7423182ee175c17e422380a6119a0b4c9b9025a27b209ac403038e058cae293368247395472d865b1c95006e774832907460ec400d91b31e0204341d783a902460cfc18a920f0bd23b1c020818d02621eac3e0904b02d23f2c1b081351e5d05a60c6810d1e7e05a47978f8d20bd04d686c8f2682470ea41d783b10746006c8d98f0106523ba4111811d067a17a4763818d0082043409887ab0f82048c79b9281026a3cbc0e881691e7d048e02080eb0245088e1d883a3003646cc7808ee90446062476d8f0a84470ea400d83b1074605848bd81d1038a59dc2f78f3f1e162184b114135a5023cbc0b4925b1e7d048e086818d229d006e00d8f370246)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259e62b80d892c3011caaf44cd899a592235bc5470d6d255630686868437086c344464f8a8259ea242c6bb090a193a4a9c0cb019e1772497c6b10dd921560b2938a87bb114c25f804f0ac50f6e1ed83dd01c5203e18e869386d20db41ed91828c873594b348d5c878704fc1e143c589f20f1427e435d8c96190c373815f06ba4bec842407dac760fea028c73d01b2155c12d88a700fa0ddc18083a9075609dc42a8051156e0db444c911880fb0364349895300fa24bc407495384b60c541ba86eb128b1ae498093d50ca5203ea07880e925f03643f8c5570b651af62c189dc8b6717ac33d85f280fb036435e825b00fa194c24285572a8a1c3c2d9834e80fb036435e952f0d261c5c34787f125ce036434986bd2a5e1fc434787430e2e51bc12d873d00fa29b444c91990ae501f612d88a70aae2adc03e96048d7b0ca434980d904b61cf42ab8e1d125e391c32986bd090a15b41b881d5069d24be34980d91c3a1c5c34786b90fe24b9c29f825b114e1cf42ab85770ae619048cc8ae322aa01f21a7cb090ddd01f61a7807c9247227c231918e8d7b096c32984852a8a1c3c453873d0aae15dcac6815d16122c1c35e921b0276206cb16827891331c3c2b48c2490cf206c2b046bd80be52a203ec6bd0d76096c2ab836702be038c584807d10a91a4e06c825b0aae11fca81886727d21ae435e86931132585407148998b9a175c44c46938c361c3c12d886708fe155ca27955f15a62c2403f86928dd7096c39e86ea9193283c2f948678d7611f432946eb862a0dd4375480f981619ac61e47f194fa19ac52047818d1e405a375c3a306d20db4ac281d1213e49ea06cc6eb01b21ca632e866715011bae06c866b12e2186c387825b08fe4fa42ab95b729662bfa36bcb1901c51b3e97a852327d91b3626394e481b329e4362866d14720364366847f2302172ca38857b06be3092366c47f0e7e155c12d95170c36540ca5f86052b6e51c401a86d700fe0b3c349c4bb00be09e21e1c13900690bfe0fa837705fe103206cc0d914d1097612e8c2481b3036453c430f8d9e1b3407140d98cc229d433680d90e82155c2c08ba314a6186c3f8921081b303641d289ce81b326cca228a790dd61ca43a0866d01b21e046d88967078634e439086931c2d03663758729101e0dd439e825b062a0db4a8b855701b20c3c13d815d1521203e509871713ce22fc7ed90910f77049c9089308861f203ca8b825b0e7a01fc0408ab706d20db41f2918281b3096c30d950300f2036418746eb94f20ddc39487bb075229a450989e714ee1c5c7f588cb113a4b8410f934d14fa0b74349934f0bc21baa407c47d0d9a51e23ddc73d07aa25bc97a47298e821ca43c087bb0cda2e8a404cab70ded1eee2c28db28f03368c3368e288e5329e42f686c58cc229d233cc3bd1fe1186e12d92dc8bdb096c30292dc8b3322d42cbcf8d0695164e1758b0088e3152457f41758b5e05d45bf446f822a050a1f1c72907c61b14326800f08e2254c2378e3288e334e4606846f87820c2c38b859887c70e8c0cb438b8c0a23ba188c3a7032d0b0e1e387810b5e059423741e3878e1e042d788cb1d7a4d44a7f880f03c6407c7bd4197803228fa064c6b12439006638b819705860c4400c80c912fa255443383ab16fd0d26392871713090326064819707562a5200cc3110586065c06493db07160064b3f8313078e1c9438b84711fd6201c45688cb06920d1c5c890010eb2053412183e31b2111c618983c70e4a1c5c2c08feb100e22b44658349068e2e448008759029a090c6d283e38b56164a00cd3db07160f8c38b8feb06260f1c3928717100e22b41a48347172200621f1c717146a0f8a1c5c71719d622fc7ed95dd12f50c460cb804307562e2a161c19707562d3a0cbc0c900860a0c4b0894513120c441c58313032e2e1469c419788e2065c49787ba832f0c4c3928aef0586178c3f9875b1fba19744658197119911c65788da303c2186a1c5c71719ba2b547f88cec86232514392804305061c5c4d6831115c217ac2d58471032634d2188c5df0cf225dc18985df0e4a0b0c0ec85ed0b561fcc3ad93511fba197446588cd01ea2324407880903ce597c1a38af70fa90b0e189872505863af418892b1071619742d5868f029a090c2cb8af28cf358ec30dc6791246186a4d6ccdd12f325e47f74989808629024a2c04305061c5c64a8c61157e31d44a28ff1191525163908717128a566c4bcc1d91311258606489f712c239dc021828312f20c4c4d68a0d16ce2e1638b94f10cba166469d4b678bbe25de4bb83130e4a0fec1618ebd06224ac433c838b103e197428b88c902ca203c2dd965f10da2bde83e8e8c941b34e44bb8a0c946b058cae2861a941b0c4c39282c31d7a0c44958838b0c6616ac347814d0486165c6d749ad95e22b844bb87bb86261c941fd82c325620e2c40f865d101e1eea4bcc71719ba3fbc4bbc1d912ed25864fb80c90e2e010c67b8af71a8236b44b091371c6925860b181652b8a3682064c3ad141a010c14189f712c225e40644989aa0e17b24bcc3130e2e50e432e85991475032669c83b1181a0c4c38b8feb019231524bbd2d50bd925860218cf71b6e350438b872b0ea21e1440a812e92ab22e448cc3c71f021de480085ab12322d9a491cebd0cf216ac48cc1632795219e38b81908e0b) (ReplayFast.packedGroup 6 0x1a453f88090e862d3c021871716d622245c54a95a4222d0c4914a7f80d2202450a806900861c5c5b58b811716298e45c8f8127fa0f042f18fee942b00945a74809804a01a43a0880880d308cc034866d13a525be8ca954080d328544b792eb12b617f49b985570e7614fc034855c942b1fc450a4a538e7614fc9088923090619c251fcc7d158e3fc465c4a158b0a19ac5344a0da86a1d449158abe935b111c273823c92df08ccaa348a787460062444c3c112f120261d080188f072d3c5be95dd15291d862c18a528d8319943308b86890b155c3b0432996fa19945cc4321a3ce454436484de80a3556c0a14025804a014438b88090f061214360832908a24864a188f990642049c1ef87511682200c3308b44898b432c262480f8ace0dc2404c0510e2e0ca44b78783804a2224360919506bf05ec330886686a309fc1a882788643155c190815d04890c8639c85570c5608ac190956c86a711742248ab725fa14fc51c8ade86530d4c29f8051065211742ab8449156e4bf456f888914710d4e0288889004a1ce42ab83290f0646042e5832f289e0d4c115850315d615241ad922086a7513c4be8353242a48821a9c35306be24523c1c889101e1b063c1802486530144311862b0aae180428188890e1e28e218ec3e50d824c7a012c051063a585c012415988a2229a012c329063a0564028802510122622012c239004a28fa4c4c9890cc24f824c4cc110cca313a453c557114d0ca618e80510aae2024b0b918f08ba11241948b2715890ca629f832914725ae24b7c451243218ac09392a6914f156c31585430a8a140a444c80900a115362a685a2863b01444048989063a19844b7431d80a2056418e88891312202454086650e2e27b411c88a693130144404831d1312198433687410e2e155c5428f7514fe22e47c0934f0b562744a15824502ba3eba4c4c989043e056452c943525c226e41d38a1893132224028831d02b2202454086650e2e229e45c888b15162a1c51e94e30932130452591a50d9a298a444c05110122224330817a91130564433d2c314b10c7639f85570bfe478c8bb8af128562c9c2818ae515d6107c18e82d4901f203c330866d1429203e4078da90b023652407c6650b0a38b2404c5fd04b6229ca2a85570feb4dcc281cb27047600d21cbc1192b9108be3008603078507965b285ee82b301440f2822f0dea155c1228503072e05642a58af102ba531c2e4891082b30c0c122873d26e61fd412d826d02b2038a242c2710aae2c9c4d4895b09091ea620585ee8b8f171c2f74271803e11741ed89ac845f0144138895b0e82009c2ab8b2701b626a411784858aae17f457143db92b6155c311870f0e12219a117c95b0aae14fc908889f147208bc0a04271a82a121402886f504da1d04013827104c20c0c37683db0aae1cfc3d486b5101e48ba3d4c051072e1bb43a0802704e20f6c90a86db0a42148c974415982b20db2242c0510dda1d04013827123c6244429183db0c56444c90a92e887b72c9c2ab86ed0dea08f49e0897706020c0c28e898923c6081411c826d076a05641ed908a84e34bac3d4844726e61bd4837892f25d6017c39f85fd090a155c5068acf239a08f2133c1370ac107960f280512c2e202402881e518ae2b842ab82450062007c59382710a061cfc0ae854b074e2bbc578888908ea15e4a7c847b01ba075436d837104ce1bc2578c5ff28a92bbe2ab8503048a057490f8031003e205c2a58b272b9e11d2404c05103ca315c2ab82450a061cfc0ae854b0aee20241ba921f07461bb4ac289d890131d040f280510aae09140ae854b0e7e15e423d85770b561d0c62b8ae10062007c59385030e2e051440481250bfe073c5848feb103e232c57783b706e2095c6f54aef8eb63b14b1183fa95c3079454e805095ab28d46b34a6d8aae296c56f862294cb1ad49914a41896609949a342718aae140c226923309321c2412284bf04e20994aba41e583ca014459387410aae39dc4ad80db135228e401a4a3f964e155c1ba831504723e64312833d0c020f0c6c94a398e7e566251ac9b503c229aa50acda50b023642509c58328d52836311915d0c4908be11789ac86f7536c1bd49ad8aae18ac312845d15bd26262ab803515be111c311497d8aae1186315844714c909ce300827286bb4ca437641e580a24bac9b9805f0bfa155c0f292eb26e6017c2ab8447156e017c2fe855704561bda0f2c1e512b614fc57141e58e7a118490a88a703ca120c1ae857292f73f64aad45d18e720f9c2e840d98746284a055c0ab265612fa028c0d90fe201424bbc6ed214a08f24b7c9e9075e27424b3d09d1c75014606c80510f07155c3b6c813299a1d8658486f48cf33f64a2a405180a229a40288a7d0cf20e9c4b386790eda01443b083a313cd1d864d981e10e7e036419487830a7e16ac3b0467992ce1db40288679242204f44f38a13077a18ea33cc96700a21c5c4d986791425259e0288967144d1db6028862794d21604529405180a2197454286270cba01443b683a5174d1db6313865d00a225bc0bd876d074627a23b6c05101b21db41d389b492e31104562476d865214fc0c381e10f0616ac2d794c714c205743b646278cba0144535865d00a22a1432e80510e2e25bc50a83bd0c4d25be32e896700a228a23c1c7171fd656f446582dd0f05)) (q (ReplayFast.packedGroup 6 0x9c2ab919500d2481454b94cd048e1c3c055c4cd0d7901a613894cd060a009c2d9880b03f601a418180810156041a034c025004e09c42d9806904f3155c29f86bd099a0f8413c44cd8e6e1d6213cc53f0e6e155c8c79211088204e41e1867115222074259827904f62c248ba872e80d316cc138806909991d6607191830e5f176c2bb44cd8e6e14fc9089665099916ce54b85b3004e155c1228271299a091c2a5873701c6176c0ad85768d7b59dc4c791ac860b0c14138855709510ca6392890e84e3009c19486bd0e5e099e2ab920508a209c4387826715bd1cbe03496010dda244429185ea8d7b0ca42d980690d9a0ec435e878314e91af632e89d08b67155c2d986bc8a7314e496346bd80d20d0a321c0250d790d0e0bd865d0c4d0ca603483290dea1bb4488957b0a46037c180872e86530ca40138159068601a4542865d14f90d0e013832902b201a419487590d9a009438b8feb1172232c44588910cba0d0ca718b730d3a13042d5947d23ea190a448c71714520f0451a8fee8eb301a436683a906521d6432e878393ce1e0c53b47598d9a29d41d4845713d11b3601293068d7b32ec32e8cb886f755eca854329804a0ca41bd8e0f080a0e8c38b88bf1fb629742c095dd18890dee19483a3004e01a43ac8891114e05ec38b88bf1fb63fac46588070652155c1228031004a0dec35e891f0a9623246a18e231aa61b349b5960f1a9523262c088c8923f0f04a3e869d0c66510c4f548c997f25774afb46bd8e2e3fac46586bd11922f346528cab192e18ec5b986cd0b5652e46f648c98b022d52453c75906520094034817b0cba1c5c7f588bf0686207c4658fdb16e60e8c4538b111bde32e4aee8c3c914f16042f18ca725c6353a452ce070b0238c2448c06912ed0d0e1a18cc71ae51d661d083288d832244614447d99760d1e2c08ca886531d045d6874118ae0094034941f0e2e4adc7f5880711961d64194869d0c6611f41a38313142d11f638b86bd15963fc465e4343947e389c5318d7286531d04a0f92b70e2e3fac46587590ea220544038329114a3fc465d812f1a210ca66b385811c4501a6013806900fb0094404406980d201f401385572aae232435d847d235101f60348027004a0e9c1a1807d0651180601885492a85171e389831b2a850ca6013802500d20e9c1a18328880b330c2c08cb086870eb403443298e822eb4360871711723e043a08721256e2364a69875881b707bc2e34069aa1e01a203ec6b9080a50a2034c3290c02036c03480250e2e3fac40f8a9300fa0e8c1a1432981b626f4194860101b601a401287170e420e8c452cfeb103e0d0c1fd90750bc62a62194c6011526036e06d860100d20ca41d180250e2e3fac40f806500f9202639d853f08fe19c490843298c02036c1948b788d5b03e435643298e2e18047f588cb0aae17ac2f9832903922d9458440db80d20e8c3008027004a1c5c40488a5114e3fac46580db2c4601947f748a790121804012871700ca3fc44fe48a59012180401288a70c5a1c5c7f588b9100e207c3bc897d114a247c7f8812f1a31247e1dc891d0b023462452c7171fd6232c40f87250dba4ff41e08a630eb24b8c28b82bb01ea076c490891f114925f6a9883f907fe0ee40f08d18914f009438b88a71fe22d52453cd37123a160466148098c02009c01287171fd6232c36089f500ca2de413990008d831c5c3a08feb11961af43928ec5256e400435fc75908fe16ac89246bd98f6160463c465780b600d2300c3a900d112165aa858116a5036e13993fc80d326fc06d952700d1115e185872507b71c5c3a88803065a184c195c6bd0e0d0ca62f594b10de109ce2d587d281b700944e0406981b62cec06d802500d22d4a06dc9bf004a036c0348a8e81b7009c0968717117e3f6c4299411085e544a034c30b134a3152013c027075e09cc360806901b62e0a139c0270762155c0128069004e0cac22b8329164e08e4312870f0c023e641ed8fcf04e645ec2f54457804e0ca43a0855704722c9c312870f0c0239dc1edc3c30ab90cae1948069004e0ebc19589770dda1afc11c8f99090a18944be89ad02ee1c3c665432b804e0ca41ed8e1c8653009c01280db0e82229a06dc329004e155c195895b164e0f0c06d8bdc87b7115c911862b02720f6a194c66500d2160c52a4027804e0ca432b806914fe549c4c446578cae0ca44ee478386161e0a32bd4150cae009c4048717117e54947ed870f17562ec23c1c7170f0520261948a148caf195c32e8329004e009438b8db1191a0c2c3c1d2db0d7b14dca924657865201a451d43298cca19b4034832915010cae332866b00d229d2194d41500d219944e8402780d2009c35e83291312284c32b83b30655195e0348a7f0e2e195a35ec0690cda199419485831c050ca6a0a8027804e0e9c19487830d7a30223c1c329004a1c5c45f8fdb0f05009e4048329166e01a401386c117050cae579866115e9009e3a180250e82006438b832b004e0eb41b2432b96fa22fc4298fdb141a087c3158625085e17d4a08855306561c1a53fc025191e1984648432980d2160c1944809901255fa509cd910cc23652404c0690cca284a034c809246e01a440480250e820e9400c480990124dcc11c8a7e8c9f193c9134a7f901201a49b9821f004a2d3c38b875110062ec459b4809804a) (q (ReplayFast.packedGroup 6 0x111c22d803482b305641648a0282b3009c1648159121e53c48ca8a0882b30b24013897b2bae53c43918a091402465414889f708a205624bdc2c9004e27fcaeb87230e4228045049195052227dc0ac842f18650b9617289e092ef2cb451049678bfa23ba4a2ca6b0a562922491d44d1441248611884e6923f211478748ff92f6050a0b4c16914b123261bd88c58be60e240fb476b8e1a171c23b8aba8bb7176c3b548a78086365a24cc23909310b2e165825e913303dc9e44891a9ce269a117d20d2d8a08bc9ca48459366527451347058e821c1200cc74100311a4607c8690903b039cb2541ad8a1206b2370c0f70dc11b1607b86c48aff03bc2bf43978ab20e5a402c1cd11fd1fae0218db68eab1c5c3aa47e58a8654723c3c71d1751053e076814e8e1714147694429806210a2375c0632b5501b6029806c8da7151c3694037836a00da0d6c1b503591b8628391628d8b06d4b374575ad8a1faa2a2cf471e96122c7aa412f875e04ba241d0c900ba119a0c9c73b08fe14fcaa1412f92c60ea40c9812f062a1cf41ba825b06d20db40e884830746555c1f7448384b625121b7c7410c9a3222138c7130a8a150c548833c83270ea40c9425584aa156a12cc58314b9064e0c9812f04b2551c23f84b5097a09c40408ed50bd60e244dd41938746096439d853f1ffe48440c988090ce2120c1b7892287b310fc22782bc84b309642ba83a30e82009c38b877b059221fc1ec89ff25ee10bc0ac80190b0a27f22bac741052220243e6443b8b0629621e1c0d30f0d04be21d83c3025e0ea4375443b8d8a04bc1e187172a8e1cec7ff853f2422227c2ad81390ce215d41d1843b120a235447088e3032223c221dc43b15fd1b1609785d98e82173438242099bba08242be45cd8b0a27320cac7132a3a065229bc64d19710f0e0978043232a0a420cac3190786065455d42918b0a0a42097c12f062a1cf41ba825b06d2540c462825b062a1cf41ba836d113211fc974412f87520e8c09782c907b2009c38b9513085e2c544ff43d9804e3354aeb412f86ca04ba164c0270c9904be0978259804e1934487425588a611041e18bdc83cb2c1c034412f825e1cf418a825b06ea0da4a8188c50fa504be097842f02b311fc39d853f0ce2486a097c0270e2e036437d87251d9627fa06cc0272bad01f68d685d907b101a612a827704f608741648081060d009e12c866100d2009450080270b9a096401280690cce27fa034c259004e01f403486610cce00944048a7480fb01a403e85b304b101f606c807d00d209643338717075a46547f588cb14ee289ca6f8a7c81b301a412c8717117220143bc86610cce0ea4513812f01b101a60f286c512c6009c0ac806906be079601385cd03ca01f412c86610e2e22e43a88f81104a465454283ad0a6e28a20f2c3b1075208e49b982590cc201a438b8a2903ca22e43a88a851f02209429bd5310dc251f227ace490cba394a12cc53700d2009c012870b09ea009c03485370e16009412c83b12422202409394c3188d1c2e01381590a6f01a429b886682e705ccae24537804a09640349195075a25bc38b8a051456222454544cd855648e20f2c5cb03ca133227ac8090f050fb66ba865d1af50caeb518a7884b3096403489d284b30ebc03ec07d0656229c12c432b804e173419543ddaaa21c52195c07d04b2199c4f3425980fa224205bc8c90cc259aa03ec07d0656199c3308259004e0f7403480250e821c5c0ac80b727ba2c74662842f0896530ca928cfb1172230429b85411fc6211470c896709ea3e1a195c07d004a1b14034896f04b2009c0ac832b0f0501f6013807d04b30964012870b0cc21f941f68ca88fcb19840128a011cde26d2385c06914b201a412c87e515022a1c18587172995096612c80270b9b531439d951314824dca12cc70b0cce009498586c500d2009c2ab9513298a1cec23f8271087e014c04094bf006a46542a594eb0af216ac2e485c30b9a51b49fd80e304b2194c347964f237a527c53e94d50ff91d662a385c329d51c2e03489b90d8a01a401385570eb21c2c21f844f298a1cec23f9195010252fc01a854b29d615e42e485c30b9a51b408e80e304b2194ca06964f073e286418695db14b11d663858027004a09c687594c50e7611fc13882228e17544c01346c58d8a1c2c330891f13d11b163ac870b0cc2009c012891f0d8a1144a18881c8d8b247c38586670d89247e012802710121d66034835f0eb248dcb00490f93fa16044fd47598b661c2e448890f004e1c2c22887590fc9243e03489ed0e16243c22b87e4921f01a453c48c9964a197458f48a78cc227a2448c06913d920763ac8b588fcb01a40128a048f070094664865d199d1d6638b87510616200ca64832c87db0fb4a61472f997e1604656432b86161c5c5438a790bf20caa385c06910cd16ce3338626899b46048f590b4895332e42c08ca687c31c2c38793fa860b00946568667194d02ae29f80aa85e3114431542d78cba041a13cc5db221509c620f954284cf30f4119c581184d04f63928723198901a61198068820f2d34666406984e2533401385b300d2099c1388107060602042ab87370a7e463c90883dd088204f488c87e51589041e034802704e216cc13380250e82155c39b853f09521af413c966501560e0c88c82f105ae09da034c5b304e2) (ReplayFast.packedGroup 6 0x48421dec15912550c5e20e8c6b290e082214fc29f0e9a0ebc50642f5892231ac6ee42e19f8e17ca161c8d3067909c61388560853f48443a68480832b02e459740098e9e0ebc0048239053e0e8c0ac821f032e065457b8bc1176a1dec33482c310fe3aec5964195801208a40ca8ed5046e0cec5ee42c38e32187c3ee9275163d0a7e0ca8009066a08dc11c83af07620e8c1d4801b053e0b0c8ac82c988ca1c2414242c3843e0b24351865f0ef621fc7e9876727fe2bcc6788c8f1b3a36fc1618da48593087c164821b07d6123a164c28316c60ef421a8a54853f00241148237067626e42ae419587520e8c004821f0472065419d8229046e0cd414f88f30da205641f590f310c90a7e1d783a3075205641f583b10e9a065cb0c82f5053e1be4231963508e106561d78009047208dc114833b07520e8c1f5801b032a0b24170821b21e6109a164c9b90ac10656231963515a2182c51a401b866a08dc114857c8013006c76a8009067a1c44164831700120cf400d8ed5032a0fc4368870d07460ea40ac83eb092e1d2443244978e9658621f8c3a302b20ebc3a69373032e1d545e08bb5117e19a45cf887d25f2370a18bc009067a0c64388801b1daa0ebc1d883a307520c5c1f884970a53297452086872b72296224bc01b1daa002419e81950e9a39da1f8c77d00a61402004c529066e006c1d783b107460ea4004852d230e1cc41f88031080e125c307873300a1125e2ee95c7080e1a3433f84968bbb1df4280449794f2177424b467f9daa1ccc175452d9cee0026294801b07520e8c1f5822f21e604fc09c8b2f1ef200240ac86d105b3586443240098a5a27dc16c80088a531d3473b8481866e0e2c2404359925a19fc04889f6803743cc1d483a307d60ebc1ac833d0e26006c0ac961911de4dcc0cb855d05e9006e1d183af06b20cf438687130636006c10d954280374dcc1d18359032e14a400d435987520e8c1f5835902b2586434188ef82b21b4427f8e671ede22e45018dd51f02360c72d947d19ad1a0e1d483a302b258641f583af26e6065c24082f588be2f0417a8dd51eb912060ac8337075e23bc09f813912562c1a213c19708be123a10dc4690436109c240868286b32a3451683a90746478c1f58358951b0cdc1c58e76945b0ebc1d183a91695281e17a8f3893a7274c5038a8d078228b2599cae319d209da52ec6d915c6297416c82748ceb155c049809107d6268cb0c8674965b10d4704442d8e2610b2254c64d0951123e245848f1eb612847b1448b9eca122c7b64b2b84720a6a515c60b050b0a145154b259a3235bc1dc8cc2946b1a0c0708a408db3033406786d88cff1b44496867f01a628d257fc60b14fd2b8e16783068f2b2b8c0bd41d78f2a075c36c4af78e322bfa3f5d67f2cf238aa32fcdaf1b661fac64695291a710b865b183bd0506041c32f82e090cb003c43242f585ea2bdc6ff4b1f82b22ed258ecb251a46386c0c88cce962b37f47054b0186320b2a48ed6190b060ef648e9565077a0f046324aff8e362e5a165c27f059609ea57bc431086a376a17ac433086a373a14fc2f5053d274e5448a832cba29ea478c9d113a6273c83989d689eb056436888f0824713d40914af596c6586454d8106945f019411f8a2e95df0fcc7d1827e92a707ec4a94ae38686441c3134ae19b0e38e47f88b328cb7196c5444acb8cce0caa562c17b1505254e38c88451cc1177653c85dd12a6038452e4a7981ba032c52e4255935209524dcc70f2d6226a2395c72b15090b5e5b182d72c31235696288d48917122c7af448f892a123c7ae48e391c626e2482c6d111eb0564b0c88f189fe3d0a471c66d0cd629e2470d28104f9235647088f5120a238c46a82c311e12afe046808f00ca3adc46a4ab182b2275252acb630cbe187a479c28316c6041c32f88f2862f0c5c55d828514a9197e083865f16c5075e067830703ad2a6638c90708437121c994846901c2086a549cef70c0a1ac4ae14a87a92a29ea53fd5810d0929de06e80cb060d29be06e82991dee516252ec3072d1d29667c6827494ab1c445158aba948b38342c08e3689eb13d433086671c81290614c8008947f5ac437b4a358c1627dc7df86d89457135c3454a218c4e2a6c0bd49bb89b646da2bed165144114b676a892c89473964669944b1375125e81a857c8923125c296849109463d8a24bcf5d1d06125c7ad4a218c0a285ea2884710069285623493292415284e9918682941b551c4ea4259a9e20962501cdc51b1614ac6d5452d9d0a122c74345298a5a29bc2948a4493f727ec73a49b9951219a453d463793721032296c5270a5a292a319ca030c6618dc7a64a039e4618c479649fb9e46125c793400980121a1a4fbc6870d12024c49649cd80ba01424dec05d08c9263e0fa898e81d303a481d49bb965638246948ab11c4100c60188023028526e606680dd03f11d9e6d4876715e925fe07781ea92b33dcc744442d8e2210b23b3ccf31b8e32441618d9e8dab0b3c36a45c58be60e248f645a7956e4bf220cc5d10e7210642e2876712fe147427085a7006205f220cc3df0831223643d888d12b24bda4dac043182926b66188dbb2121262645f95d710fa47f24bed41f2bad25ee10f8880885714fc21586489213009c52f47e1804e53c22a3c5470e6e2422314c30b0fc10b2618d83190c52)))) (q (q (ReplayFast.packedGroup 6 0x122a0c1c3a9076207ec0348047003600241d183eb075e2afc1278229066a2a445728aeb083e2bfc0c181e4849f2c0419e41ab808e4842068c8bd02b101a67db806900123e6400d83af07620e8c1d4819507d601947a0834313a901a63a7804707520e8c1f583b1058609c40ac808f011a031c0689619122607dc75b404780360ec419d81ab00ba01a402382f10c4a2c9c0a182cb022612cc9b8404787620ebc19d80690e9e006c1d48047080e0b2c10dc24f1cd5011e1d881ab001201a43a7842f00360ea41d183eb032a2da402384b30dea09a47a081fb2ade3cec56a8f08808f0ea41d183b1003601a4004819506762a5c46a827b05963de412884bd0dda11ec02382050db501a63a7800900360cec0d5805d00d22c9c54b80830595065e01889bc80d306ac02e800900d206ac1d1819700ba0cec00d8009075e0ec454b82cb014644ccb558e8a835700241d483b1032a0ec48c7840700620cec004862b00360ea41d183af03ae0b2c03f846f028606ac307955b1f6e079638f81591cf21d54570848b20ea2eec2d5869d05fa128a0d5ca970c563edc1f58e790eaa00a4376868f040a08c47a0834311723e040d58ae083af1d3c73b401b8012006c10d874d01730ebc558401b8036075c00483af07620e8c19b833b00ba00c42038963152e050c23381e50052046427986ed2aae1aec05c89211635006e3a68009075e006c558821b875e0e8c3588ef703ca1bbc94083190679006e0eb801b0762086a0f2c6b11dee56d437741d79012006a0cac5c50de9006e3a6800907460ebc1d8801b1cee06540eb81e5047208dc22f8465083a08f20f2ca9326e60cf422f87130e1a0c6c18b823c83af0ec419d805d00621e320cac3a907460ec41d780090e9a2a4c00d8e7702b258641f58f99032e075c0ca877d0a020564b0c83eb140d06567cc83af07462a4c3a68195140e109c27c41959f320ebc1d18a930e9a0ec419e827f0636065443082f509f1075e7cc83af0e9a0ec419d8a97242609fc5df81958a02281a00dd18f00364842034ca970105006e1d483af00120e8c54981590e9a0cdc19d805d027215640ca867517bd00261d483a307d61d3c0eb890503ae0ea43a783af074622f4004821f15ea23c2004c00907520ec400d824f075e01a20ebc3a90762002400d824f298901a657785f280371d3c1d483a307d60ebc00d806902b21b4427f96191cce122a034c1d700360ea445e806908e2087c4e9941f0f2901a6004806900360cec0eb83b1080e0e8c45e803100ba119c34681430232044c19b83af0752095404081e484ab29e4294870929f10796259937103c9075e00d83a900d210bc00483a307d611445b484f524220ea41d183b1075e01a400d80090896114c19d81390ab209541f5842f08a22da44a9845303ae12cc2bd85790b561c7c83a89d683af0d6430681d684ab56c495e903522f64f2c49680df1425006e4b18255003605641d783bd00d210bc0048755176a22fc43e873b08fe52fc14f85c70c020cf4548821f0c3a514214fc05d05d619c200dc01b00d2095445e829f0c0a459400483a3075e0cf4389870d05aa0f6420e822304f63e34343864b09790a7e302916507620cdc02e84070b250956404800880d31d3c03441e58752118c19e84071665075e0eb86871f1a238413d406980d2079436883a907460fac47a41e587520e8c1d883af0012120403481e504aa140481f85f284ab12d42f585f3118a11dc2e1960707e61b6493f868883cb01a42388481075200241d881e5049f020446241e580d20ec48c78407059501a61d480091f320e8c1d7806902b20ef4b0c81e504e21d5412a8229046e0cd412782651fd6232c164847f142e0b64329425583ca0ebc03483bd00120cf438687112a6601fc55d84790dd2409c21641e580d20ebc1de800907620cdc19d81e50437086ca9940698012093c03f806904520a7a034c009049e01fc8b280690ed60cf2127d533001101a63029165075e0ec41d183a9066e0cec0348255091e01fc0408143049e118c08c80b904ed123e302827b1f1a1a1c32584b884ab04fc12a448b82b258647f58bbb11964a2c164447188e20cf2161c2c30ac208a411b89b88903463c758435986b214a2231c24f0d0e3e3413b44318c1a0d6216cc75d28e10b260ac8bc4853f0cd42be421b80fe4f3c0a1811920fd07961d4813f0272079410d424fab720c1a10dc13f15ad00263a7824f0746086c1d78197047200240ac8b88849f1d3c1d1821b1f32065a10dc29f07520e8c127823904361d3c16c421b8862093c19a823704720a7c1d483a3075e086c164874f07d6247424742c9a2b20b2422f42d98da205641f582d888630fc4127c74f053e0ea41d183eb049e2414004d1e300120a7c1d783a308be11c419e8a2b1379002614f8009075e0ea4238833d027e0b8459782cb03ae3de44aa424f853e0ea41d183eb075e093c23181590da213fcb0c8e671ec22e7c5e28431091a3d9cae38ddf1a92378ca948c9e88c7093c14f83af07460ea4595800f0436118a238c3af07460ea4388831914820334adc8b330bd209da231c3eb123a122a127c29f07520e8c1f583af058604fc09c846302b20ef43689619049e2192231c2c3027204fc14f83af07522cbc7bc89f70db2020c0eb4427891e52d46ee85010b8640fc2f743f18676) (ReplayFast.packedGroup 6 0x82639f8315075200d4129836904ca0db20cbc7e5046d027e1d8873f062a0c74a6688130ff619e4a2f80e3161213f427c877d013e111401a8a910c7900c61d88069005a087401082510452082418b831507520b640188407032e0cac280805502850b6639f8315046e4c641e2420984520dec738831709e61cfc18a80a30a0210fc11b840705d6050c19b8113041108de9078679152108a639f8315299a1feca2f823c83f704fc09c82fc805b00841288237076201a410e83a9005a2324012822903f509960af84c284531c5c3bd887f045107ee0fd891e84531cfc01283150a7e1c548c785f523f500b60108251046e0ec410e8025062a01a439c831d299a204c97e853f232a1fec16c82290c1e00b4864842501c60994a38905f27c6542a16cc3150ab64324307802b04a62c2413b42378762008410e82d9046e087c01280690752232419d862685b308dc10f9195144108de10e8021062a01a412887410752483c1d88237152e1cfc18c8483048623fc02782d9118a39da16cc717119222e40bd8627110612ec2358998846f0084128920f076208740348739063a53344098a9701c6007447f421d85b20874010825105ea08dc114831507521cfc51f836d06d2182c0ae83c315210bd616c82610dea01a216cc06900420c54128920f05b21cfc18d813f02720bd476a82a686370c541d8920f0dda101c39f831b012619f437b89cd0e650c6e27e8bbf0de90b660108251241e0c54012871705b204fc09c853f25fa24b42fa877b10fe156c217833c85b3008439f831504a20ec41d1920f043a01a41d4840705b20c6418d86ed0e1e095c20382d90672487c0af815d0286007454b82048673130cae789608637565c53f86870d6a59c218cc31507620db4854831a862f024c06384f2850b24b4142803485b33e347ea95b506320d9a12fd4852b9e169210ed1df00d100860348271004101a612f831500d20c5c12f806905b209441f8821c866b00b430792fc843b14fc2ae8139027e0c541d483a325fa156c21884210c1e094c10e827685b3097c12880690762009418a871707521ce48ca92fd0bea0b6410f8229046e0cd419c86790c1e2bac212826515320da442283b706b10cd60128a9911ed0b66034825f062a4bf42fa853f0752465412883350e720ec40128717241e04fc09c855b085e0d3c16c8a1f076e3ef430c884506b33fbc5b7434f8e2e22fc43e833d8c3223da19cc31505b226a4b08406984be0c5412883a900d21cf412d8c41025e0da40e886050e2a15a432c86c30d8e1d5a18dc31506d20ea490783a3213e0c6a034c25f00d20ce219dd4a7153253c42fb8e4e86730094199433789aa183c97d421d94ee56ec84f807904390cd639c83e504ae0da2199d5d929e22a12195c029003e04640ae8a3908ea487c40b95ce80d346540bd8f970e4601a2132c26512b212ec021431b86da0c669e78274862f04bc30292fc85fb0bd430780350e2a1564ae642f5888a4c6427c42d9925a4bf2165c6fb1531097e12f80210e6a056436186050746165c32842c99992198466241959c6a06547bd42c38e461c9423e429f87da199c3308d7084bf097c565944484bf575c3268723140109461ba825f053e056401083a3058625340ac82c9242214fc12842c98aae257caeb42c386ea3ffc3fd8020853f097c1ba815900420a7c405853f2422245c128d665066604e4128429f86ea4654010425f86ea008412f8271a3be056212fc37507520e8c010836506ea097a135c64702b1097e313886725ae243a12cc6b32169095636190b484a324b4a504021875e00241bf80210472478c5584021875e0ea400483a304a20dfcb0c8b63004205645498107283e5302128c3af00120dfc4ea83af004205641d18a9304a228243958a7c84a300841d1825102b22a4ca0f871711b2534c80b4251875e0ea4004837f16ee0e8c01083a904a235e41d78c850e4a056454994c11afd09461d783a900420e8c0ac8a9304a20ec40ac8a930e2e26ac51389f5145206445c88a23115a22ac48c897684a3338c0d58ce4849f1c5c53141e5964a24e492c41958502058c2e741238d62060a05cc5af0fcd0086004837f017222f401083a900120dfc1d18123075e2f140ca87191769048e1d7812283571974a784195ac322eec7f588cb287a2f02091c00906fe0084a0f812329e22b2c5d786610655048e09195d680d30d7c3a24021875e0ec41d4800906fe01a41d18021067253143be81592c320fac0ca95b11f6a3adc550419588fe41fc2bd9371277a148c1f041838c0a52da034c6050042002439d847f0caa09ac25e4021875e0084004804786fe2752010c04724220ea4004837f00420f8a023c3390011008621d866d04b1006e102834e801300241d483af0762006c0238069032a060c01086f5089e10fc18184f301262aec19e8a911f6e1bb428e89110cfa024c34782dd0746019422587550a960f6438f9017145d008687981ab008e06540c18069075e0ec4010877d00a628cc27e40218012011c0ca818303ca3b541d483a3075e006c0d58069076217cc1f98b6512ba13f420e84650042007c11b825f067a09d4389870d161229bc18b41e5835639da0cac2390c4a1c4419e41839f6e00241d483b1032a06ac3aa806921d6002400d83af07460ea40c182230dda00cc20e8aff0d1e)) (q (ReplayFast.packedGroup 6 0xcd421b94f102b219345a9894f196102de35980ab848e542c055407980f2002405b82d90496199c60e8667005205646a38c9d15fa0824335870506ba37344b7831686bb57743fe8f8104aa060c7dd8de485b302dc004824b0412199c4b78029062a0b641ae83170cce465466c435d8cce25bc01487171fd622fc45c8317103e3f6c3bc8c81159a26b46378339874a2d72199c331065a049c38195010ac50b66333802902b218b43398ab517b230040efc949128e0d7c0edc717299e0f0411f81db03be0b6480982bb0a2e1dd218ac66b0e0a199c4b781590e2e0ccc0948339060a38341858315116a0edc12190d286730ce4737825519b10ce612a8b308253199c38b8feb117e201c40f88cb1fb6214c19c8d55060a2c144cb953127fa567ca3e8129299e0aec28b93a4867310dca0888fd0aa62b349da861317610cce0ac8bd9180209540c18c5b0d1e0f0416c424b866a10bc8c780b70666092a19ac71713110cce0ac95d70e4a0954129424b8012056452f8255281502de00482090e82092c3338783188e02dc4b78e6f162a0c5e18583da84970ce452f4079849601e2171d4151391092e0ac892f049619740ac82e3074a1bb43598bbc85c7092c32e802902b21c5c37686b30dea35fc08394d884b700248ef8c5284971bb434787210e2e0b8a03cc07929e205641d286ed0d660cca03cc15900f20bdc9698259283e297a03cc15904b20564549897c80a3161429b4029841200a4028824b00f2082412d802904961d043138809150d092e014820904b6014438b8317004a0ddc1ea93ed0d1e59dc19a8feb113a576412543358602103454b9356862f0824028825b027a0c5ca2295d6862f04f4aeb82c9a3be009a12dc0510052082418b82c900f30f541bb825b00f20a4430d804285930eac104802900a20c5c4a8829100860b2401386670327064c4334317875616d44e842c98c9a2702028c3ab041201444e74267804a0b22028c267004e199c02883ab062e03245e143178cba2ef2028c3ab04ce19743358335004e00940288317032714fc83f8193023a0e2a18bc65d0cce2ee438b88b91f021d0c0048029243a1a3c97985ab062e29acb348a60866b009401382090e0a032451d43338c9a2d82133c3ab066508a60048c5b0192314a028c029041208a402885b310cd01461ae802904520024104805110ce199c133422980520824114833506bb002419ed4f106790cd6014820900a208a6013921d0d620d0a028c009066900a61ae822906ee0ea41b5873f231e0e2444f92110882050401780290226014440b85c90dad0dae1ae83a904122a521aec2292d6e08a401283a907560d7419a4359804a53c219ad4f113e108a60048c5704120cd41ac92110452049c6238c5529860c343c183a11a350d661ac820926160d964f394c313fd0d6662b83350cce05a41ac94c314090d6633389ec866b082419a822906b10d7e8ca8c5a86bb53c43248ba1025a2a8a1acc00906b2002432483ab13490d66a788353a32a27c21a7d30b0c92279a19ec2150c910cee12a89f086734654a0f43378652575a19ad19512f90ccea7889d685fb184417e432f8a86240a195c0092ce902aea6680aa863b002488c414f8072053a18dc0f727850c66209870a81c30384337406d888201b218bcd8f244d092e7128e3d0496375a18ac6c329e90c4e21b8c2e85970b2caeb4307983610dc61442fd886e10cc45342f1ac724c62104d37304110a86568854c84130bf417882a104110bf6183918f060e0a8417e8030860f0a8470e42fd922e0d4a150d195043a0cca14dd6a9053617fc22e82a085eb17fc3458a6523cd082e5f9820b295e2fda104c21d04110bae2c28a7285c754b497942d98e2e5afa150c4490b4d0a66392862884ff04b432442658d66479a12fc1ef131d094ea7888db0c910946a0595d68473059461b423785720fdc171422f8e762b72114c80914a508768f18026843706fc41d4219a3ce482c14c80e126450826aec817a83f71ce406e83e7143d065e36191e6828715b425b413f80ae133209cc4c70ced04be10c82a082330f5c8f840698e4a0c4c8b94047910a49fa010c2db04bd002602380690012402c01083af13a903461298257148101a61d794fb00d1027e34586850d9649fa023c3af008d01a601089d4808f011c010c3af0041014601a82eb022615da010c02100a222f4097405180423e64010809f088e08e40348375241e017411784990762050c028862506ba56da028c021047201a41ba920f013e08bc02e83b10286044c028849907460ea40688de72b0a465c5cd40d1804208e40348375241e027c117805d0762050c08c9596813f00847cc8021047201a41ba920f00ba014418a83b1013e0e8c3a083a901a24b440a18113245a0dac1b6958504ae0fbc06f8911060e086c13f40d1804208e40348375241e017418a813908a24bf456f884101a101460108f9900d20c54010873904720dd4907805d07621c5c09f80510286044c1b68243232a22e444185f5004a05ecadb872308d618fa09fc05d027215642288715065e2b7c068c0c71236020c745409f917a0082034c0d1004100c68f18158804309440348021025e543c004802d8e7a096c4b2402187460874010831500d209440168031013e00ac19a409f832e04e409f809f0e7e0c54104803303f5) (q (ReplayFast.packedGroup 6 0x3f6c5d8835d18e90b2638b94d718fd0ade1d08d2284e702ac114817b0cba199c014821f04e6099c158c0270e2e22fca1a8fdb065a2ec4184838b060909ce44b802701921d045d8893e84cf1c5ca6b8cce845305ec32e8667004e08a4600892f17f908a60bd866b004e08a416480432d1254fa114c17b0cba199c013822918ae009ca9f86050cce2f64a4b871704ce0e845f54267a97624ca110d2d30d6218141309544832744ccb0940ab8156064c11086670cba099c5768ae92a1e2b9a133c0270052087c13382c925c20e8456d4267965203245984221832608564bd8028832702ac55c81930cce0b2455a41938c9a2a920bdc029043e0b2a055c7210052087c05580271ffa3e2c45685f9254227aa055d4390cce00a410f8a9b0e2e02aca6b8abd1592032456640ab954e2acc0648ab480530024014407991a251f2014c17b0052064c013842a805301e410480ab032600a401286490f7626ca105c007139d00a6003802900f208241058b570c9a477c5d9866d0cc21c14b448bae84171c5c1058ba516ae53445db420b8e2e2c445638a631645064e03c820913cd02ae0bd9195005202ac908812700f2082432487f12422049c29f952518aa099c184838a8157082403c8c4d29e2009438b8bd30e4a02ac6238c4904aa19b46268193181902ae12c80ab1899064e1e087810305061609e95d682f701e4104930b02f600941b2417b841201e41a740298052082403c8a268253001c1da4079801204a40bd8079004a1cb44ef417b801205ec0948079004a0cd40c2820b182e160460c417b80f204a40bd89df004a064c105c649025a290a0c9cafb030a30ca0bdc12900f205ec0128335030a064c324812d1ba21e1c12a8dca83271c5c6108feb115a2e4412a8c1a830b2aac4ab8af882f70d6403c4129801201e40128335085e463c0bd807902520e9401289a50c9105ee0948079004a0cd421b83a5167504a60948193062601e2094c19300f20094440820b0ea604a438b8649066a10dc30a82fd056e575c45c87870dfa222c4db818502f6512410a88550b7d08563a09456830b1bf439c87170bbe10640c284c7279a3e52105c079042a064e0948079004a00a410489eb0416064c11080250e821c5c61995d70ea210bc21986fd0e461f3c3e6923105624654176827313c50ac65f28be904e709cc7ca42218ea61c5c61995d7086e0bf437e872317c62ab4183944910aa308a0c9c1e10325082e09489eb00f20094014820929e230141058bf50e821c5c61995d7085e10cc37e87230f9a2ff491887d305622fda105c9eb004a5a9c2c0887917f23f8c20c820a825308840948079004a0cd421982d90627009439642d9805208243a087cd0f0e465416c894d02f50b66a24817a856f009415b8648844304a403c8215804a0cd4324842f024e158c01294f104290786b5d833482530824014807902520784012822105b21c5c19a95d70ea210bc3e79231232a2534176d2310e462acc61f8c352436049c47d42d9804a1d0419a84330f9a575c39185ed17d108863a983352bae10bc17e87232a260c1a0f0c0250e2e53c47f58335115a10cca0485ed1369064ea788313066904a60c9802900f2009419a95d7085e10cc391812927621922094c12917e1064e01480791416009438b83350ea210dc4018bf512464242094d51317f902ae3928717111101e601481590ce608243a080ab00f204a4333865d0cd633f46a38c9d15fa264c4c887050c0a076cb438de4825301e432689f880f300a403c80ab00120824110866b0e0a093c16c819308ae00a40ac82090cd61c14333824f05da0c2c39287410252419c73781e10cc62c545ce88b511be090c1fe8d0485db1c943338b171cde0c5c6fa41938cce082433587050f06064c0ac42d98052002433382090cd61c141278c811ad61c942c083171aa9093e32e866702b219cca9f8bd9128e2ad460089490c0a076cb438c5a844319340558209066a10cc382842f29e205641108a090f0e5a2450042218012544c19b40ab81560564110865d0cd6093c8ef8de102463632127c66b0cba00a400481590e821c5c12782d905da0c2c4e482f70656090c8668fd085db306c0918c0685b319ac32e81591a8a048c698424f82b2326c0918c86844301e4055864d0052056464c8c7715822d440f082f7074a318c17692a9194102ae055866b0cba00a40ac8079041202dc16c8221049e0d7c3358221049e19740ac91df02461d0438b8e3116522ef47f883a505ad0d7e01481231afe253c5b8424f8e821f3400c83a517150886185866b0e2e3fac45f94c3100e207c4658fdb024e2ec43098221110e154c127835f078254c47e8947d1fde03d47e6435f8e4a19740ac81230ea61d0438b8d511ace2dc491383a51abe0b5c4c2424f80320e945c0824f16d50b66104802900f202ac05b866b0cba056416c835f024600a40ac8cd118fe32ec56492a903c216521afc1590cd60b64091865d06ba1d4c3a08cbb0c760b5c1d28b5886bb05640918c7e85b3260c00c40b78cd619742ab81590dba0024339824b05b20d741b580b700120d7a1b5c65d00120d7ca8786c086bf048c629435d8dba19cc1ae824f155e24ec49e81da86bb048c5fe42d9936a2aa449a893103b62fc2125c1591796048c5ea40aba9e2092c326815914121acc76c80aa8497) (ReplayFast.packedGroup 6 0x87c135c7170ea22d6caeb40d98e46036212dcacf02c10966191839e84a7083c350424f8e2a08440908ae48493019c045850d20d9084e08990c910350286308874103c2155c01380250cd63bdc39d896504260284032824881430c442a080a084971ad437640e1a2a2038493f42438ace15bc108423989e23e841aa40eb81d614f2114c50509d6230a10ac399249107ce3da88310a26252c9ce41ed807e01d4abc80ef1e0d078e051801f00ae11820efd46301c5076e8bb91e315e2110c281419580ae429a0c8c2050dd904ae180812b05fe081437940a1814204ec229856080b7016c1204177ad2e1042095c1ef119d02ee22784b6814325c456b406580f20ecc05d80a10fe2019200dc1ed03e6006a032c74100f202e40ac80bb014200241c18259074e0192050c0790142184440585cd025505a685c90ae814302ec0ac87410c22028473b81230685006e0d384fd0126134c00d412b874e0062050c0bb02b2477cafe80a0817701e41d9812b0176464403c412baa8e02ec0ac8ed500f205a40f681f302ee04ac39441778176465413941698be602ea032c3eb00ca3d02095c3bb030502ee308812b0cd61c1433380ba825701e41d9812b0c22202c2ec412b84e605643a095d70e4a093c16140d7876601e205dc80b10cd02e61d6807881433ff43a28725014102ae2db8a108143330c20285851016325203cc00900f20e940ac8177014219ac308870501565a2412d40ab82ee028403c81590ce602ac05c83a50cce2f0c32e8667153e249449381da817305dc0508667067201e2055c177014201e433381df074a2dd2050c15923be0564497807902ee19740ef81590ce602ac30880a10176035c36680b90fe204ac0b48e310b02202c7034169878218ec32e88f90cce26740ed412b96522c34a558b128173314c5598c350fe202e461f40d789b20e9411e40bb82ee01e432e866b074a2e0a050c65d074a2dc203cc1770cd6184400c8159014201e4b44872880f3028403c80d70e4a05dc33586110032077c33381590ce602ac0b481950c0a02ec095865d0cce34b44b5896d03b502ee38c8ce71b0a06441e38d6126d202ec3478281228906560ef8169014201e406b81770cba199c0ac80ab0c220a7c6918299032a1364408864f1fb6577470140a182ee19ac308801902b2048c0ef80ab02ee18440ac91df02d201e406b865d0e820b5c0f180a10fe208541148e1f06fa38c2114c65d0e32064431d8e12842b349c68583491a210286050821483c71974a0a8b7081af035c0bb416980f205dc06b866b0c22006433381df02b202ac0f18adb15d204ae333880b02d204aa0f1c65d0cce19cc11487f102462ca45868ad915ce078c58942298cba1364b30951f160616049f98b1281af19ac30880190cce056406b91df0561035e3338a050156077c333865d0cd6184400c822902b208e426c87f102461d0416b8cd118da32d406b8642847319740ac9661282a2d62114c159159a048c564407982ee19ac30880190cba199c0ef8159015608e4125872500f2477ca9f8c0117d608a445a88110486218a03cc0ab03be05dc333866b0cba184400c824b0e4a08e40ac807904a654fc6008beb0452316c61b83b9102a1e4446886be84a705643358611003201e432e87f102461d0416b8c53186a2fa406b8c3e80f3197433384d904a654fc600822918b6470440a868f00f1094e26c96612a3e4fcc360424b84962f6211cc159156a048c559422998022fac0ca82391c6905de326825302ee08a413583a504fe1cb45a9426b82b22a3c46f95d9159108a6135817704a60aa40ac872d0c9204b45128ca302ca575c8f0822928cd09ae0bb826b01550aa63248335024e155421785631585094e0bb815901561c641298bc7166a237c19b4253954a191c5e795d71172059437f83290ef20e34114c281069505de32682290e5a094a050ced509b23f4c27e805901420ab415486f30b9e167c0bb820484e7297c133c7210e4a2d8210ac4d90479077e0ef80270cd6199c30882150e4a099c13995410e0a0ac6b44878284cf08540ef866718ae099caa042998cce197438c8b1d1ca508561d5821484e70bec37a421583be0854133c6110cce009c335804323be197413383852d120ada133c02723be166412d421583be19ac0558611042a099c1d0880b0031099e0ef866718ae219a12dc65d0cce2ee210ac3a103be08543338c57178508560ef866718ae2864a7e88cb140a17ac1e395ac83bf002412d81df042a53c405586112bae1c944058bd10b0a26d20efc1df04b71cb410ac3ab042a1934242424fad123222114d40b14bd0856a7881df232a2d845d082991545077e8ca8250816f209c88040ab8c22002405580b70cce0b8c52540b7842a02da055c0b70156077c014821f1102199c1148bd705622b32114c21f02b21c5c5eb875110060cb418481230e820e2c64441df8052087c440874117ae24fa055c029043e02ac05b888103be087c114888107ea1c5c18a877b0ea221fc4018332845322043338a9b04cd077e0ac86f50dda1ad42ab817b87122c2205bc0ab07ea05ec0ef80b7049e525a0efc0ab02b205ec3338029043e2a6c3398229156a077c5ec422982b200a411081590ce62acc5ea88f91282076c12d40ab82f602ac014822904e619ac32e821f05920ac410f8717117e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c6c38a82b50ebe008414487e9029d00861c283871e3e100c01041e9816e39d401c8003055a3c9c2f38a310f161e3c3c987970fae214440c8efd03d23c8412284e909da0b52122c2ad1e4e03940659399013214bc76f8505053507a605b8e7500720ab4518879310a21e2c3cb8f270bce000c06584f1228608a49cc829e816f000c1568f2701ca032c07d81011d863c142f381e91e4213c41768187031e062c76f8efd048a0ba4792858f0a0a02dc9e242ed81f63b0c79381e91e4213c40808f050bce0ab407291430f361e743eb88510a5e030489e42e38ada3bba0f4c1e91e46040c78e8003055a3c9c20d84b32b42159479591990dca0b8a0f4c0fb1d8602140808f0502063c740018f2701ca031c1768f2100a60bec27484ed1e4a10742ce96212c8203442c78efd031606bc0f4816b0212044449b856f1ddd07a628380670bce1f243e387c110a21e943e885a905be07a217dcf270a0e04047828003055a1b84425884920d220fc3cb912f058703ec76181011e0a4e6476f80e50196026416181870316163c177c2e91df90bb60808f0501f63b0c79384f10dc2212c83495ee85c71bc451e41df9e3a3c540ef90a128050b6677e82d5ac863c92161c0e501964e6404c88e7053d03ae07d8e751e460ab4072803f00ea1e2479380b3906257ba001c00300ff3c9c79485e51e0a0404082827c80073ca40018f2305863b0c03f8f05020201dc15b8f2480ef040473a803900ee3c9c28482ad2662041478e81011cea02140338f270a120ab407280cf0196031c27484f104724c347908f1b083a4c8c15a84e10ce602cc3f690630fde41e43d0931b03be06ec777805f1dfa046c12d40b3856a019c143924104063c5457282d701d606ec0df8efd02363bba03fc08500ce3c9c28482ad01ca06d4059831b20da01fc73a81031e3a08363728f2a816701dc7938509055a02cc73a81031e3a0ae415a8f1f1e360ac4425884920d21e5c10695eb1e49083679380e50472500c78a820d0c8a0e6c165809c847313a427885ad083a3c82059c1b51e4e142415680e5019e01fc425886d0a5e13a427684f11e4a3c84862932280ff00e41569079146101de0338f270a120ab40728f2d00ee3c740828f0504723c9420a84ed0a5e02cc425884905b220fc03f42399e5a01dc78e81051e0a019c1568f2705aa08e445b884b108e0b6443586a7035908e603b8f1d020a3c140da8f270a120ab407280cf0d321a6c11c8f2105b2212c436852f0b7a13a42c7932285b30ab483496c885ab3c1479680851e4e0ab418d82c98dbe3caa03bc08500ce3c9c28482ad01ca033c06582bb0dc61a4418d884b1092211c78290790f2e21dc03b80870202077c0df8f1f1dfa39d415b8eef00723c9408d809b09d213c40b08f2106c659c41088ae4858703fc07d827c83bf39d4b6d8f1480073c9c79485090006077c792842305863b0c07d80ff1cea3c7415d82b505623cb478d884b0b5a41e427b82c885873ca4793850905aa1e643ce907910a20ac478e810502060b0c73a42d59e52000c0ef8f250846031c16a8e750206040478e8f0505760ad47968f1b0b5a1a042748ddd28064e6478a8edf2cc6083432b42d59e4e142416c8f1d020a0b5216cc2ad0562212c16bd07911610b560ef8f25017e3c9c28482ad01ca0b0c3c4879310d6214477642cb83163bf2161cf0500720ab451841df9e4e142415682c31096212483c883f0f2e077c78e80ff020a040c7618f051cea00e451841df855a3c9c15c82bb056a3c7c7968f1b05963b0c27694031e2a083416b8f2100be22c473a810105aa077c78242d7a78a450c2c78591030e201477e42d5819e031c20d84b3006a121c7e486412ab50b2e15680fb01e239d2164d5791e410b0e1568f2701ca14bc2768ec301fe0b0c78e40039e4e3ca428482ad05323b0c07d80ff01fa3c741618e751e0a3c9c15680e500c2212c4239079006e000c03a42b1855a0b0c79342999e4e3ca428482ad01ca02141588eef00c606fc14c42b19e4e3ca428482ad01ca033c06680c705623c1408092551cea3c7401c80750f262144161d6d11e550ade73a80391e4e1424156942e85633ca40da80851e4e142415680e505620a6643b938f108e163c29784e909da0a62158c1d9055a018473a80810be2261a156cf27055312ac795429f9dbe0a6e1228f2485333a3c7924285831e40f49d04281892a3caa134c4b11e5509160c3818b1dfa04549d541dfa7323b7a0afc21f043904965b283f30f96439c092412b956e417a068c5a12c0d02ee23580bb04d209bc3198f191e5641647ac40bb9d0218c473f407f8d3e132a015c5ff28565aa40ed83790bfe5aa400e83a10e7e2bc401585030a920b54b54824506f2007401594650a0500ae14d8e76803b00ac1e883d3003a2c640ef402b85fe0ddc39f801d050200ac0f7807f291a558c2bc82570a32038a03fc15d06ee00ac1d083ad05fe0eac00e82810816034412b905f063e46ccae285eb0ada49ec03f9641096901fe142807f017503460ab85ea80570ddc1d5801d02560a04b5b82ff081a0bbc015815f01c6146c3d4402b86ee0e84a468de70fb6034200ec00900560ddc1d596a9003a09043a783ad1daa00a449542818e7e0eac1d082810e261c4416a428186ee1cfc17f921f06d2057c12b81de84ff3d442768ec884e7) (ReplayFast.packedGroup 6 0x7a479280df0d6e062c27080e3272607644a28a808317136c28e818a81bf137c272960701be0a9c81a857a83d357ac27688371d86217416885870bce3c120efca47149a197452441d983b2509c53d41d98cba196a0e0c6dd0ce6155c791800301c608141598f2d0c661454587418b9e561d3c3298633004e2a0a0bed1091df9054e24d84150a1a4d7c4584147a0ba1df208ec51d1e49015602a81a322460ea46ec4103949e09f2080c4ed2d2503fe2ab8f2a81fb39d407dc4b3010503ae73a803900ba107c210841d0836565c7928f2313f65a7c6ec40e580ba071409582cd0812466c0fb898122e1032e214841b1e4a472c79140bf81263c8c02e8573103624dc0ef84e92c4102ce433874f151102760768eb3013101b62598053022637640a3839727e2090c036409b89423caa044c50b0a123cb44c58f2880ff02cc414407789e2181a010c0090289000e0448ec301f639d403080ff1e3a0084794807f1e0a06d479385e500ee142400182ad01ca032c85882370f121e3c3c98f1f0fae214410a81eb116e3bf416f808681130084794807f1e0a3c9c2f28509055a0394044852f10921e5c04e809b1dbe01fc78280770196061c0c582ee81133c9c27880891e41026e79380211e5201fc78285e50a120ab40728041031e031c79080892a220262044c0771e4e033c27484ed26463c9203fc07f0f32032c06680cf143a3b0c0808e75007201dc79380e52342203404d8f211e4a13a4991407f819603340678a1d1d86040473a807b855a0b5a03bc02100061c4c2c785a500ee061c79380211e52142400180cb02420d840be8f1f073a070478d807b1d8603ec07f80fd1cea3c7478288ed0bca0fdc3eb897e80f7000c03b81870242032c0be839d1e3602241b08f1f057e008479481c100f639d40808f05031e3b7c027832480f73c9c0108f290a120ab401c938c80ef01dc010807e80ef03ac782810100f63b0c0108f29020602fc14c82b71e4601dc79241039e4e0ab40108f290a1201ec76180eb1e0a040473a85bb05ae21b2075cf2700423ca428480e50bca06d42dd88730fb2079a063c4f12a22450a05bc0671e4501ee79380211e52142400180cb01fe03f478e8f050bca06d403d80b71e3e0fdc36287d110d616ea05bc11d06b6058203dcf2700423ca407e8f050bca03ec0728eef0a621f5483c80b6807b27cc77e402180063c9c01e8f2100f639d4abc87890f1e1e4c41887b5104e1f5c42895ef1e4615b4777802122123c7c77e968b037a048476f80c71e0a03a6173858f0b424f1479240c78bce5014114818728023c9203dc03d1e42000c1568f2701ca032c07d810100f63b0c7828f230ada3bbc2f381b1050a3b7c02780c70f321e6c82d885b0fae44242c385311dfa15440c391ab2839031e8d08f2680f700f479080fb1d86011479384f12bde20cc41f8797058500f6793803d0186030428385051e463c942b68f2b1dde01ec1b380e91e3e106c00182ad1e4e031c081810100a612cc78e840d1e0a0c8cad083f70dca0a0c7fa8d3c81d33cac1568f27019e032c06680c71cea03a47828a1d14ae3b0c78e80390dca586a074ce751e4e179c05b87890f1e1ed43eb889b22125014084854f1df902de73a82ad216101ee793803d0a0e3c8c2b68eef0a163cb479582ad01ca02dc73a80e900423c143df905b0bce217c3ea858b26fa00940a9403d807a01ec05bc0030e1a1c4c1568f27018e040c08080531e3a3c142f380b70af2106c2598323156e5684450862d0ea61d943568f2c80f700f40018e7501d601ec77740eb81d23c1415680211f861e3c858402181d23c140d88003055a3c9c072899f1136442419f80051dfa493c1fa802081d3000c15680cf0196033450e8ec311621e243da80b71dde442477e8361073208540f885d5290902de001807b86b604748bd403d80061c443868713055a3c9c06780cd018e3c7c01e8ec300f63c140808a571cea3c7415c80b7037206f477e8eef0ada3c8c4588789106223a4af5840f1e4a034412784e903bd02de73a8039010a0ab407290be80f73c7c0ec807b1cea040c206807b1cea040c78e83f7057206cc01e8ec31e4e179c04288e501d101ee0d9803d1d86021400182ad1e4e039403080390bce008451887890f1e1ed443b87d7057e0efc40c940502aa3bf40c38eef073a46ca01ecf2701f603fc07e8e751e3a3c141fb81b300f500862f390d11461000e793800300423b0c0758f21007a142c28385051e5a3c8c79285650ad613dc987403d80423b0c05b8e7501fa3c1479385e701fe3c7401e820d1d7100f60758f2100423b0c07e8f05016e39d40018f27018e001401d803d1dbe3c540f48f230afe3bbc2b78567042507a60108ec301fa3c1405b8e7500060ab4072856d1dde06c488d40eb816e39d40108ec301fa3c1479385e701fe3c7400182ad01d607b43c787930fae21443488f2d056203044bf83f507ee3c7c3b293d52a79008601080b71cea0ab477d414f8a0a3c92010c0c7019e000c06681e91e0a295c78e80b71cea021403085ab055a3c9c0728e6309d213b42788f251e421074b1080d10ce63bf40108f2d0a160aec37188b10f1220f443b86ab0d5206e4937402189d2000c79384ed1e4a13c4790841d01a23bf4b1086732c82167406380cf019a07a47828a571e3a02dc73a8239261a)) (q (ReplayFast.packedGroup 6 0x4fc42f8405d8a36581c99284e91d8603b4297403980ba000c07e8f27017e3b0c01c807100da00142ef84ad11621e4c42880c709d213b479280930a323a3c0658eb90dba036c1648f2c81b7106c2ef80031e565b4478e82cf01c6036c571822704f5032e28485c31e51031e2568efa817f3c9c0638e7501e612b40b480be818f001425982e080db017402280050bbe000c0848113022a3bbc77e81b700da3b0c1628f27017a05443df8851017e020c73a40bf808a3c9c00182c5000a177c07984ad00f502f624484b31cea03cc095406d82263bbc08a8efd00da122425988931ce901b60898eef022a3bf40db8109000a177c0a8905b1f861f543c788191e0a3f1c0368e7480430084022c04503523b0a03dc4e909ee053c297406f81ce22c4075878f1e521f5c0374045817e069478280451cea00142ef881900f61f52036c2691161013e79384ad1ce901160228f21030e001400180bd1e4e031c78281991f8e3bf424484b31e563c8c2ab8507009e3bbc0db8111002200043d682b3239618cc08e8a0e809f00247e3804f21de01b422080e504ed031eb1d8004818706c429880e90fa1011602280bd81da3c9a022c42f030e011477780c3017a39d2061d17f1e4d02f68c7804e808b01140c380c7106e1e6c06180991e4613a42778f251d1e163c0cf8efd036e02f2063c187000a177c7e187d7221214c477e81991e09030eaf78f26816b22c4073917c80ab0acc071400580aa031c790805d028203fc77780c301be3c9c0638f210196179c78280b5000a3ca40e4805500063cac0fc81ff00120e040d18199072e3b0c77e907f01da40e456282b30c66148c07140c381be3c9c0638f210196179c782813b016b122406180b50a0e14940448f231e3a12cc73a90b301e105060899353040104ee0028f290392031c7908f2701be000c259851f1e5639d42ab80f301c60acc81c81408197001479480cb0392000c9ab40cb80aa3c14065804f028a3bba074c8310f6a11b400a815081973c9c78280c71e42017406f84891cea032c09d80e91d8504ee07b8003058a04ae27484f71e4a14148a540cb9cea3c9c78280051e52031c79080df0912061c07580cb1d8503ae07b803911621e2c3c787970fae026492f881909d20b62065c1871cea3c9c0ce8efd035e4522002c055000a3bbc089812b018e032c79040058256061c79385090bc2037c24481bf028639d407587b50276054478280050699050e0a685ab018e3c8406f84b30af503ae24480ea827706fc3da886b221216ec77e858f05cd03ae079959c81d3015423782cb1361031e79380df091201540748f290bc214240758f05018e3bbc0278e752af20d5c3c9818710a204ec46140c7836a03dc28485e1028606b42dd858f018e3bf40889109212e1efc0c38851027614ba063c115018e04ec0bf852f039a212c3758f1f20b60f240aa40c7830e06740638ec2828703dc4378873109a1f64297814b0a6103ae00180eb02833bf40cc81c303f103ae0748f291e4e03ac77785090bc210bc06f848900aa06ec88481410f7e3c8c42f88730b1616ec2c785911e4a3774795951322ee0d0a075c0550006071402781f901d639d2074c42f1e4e037c02a81531e0a07240a18eef01d259f40c381a303323b0c77e9143238e4422074c05501be10bc0a98f0502863bbc7938e752af21e243da882701d205f20a9c42f01be01540a98eef0287050c027c113009e4d520a9c1531cea05160d88f2700aa00240a2962b030e045489e88431df9054e79385e701ee0154abc878f0fae14c40c380208297061c09d41418b6257ba09dc00309d213c41628ec28257015401040eb830e068c8bf8ec281bf01540eb40cb8762572205fc19f1df9015679380df055228dc02a8f2301d6106c2ac8f27019639d406f80bf1dde0aa400185e70bc23c14794851f039256847e4812b1dfa44247e1878f11623b0c0d181f8825701740478199022a299c0a540eb819639d479380bf1dde0aa42a88f21246255e43c487b501d6179c09540ebac7e55e2065c0df0006484a05fcf2705523c9c06f80551e4615b479485e1146d015606f8f270aa2000c23584930a7e03ac08981770bce17847828f291f8e072402a90ef0ade39d476188eb03f2050401c8153030e04ec79080cb1e4a2adc07280be81d703ac79380df00063bbc0c592131ce9062e9a2857f1f8604ae782910905ce3bf2075cf270926141c23580df00064b140758eef0af6175c2e980e30566133c7828fc71cea03cc3d19039037a3bf478f819902960f34a0b40eba462017496280df1e4e000c0bb85e70bc23c147948fc70392015487785d31d8607fc07580e307a204aa0bbcf270926037c51b4141abde0114278817681bf202c8c7844108a2156402e8f2b0aae12247938551000643cc06f818b1e4612f42838009028258b408481151dde15ec3738efd03be06dc0f487ad1e4a18cc0ec96072c4208c4102418b8006473c7618489096639d4458878f10ba1624012813780f2082a06fd0f31016463c220845100ba3cac793813701be12f4a62847b03be062c79284ed1d860b4478285e714d229ac32e8a70831743cc795855700063a3ca5a86b70da624b412d85471e563c9c13e93931f3a17ec79640df826e43cc405918f0882114402e8f2b0aae12247938551000612cc5698f2303be) (q (ReplayFast.packedGroup 6 0x3b7c2f0803d00de01cc0cd8f05036a014c07b81e70faa1f443ec905b10b62144af88eef0396046c0068f2109ee013c45b80350a3202dc02040358126000c071803509c1003607b85e1036a079c3ec88510faa216c3d787d1012613040028edf0006127c89488b7001600340208055006d01ce03780111d861304793803d000a3b7c8dd84f71e42158c2aa89ae80df004476184c11e4e00f402685e10a12024c0028edf0006061c8dd84e909ee3c840248555093e01bc297884b20d2416c415885b267257c421c843d0b1a3c8c777840f00f214648d98571156e1a4a037cf2700223b0c0c384c1007a46ec27b8f21093e001476f804909d21df42f0850902c602bc05680f701f23c1478e8087054a41bc7778f1b1e2a081c10d853b0b3500f673a80f3007900d633982b3009a4cac01a828d04060a3c78d82872a96032a029c5e3000a3b7c207841d08463c847918555091a0e42008c0051dbe00440398f048023014c73a80831e46126c45880db0982014c0378f290b4239d40418f230936072428d80e71e4e00540c38f7f2bce3f040088eee81071304029806f1e5207240018e75012600140418efd0b4200540c38f7f02fe060409083a10249020e21180e7000a3b7c0c6834101fe013c79040538106014c7908519012a001476f8f27002a13c40c3818d1dfa021c77780851e52140498b408581da142404240538846024c0028edf0966014c00a84692422063487c8efd0fea17f40178121142d020e7918097000a3b7c001808300a63c8490d8928812f122479180051dbe3c9c00a80ed030e063477e80871dde004404e8f290bc2025a04ec5a10a3646c47e040118a0e001476f80030bbe025c79485a102ae1ddc1598011037a0e4c78f40978216141c0df81f30f5a02fc42388570a6a57fc2c54087abce17ac7d54077800a3b7c039c18f002901be73a80e7007b3c940028edf1cea00ec0308f27095a178428480751d721e243c7885d008200f49288f20808321ac41885090bc23c9428c851d1e463cb436f96c90c721a5c474858b0d321d142dc8417010e3f8201ecf270bc239d42568509000a3b7c01d80750f26214429784e90f121ed4af88eef0f1e2174049806100064c8c2c79227007a038c15980871dfa046c020845f295a2b9404e40419cea3c9c25680051dbe00ec03a87890f6a57c4777803d0f2621442f08509097a0174795403d800a3b7c0e281cb007a3c1200ac0c5002a001476f807302163bbc0868efd021201bc7938f2b04de3c7437281cb02c21d3c0128a88802b09ec0028edf00e6005403b8f2701da010404b879920d2245424484b3016903168b78e74816b23a4791407380ee013c03988a31ce90276104858a80e73c9c03b80b5009e01bc002805300e612cc2348a3d242243e49b98f2b04de1b9478e4099883a4e6c74740739e4e01dc05a804f000a3b7c020809909d201cc09987ab0f661f0442f809d1e5202ce2f08586813b10740028edf01a2590477e858f053a4c8478281b9026a3c7a039cf2700de02d403b841d013213a42a8809d1e56088c0028edf0aa601cc36f86e51e5a3c7428e84e104de478a039cf271e46141c03b80b5009e1074049806f01da001476f80410006398c29a80fd1096212478290690f5e216c831847311d204c42c5862d0c6618bc31a8017004e14743b980730e0e19cc78d8f1f061a0afc145409d8aa2177c29580b281333c9c791850700ee02d402780ed000a3b7c0208003013202743cc879d20d2214429786e10bc23c14794847302ae3cac3728633059e3c7205acf2701da001476f80411e4a13b404c87990f5e04cc1548077000a3b7c0208f271e4a13b405a8e7500a6154404a91cb1e46106c25993ac816b12b405a40779e4e3c8424f8f271e42001476f91430f321ebc07685552252005403b406f9e4e03b40028edf008201bc790849f0aaa450c03b8799002a0312037c6dd1e4e001476f804100de3c94276850505520272037c0f108361b7479380051dbe0104027806f1e521784284809d1d7213a473a8e8f00a612cc9cd406f81e2013c793800302023c142f3806f1cea03ee02980fa820303c4027841b0006055c07f8e750966555c23440ff800a3b7c02088b1016a13a406880db81b63bf2078cf270dba3c8c28380051dbe0104249809d09da3c9427480ed01e103f628380051dbe0104249809d09da3c9427480ed0bce16a442687d703ce20640da8efd01a23ca2078cf271e46124c28380f1083a024c36e80031f6e3cac07e8f290bc214d4425906910b611cc2c585870c66009c2a8851d0bd6116410294572ce205c207ec51b29b6074c0e040f1883a15ec28d964129b6175c0e08f2a81d7000c27b80e9800e4a8a072c4590431037e82d93a0809f12240018907009d021604280051dbe000c08581bf206e4e7c15987b70f961e5c9cc8f0481b71e2c3cb80051dbe063440e40cb859e0b6c78e8f1f018f03d487040bf82164e1c9ce406da67253bc894405d8aae000c29a96d10dbe3c741268f2c808b001476f81d30392073c7778f051dfa0624298403faaf242e41144039894a3caa010c03f14610016010918f1e4e00e40108f230926141c02280050bbe000c02e841d065e3c948e78ec301da040202ec5590aa23c8c2498507000a177c2c3885710b620c442595eb1e4a01b42e1805c80db) (ReplayFast.packedGroup 6 0xb1c1608f1f1e360a94200401f800a3b7c0058f270bca03dc0068f250a1e007c29980df1095007e0028edf0216002c79385e501ee06d416f81eb0faa416c9ce401780ee3b0c0058f270bca0034792850f036a13ac01f8e75013610bc07b852f109a1f5c0f381870fed004e0058f270bca03dc0068f250a1e001476f848900263c84024841309d614bc425882b2695004e00f8f23091201dc761800b1e4e17940da80051dbe000c2598e75002602f400b401f891201dc761800b1e4e179407b81b5001a3c940018415003e3c84474883720d21f5c42580352279007e0068f25082a002c79385e501ee143c275852f109641a44744017830e473a009c03b146241eca02400b801a3c9400585051e4d002e00582691cea01dc00f8ec28017002c79680171e3e06cc794800d1e4a022c0028edf0006004c73a803b01de28c401b878f057e1f5c28880450bce3c9a009c0051dbe3ca40058f2d0006005c78f8021007a00e415f8511039e3bf40c4810d03a63bbc0d98f2700ee179c1a28ec301863c840098f22807b3ca40338f2300c60b8a01ccf2900163cb429180171e3e06cc0068f250116001476f80030f421e9c3cb87f900723b0c046803d03123bf40e780e3059e408478e403d83660034792808b10ee1f4489e8f26807300148e28ede8017002c03b8ec2806f018401b400b801609a400f8e748017005c78f82c703660034792808b000a3b7c0058e7500c200ec0778037a03628c2005c00b1e42005c78f82c700263c8c0338f2703660034792808b000603dc2f396532256214401ac18700f6473a009c4b32659002e0068f25000a3b7c2aa801300c6002c7778039006a13ac7934035801a3c9420980051dbe012421c8829105a209c3d884c90266163c0c3818928da3bf2009c039002e3c7c009802181ee3c9a009c00d1e4a022c0d982c7004239d420980051dbe1554024906d0f42474c3d7882b20c61f4421c84e909de3b0c02691bb030e031c8948f1d00264a3c3cf8f1a8043018425380ef2036008200bcf29001a3c940028edf00063c9c03b80f70bce3b0c04689d91e5a005c73a803b007e12b45188eb91e421e243c986e300b21fa44288f1d00f64a3c09f8f1b1e2a081c3cf4017801a3c947948f2701ee179c03b8ec3003e005c791841500e2000c04689d91e5a00d405d8f2b2c7a1b7c834884b0b5100d603b8ec31e523c9c07b85e7003e005c7918067000602344ec8f2d001a3c940458f1d0796077200bc003011a276479681d5001a3c9428f801701c6294415982cd1e363c7434886e3109e0c644388f210d52106c259915a803f12249964017801a000c7d881d514a24b7a008c0dd1e4e39d407980610006040c78f81bd04fa022441a96e51e35003600280111d86007c0268035001a3c8427b84b30131003601b8187001a3bf400b8f29000a3b7c086855522521ecc42f8f27093e02ca01bc0111d86007c02680171e52003477e80051dbe000c05284f71e4e3c8424f85e10aaa161c2f08509093e013400180a509d2001476f810d10b2215c42d902b0f6a212c89495f10a5e062477780f91e0a0bcc78e403580223b0c00f804d000a3b7c0018f23006e029427484f71e4e00d47904037802e3ca479180051dbe003477e810d00223b0c0c3806d01d63c8200fc0171e52130401e8f26802f007c0088ec3000a3b7c27b8f210aaa0124793849f09d2005c0068efd021a00dc78a804122521ecc4178f2b0c2e10f2020c0051dbe3c5479085550ac63cac315874f0c2e37fc680802702ca3f4c6f4403780223b0c157800500223b0c00f84f70ac63c840028edf0aaa272a00fc51b000a3b7c0068efd021a00447618003003e3c8401b80a9014e4cac0c380231cea44a41a084df0f5602c42c79146806f001476f801f1e42146c0068efd00223b0c00180370046013402b84df29b639d478a858f0ce6129c4f98f0502ae0acc1468f1b040e0a1c3f69079008100de0088ec300064a6a00fc01101d63b0a00bc0111d86001476f8003006e005c2aa801e806f004476180051dbe000c024801f9e4213dc1d292a2802f0e140028edf001a3bf408680111d86000c00f8f05002e1f1483c87af006e04cc79081872d3100de0028edf001a3bf408680111d8644a40c380371cea0106abc8f26806f0e943be40178392000c0ab80170b1e0e140028edf001a3bf4086809302de05b406081b70372061c7778f1f13b20b341e68f2d1e3a3ed40fe8f271cea177c3718eb8802f0e1428d800d1dfa004476180051dbe000c9928f210092155400f8f0502ae005c6ee84e31e463c9c274803580fe3e9200fc10d03124e5c87640178ce6001476f80111d86146c9928f210aaa01241c2800d1dfa043415982951e36005c099916b0f55005e0088ec30006061c00b80a50046581a00bc0051dbe003477e81891e0a004476181870126135c00b8711064656e4026805704e9005e14a839f074a0b340ca877d04e900360088ec30006003479485a1039e005c0c394010302007c1d280a2802f3c9c0088ec3001a3ca428d85a1264a3c8424f80051dbe155402481cf0006024c07180351dde042c89487ab0f661fa4418882f2bde3c8c747960309d210e400b80370eee066c78285e7113100de33982b3070a0a541458f1a806b0044761800d1e520684af3400d9e4e004476184c1000a)))) (q (q (ReplayFast.packedGroup 6 0x1d61f283d5076e00247db8451287e115422687390e1e2b7c2ff862102ba08242bb85ab0baa176c0408feb1182207c434835105ba0fe46ab8d631b0214e46a440738a960f72038c02704d501be00489ec80db002401b406b962a37ec702406783b22a0453a86671505017e02f831c80c721d40ac406196ae02e45af405d801230a202cc71b29ad015e070820880ab001c4e14053804a1d12027c8bf009b3f6c4578bb102be1d12024c717117e08247ed94bc808b0c2c383864d117e184c5854041800e271a01fd6a903b500f6304825c807703d4185947d27fa2f5c7e88517036a4cfa01cccbb1c620f046b34037800e2cf201ad18f0019005e361873527de005a019c4330cd60cd2016c0090251008e1d683a10ff5008633686651501005601685f28027004c4df823528560824384874713dd004e4f380131f6e27ba009c741002a00cc4f48021006e008c4f880350d72004c4f6803b13be202c14889dc80430eac4df4015937e1d041d5804113e2005401089ed0076277c357803913d1008600a8041196627c200ac03d13da0054010403d808227c43a083ab007e00ec01e89df0026202ca074021808227c4010894d2d4a575a020c7df13da53c400ac65d002900fe4f2803d0e8200da01ec66729fa22b45c88ffd067627a201cc741007100ee4f7803b13d24c142178437231e278201dc9ef007627842c089e504aa00da01dc03b13c627bc3338895066900ee8ca89e50a5627bc333803b0d1e1b0c4f585f9027100ee39a871913b61da41db8ff1134e0ecc4df40398e3222ec5c889ee806f008c1a94035a16a009c4f5871713ca1dfc45687450dfa161417289dd0fa6202ca2485ab13be3e544f1403393de1c8c4844015802a27a200fca250661006eaec8032801756cc31240018be63edc00f801b0bd619ec37a8091011a024c2ab8ed504da0984137800102b2265413f8f5480030cfc7aa8e7f1d923ccc00084ad001500ce4a192e112d1007e9b9801b0dda17ac33d801f2302034c06a86da80371bd417b8037020a00cc20585ff2d52002431193c10dda006c2238191047a0ed40e381c3006900de2ff80332d5217bc37a800905ee188c9e086ed06020c0c22391df1f6e06444ec8695039e08f41da80358d020962019d6a90dea00cc90586b502f500ce37a80332d5200d4ae2817913762c2201ac24b2b4d00ce2ff91e30dea188c9f9928105e900b60fa81ef0232127407140178d8604644858735002d008e3f089ee8043008c80580210de61ae44f489ef0e46008c4f780252bad0086011900b004227ba011c271223a27ba010d50f13d21c8c0128745115a22cc412830113b6477c4f5802105ba0fe41ff83b711224c7c347888d13ce15d400940218e7223742e890951611005e0cb897500d50056302802d044218944f38079014227842c1812313b9004e4f089e51f6e501a008c03300460902006c0071729002e88b88b0800b001c495400380fa442a000cf271e56001476f80131cea00ec000800b1e0a0034792850501e612bc03a879310a2000c77781c50ada01742f08f288007004c73a8f2b095e001476f803b01e601d43c487b520f2155c000800b1e0a000c9cf9109037e3bf4794851f00221f2a009c003000203ec793800d1e4a001476f8f210092104c24f84eb0aaa10e4414882d104e217446386731e56009c2c440018002002c7828187002a069c761400180023c8c0058f05001a3c940028edf1e4e004c7d58e7513f600ec07982f880273c9c0058f0500020714791800d1e4a000c2ef8013028e3b0c07684ed05025a52009cf27001a3c94791850d1cea27ec0058f05001a3c940028edf007603cc01f80751e421e4c428852f09d213b441c8ec280033c8c0068f251dde000400980172bd5007e29187652b45005e2498f268027001476f810b001a3c9420a850d000620cc41b883f1f86132cb4d939d22125a2c339833f1e523bf478f808f13b24b7c131908d07361d8c09740019dde3c9c27480051dbe042c0068f251e461054033800b1e0a022c00184ed09d63b0c790805910724a8c41181871dfa06dc00980f91e3a0a941558f1b1e2a0004103913a802706dc0028edf02163c8c0058f05001a3c9400987b720b61f0c124816b0566164479481c9143a148c79682bb05823c741528f1a802706dc002939f1dbd002e03b8ec3002e3c84001800b09d203a2005c0771d86004c0058061265a39d2005c00b1e4e179407b800d1e4a143c0da808b000a3b7c00f912b030e062477e8f2701ee0034792800b0a1e06d404580051dbe00849a48eee8043000c03b8ec3002e3c8402c80a3074a46ca00fc0771d86005c7908059002602340058f270bca03dc0068f250a1e06d42d5800500060acc00f8eef006a00e401b8f2d05760b0478e8f1b00424ee436e81870a66546c0f34039802601dc7618f2300724cb44fd4039801a3c9420a906911d23c9a01bc41b2226148439d864101c615a415e87152b1a056c3de8323041e0c9a01ac0771d86005c7908059011a002c79385e501ee06d42d5800d1e4a001476f80030faa212c0f381eb1f5a061c0c482df01463bf478e82a50556046ca3682a1267a168a00fc0771d86005c790800b1e4e179407b81b51cc6007c78e803520b61f540f381eb030e4ee415f823e806b00149d08ede80430acc03b8ec30006) (q (ReplayFast.packedGroup 6 0x4654004805323be002c03c8037001a32e47148b111c4a04b4330937a80171d04005858100d5002e0058079027a223a005c0790465000e0058011000600b2005c9010bfe1cdcb54801b22a2002ca328adc803717fc39b96a90016188c56e83952191005e39b80170bfa00543619327032e482c9eb842300360a5c11780238476082200dc0150b3248dc00bd195002e003c0214017ad120056029815880230e9c8ca805300760044029801507660564b5485ff0412027c26e85030baa553200ac3b3002d00463a0801102b21facb4480150e8238fc03586610b0238a200bc741232a004402981590076005c02981592d5217fc004801b0e6e45dc8f185992c6649fc8f383210d9248cc88880730a05006e02981590e6e1b2c00d84d123cd006e029815907661d048ca80110076005e00a859900d616045d24015807612a2008c05304e1003e2c18148800b002459f4003800e003c008801500061b3c1ea93ed00365adc00283770fc655ac5908e1c8007000c2e59181080617ba001c00f0022000c00b844d010212fa00bc00f0022008c39b83a1002a000c06780750079000e007801107424b340118015075a1cdc0018017005600f63b8802706dd00ae28e8074802f1134919871103c613ea00ac00f00560e840078209001e08ac0078011002a28acb54854b0a0500560088a2b001e005c2ff873700121c54193825324662854a2e4011a32a014c007803d002208242fe80270012087c135801480231cdc0078009041208ac1d0823b00224b344d48715064e556c908403d8046003c10483a1008e1cdc00485ff013e0c8401582f080230e840078209043e0042014c8bb0095005606c806c8023002401f82e4801f0eb40298011121a00440079689017204f43a080672bad00460138011002a02e40c240158022315c36793ed0daa1ce41ea8a1f232a0ddc01e4011801e00441ea80290b9611fc2bd92bd002900a600883d50172002439a8027001e001c254880b0a7e016c0144011acee1cd43b4800f259a0c3c04094c4801f0eac030800f259a42d42e5825f0bdd003e38b8741002202e4028800f027a424a030c01101725252008c6cf004a01440218009002201ec0308423222213e203dc0510d9e0094243806180860ddc7a584931ea9004601280290022064c1bb84870a8901464b980510d86009c1d587410c9a0182028d0b512e602e403d83cf0086001c2cc805080f7010c39a897301721da43618051804e014203bd2110ec101d600482f109cd01b603680370b0a1b0443a8c0e80db1c5c01388bf115e012c1948744806b51f49fe851707820c2c41288030f0a0fe41fd8bb11fa203d40da803480d3001c5b6405f80be047ca668edd236a017c000801b02b2047c7db94cd1dba585c0348557131a266c4d189a1132a131c2938f7680d31cdc1238a97299a1af42ed80e303a2085a02fc5ff0c462434ae894650d6609942ff96a90e6e0a8c00d82792c120b4c1f4845b052e2b72029cf970097012c004853f0aba049c03a404b800e017c0128ffd00a61c8c0348a85004a09ac10f80530dfe315402f86fb1ffa4dcc53e804b0aaa2e82034c05f004a3ff40048b4880bf4654b00405b8422017c02d855e806b00d499f405d806a4e92022c009002500e600389d4806b001c46b4019800e011401a801916aa2e04392866b0e8a22b443d92f10e02002401c4019807600d400c8585169d006603c80b90c2200642c280430e0a2dac5c580a107822e0c32e87f2803316ac03c861100ba161400c81751715017630885850085011601a8065000e2dec2c28b8e8077019401d800d006a36240ac8611260a160c5c087051b4a089400c403b8b02161401a81590c221c1400c8b7d0b6a08946c840398e4a1c5c0228036806b056401a807700f616d401c8123007653c401a807700d201ec0ac85b50072048c01d87210e2e199c0c1868f202e0f04397403b880a00ec96b8e0c807710dc19a8667148900e603d8069006a229447c80b900ba32ec01c806d0e2e5ad43a888b9098a1e147c0803a80bb0d1c1e0863b0b02017203dc007231e2024217930513a101a605c8069000e463c404842f260a2dc2034c035017201a44008d6e80d302e4034807b0fbe355203dc0b900d2056409181ab1aa101a603483a700f101a603b80b9006a10dc98281590b0231ec6b38a1103ca048c23f8d6b0cce1fcca34806880ef019400389c880df199c037403581ae0564b448035001216d45a080770b022e6203bd52716b100d60328b8f174e4c142178437006900f61e88636805f238c020401b8eda1bb435c803c800b00247db802f23e6001454e801a807b3edc8f98009000a006e2ab8209043e006a017c03d005e18aa01ec03d005e463a03ac0250c92004a01ec02f1f6e002410f9431007a0b945a3403da87e00f41d3807506e650ca03ac02504d500f601e803fa5c202aa01ed2e1143500be03d8455088601d401e8603159e00ba01ec45508862adc39c8a5b02ba152c1b8857704ae176a017c02f007a08b439c845508862adc301871500ea00fc3dc9423101e1dba01ec02f007a11542218ab700ea01dc01f807d03f6170203ec7390526287a03dc03d00ea01dc01f8739019a287a01ec45508862adc23f85fd007a285a03bca970d7901d622a8443156e0f7c03a94550dee1ee4116803f2045) (ReplayFast.packedGroup 4 0x1c8402683c1104223340b383fa802f005c1d380530032000c005871700362d8c00f872112f2289a00fc00b0055006e1d680168033002c3134017808a002c001800926160cf4a61802513fd005614b87b880270ecc3368041074e0032008cbb1211e007a005c00b00a6035a005c00b00a602e2005c7170052005c0098611002a0064333801100162d7200cc01704ce575a00bd195002d004e3bf8013115a232c0258159003224bc8ca941f0bd62e442d58a85020e1d6a00ac01500a601bc1d882508017002c5ba4013874e0052007c02d0012004c139804100360564b54800f0042256c3fa8967022e4842016c2090035003e020801b0002003c00d805f0002002400d871700821614175801313fa1c84027401b801200b41058041003601e41d9802f0b062d4a017c065006619ac3928745116622ac7c08003171a10d49828b39006a2e4a016c20b008219ac0f0401b8036001c4e2402b800629f200dc01b01721d04020807713fe049c9bd8665004e00bc0648a7480370ea4009400b8e3a002a00bc053003100362ff82092466015c8bb822b01c9002e005800c802b014c03c4011976e199c5e1400d9fd61d44465803480171c643a888031fd6232c40387270bee4ed4a3e92cb0782567c7f7838f021e1a9c352805c800700540088003002e))) (q (ReplayFast.packedGroup 3 0x50d45474003802e00540118b270cda01045368001000605cc00940158fc2003600b800d00a60052008c04504e600c2006c0170012160c020917700060004104821f164e110cb5485ff00460034022822f150a2a2c330826a801b002400b8001008a000c0298031043e004400c8c731d9e160c01386610082349c3ac800c8033005c0298031043e4b2402240158062087c03880448023005c0008003178500260018ba1002a01a41d08045002e1f8400a8069075a002400e8031043e225c00840158fc2005c00c801716a6005410f8208802b012c45687ff002e17fc01196a9008a423c19683090dee005402a4019808a) (q (ReplayFast.packedGroup 2 0x40018053001d000e00380030012002c00240098002000c00583a70e2e22fc0298fdb275e527a001d6170003001c00b8001067e011445480308003000c0128001121d000e0298011002d000600694f1002e00240228003002600940008a048027087410f80588007005c00480450006087410f80250092) (ReplayFast.packedGroup 0 0x7db80390006014c0008063001d000e38b8029026e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35143 : (runProg 6 (evenMask 217) (s35143,get4 s35143 0) p35143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h104 h107 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s35143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R (R Z4808 u12 12) u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u94 Z1634 94),Z5349,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2541 121),Z5778,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z186 84),Z3783,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1023,(R (R Z4895 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u107 Z1802 107),Z5440,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2761,(R Z6847 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4044 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1226 84),Z5015,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5545,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R (R Z7357 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z649,Z4464,Z649,Z649⟩,⟨(R u84 Z1438 84),(R Z5251 u22 22),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2254 44),Z5648,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,(R (R Z4828 u12 12) u76 76),Z873,Z873⟩,⟨(R u65 Z1695 65),Z5372,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z5833,Z2596,Z2596⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨Z1075,(R Z4935 u22 22),Z1075,Z1075⟩,⟨Z1830,Z5463,Z1830,Z1830⟩,⟨Z2839,Z6892,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z430 65),(R Z4227 u22 22),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5045,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2022 71),Z5576,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),(R Z7589 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u94 Z686 94),Z4668,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5276 u22 22),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2336,Z5686,Z2336,Z2336⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,(R (R Z4848 u12 12) u76 76),Z915,Z915⟩,⟨Z1740,Z5399,Z1740,Z1740⟩,⟨Z2651,Z5856,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),Z3877,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z4955,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,⟨Z2860,Z6940,Z2860,Z2860⟩⟩,⟨⟨(R Z487 u76 76),Z4293,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1352,(R Z5203 u22 22),Z1352,Z1352⟩,⟨(R u121 Z2115 121),Z5597,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,(R (R Z7739 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4769 u12 12) u22 22) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1560,(R Z5310 u22 22),Z1560,Z1560⟩,⟨(R Z2427 u43 43),Z5702,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R (R Z4878 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,Z5419,Z1760,Z1760⟩,⟨Z2671,Z6313,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3992 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1202,Z4979,Z1202,Z1202⟩,⟨Z1920,Z5514,Z1920,Z1920⟩,⟨Z2885,(R Z7108 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z540 u76 76),Z4372,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1385,(R Z5221 u22 22),Z1385,Z1385⟩,⟨(R (R Z2187 u110 110) u122 122),Z5629,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3255,Z7775,Z3255,Z3255⟩⟩,⟨⟨Z774,(R (R Z4789 u12 12) u76 76),Z774,Z774⟩,⟨Z1594,Z5328,Z1594,Z1594⟩,⟨(R u44 Z2459 44),Z5746,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4812 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,Z5353,Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z5784,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3800,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1047 u22 22),(R (R Z4901 u12 12) u76 76),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6861 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4061,Z387,Z387⟩,⟨Z1235,Z5020,Z1235,Z1235⟩,⟨(R u7 Z1986 7),Z5550,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),(R Z7444 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z653,Z4486,Z653,Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5256 u22 22),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 (R (R Z2266 u12 12) u43 43) 44),Z5656,(R u44 (R (R Z2266 u12 12) u43 43) 44),(R u44 (R (R Z2266 u12 12) u43 43) 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R (R Z4833 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),Z5377,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z5840,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z297,Z3854,Z297,Z297⟩,⟨(R u94 Z1110 94),Z4940,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1834,Z5468,Z1834,Z1834⟩,⟨Z2848,(R Z6896 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z446,(R Z4244 u22 22),Z446,Z446⟩,⟨Z1288,Z5050,Z1288,Z1288⟩,⟨Z2042,Z5582,Z2042,Z2042⟩,⟨(R u57 Z3031 57),(R Z7594 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4737 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5294 u22 22),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5690,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R (R Z4854 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z5405,Z1746,Z1746⟩,⟨Z2657,Z5861,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z4961,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1893,Z5496,Z1893,Z1893⟩,⟨Z2865,(R (R Z6999 u28 28) u116 116),Z2865,Z2865⟩⟩,⟨⟨Z491,Z4303,Z491,Z491⟩,⟨(R Z1364 u28 28),(R Z5207 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5606,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7749 u28 28) u104 104),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4773 u12 12) u22 22) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1571,Z5314,Z1571,Z1571⟩,⟨(R u107 Z2432 107),Z5707,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z4883 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1764,Z5424,Z1764,Z1764⟩,⟨Z2678,Z6713,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4002 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u20 20),Z4988,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1924,Z5519,Z1924,Z1924⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7132 u28 28) u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z620,Z4404,Z620,Z620⟩,⟨Z1389,(R Z5234 u22 22),Z1389,Z1389⟩,⟨(R u107 Z2230 107),Z5634,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7785 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z782,(R (R Z4794 u12 12) u76 76),Z782,Z782⟩,⟨Z1600,Z5335,Z1600,Z1600⟩,⟨(R (R Z2478 u46 46) u64 64),Z5762,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),(R (R Z4819 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z5360,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z5817,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3806,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R Z4923 u22 22),Z1058,Z1058⟩,⟨Z1822,Z5451,Z1822,Z1822⟩,⟨Z2826,Z6884,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z398 1),Z4114,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5036,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1993 7),Z5567,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),(R Z7456 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4541,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),(R Z5264 u22 22),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2310,Z5667,Z2310,Z2310⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R (R Z4838 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,Z5390,Z1723,Z1723⟩,⟨Z2619,Z5846,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z304 7),Z3861,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),Z4946,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z1838 44),Z5472,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2852,(R Z6907 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R Z461 u12 12),Z4265,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5055,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2053,Z5587,Z2053,Z2053⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7649 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4744 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5299 u22 22),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2405,Z5694,Z2405,Z2405⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R (R Z4861 u12 12) u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1752,Z5410,Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z5866,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z4965,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1898,Z5502,Z1898,Z1898⟩,⟨Z2872,Z7062,Z2872,Z2872⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4307,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1372,(R Z5211 u22 22),Z1372,Z1372⟩,⟨Z2136,Z5612,Z2136,Z2136⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7757 u28 28) u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4779 u12 12) u22 22) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,Z5320,Z1584,Z1584⟩,⟨Z2437,Z5716,Z2437,Z2437⟩,Z3469⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u84 Z1010 84),(R (R Z4887 u12 12) u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1789 u43 43),Z5429,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2691 u20 20),(R Z6783 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4020 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),Z4996,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z7251 u28 28),(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z629,Z4416,Z629,Z629⟩,⟨Z1393,(R Z5242 u22 22),Z1393,Z1393⟩,⟨(R u107 Z2235 107),Z5638,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3317,(R Z7796 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z798,(R (R Z4798 u12 12) u76 76),Z798,Z798⟩,⟨Z1604,Z5340,Z1604,Z1604⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),Z5769,(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3610,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R (R Z4823 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1678 1),Z5366,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2581 u54 54),Z5823,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z269,Z3824,Z269,Z269⟩,⟨Z1070,(R Z4930 u22 22),Z1070,Z1070⟩,⟨(R u44 Z1826 44),Z5457,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2832,Z6888,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z422 65),(R Z4205 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5040,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2016 71),Z5571,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7529 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z679,Z4624,Z679,Z679⟩,⟨Z1485,(R Z5272 u22 22),Z1485,Z1485⟩,⟨(R (R Z2319 u46 46) u61 61),Z5680,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z905 84),(R (R Z4843 u12 12) u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,Z5395,Z1734,Z1734⟩,⟨Z2630,Z5852,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z309 7),Z3873,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z4951,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5488,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2856,Z6926,Z2856,Z2856⟩⟩,⟨⟨Z476,Z4284,Z476,Z476⟩,⟨(R u94 Z1326 94),(R Z5197 u22 22),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u57 Z2089 57),Z5592,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3057 121),(R Z7733 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4748 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,(R Z5304 u22 22),Z1554,Z1554⟩,⟨(R Z2422 u43 43),Z5698,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R (R Z4865 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1756,Z5415,Z1756,Z1756⟩,⟨Z2665,Z5871,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z3984 u12 12) u22 22) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z4974,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1905,Z5507,Z1905,Z1905⟩,⟨Z2876,Z7073,Z2876,Z2876⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨Z1378,(R Z5217 u22 22),Z1378,Z1378⟩,⟨Z2171,Z5616,Z2171,Z2171⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7768 u28 28) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z758,(R (R Z4785 u12 12) u76 76),Z758,Z758⟩,⟨Z1589,Z5324,Z1589,Z1589⟩,⟨(R u107 Z2444 107),Z5740,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3475⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3775,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4891 u12 12) u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1794,Z5433,Z1794,Z1794⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6839 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4031 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5002,Z1222,Z1222⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5536,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2937 57),Z7298,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z641,Z4448,Z641,Z641⟩,⟨Z1427,(R Z5246 u22 22),Z1427,Z1427⟩,⟨(R (R u107 Z2239 107) u108 108),Z5642,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3322⟩,⟨⟨(R Z806 u76 76),(R (R Z4802 u12 12) u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5345,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z5773,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z4809 u12 12) u76 76),Z811,Z811⟩,⟨(R u94 Z1635 94),Z5350,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2542 121),Z5780,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3784,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1041,(R (R Z4896 u12 12) u76 76),Z1041,Z1041⟩,⟨(R u107 Z1805 107),Z5441,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2764,Z6848,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4046 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),Z5016,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1977,Z5546,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z7397 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z650,Z4468,Z650,Z650⟩,⟨(R Z1443 u76 76),(R Z5253 u22 22),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u44 Z2256 44),Z5650,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R Z4830 u12 12) u76 76),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u65 Z1698 65),Z5374,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5837,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨Z1103,(R Z4936 u22 22),Z1103,Z1103⟩,⟨Z1831,Z5465,Z1831,Z1831⟩,⟨Z2840,Z6893,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z431 65),(R Z4236 u22 22),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5046,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2023 71),Z5578,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z7590 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z689,Z4716,Z689,Z689⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5285 u22 22),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5687,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R (R Z4849 u12 12) u76 76),Z917,Z917⟩,⟨Z1741,Z5401,Z1741,Z1741⟩,⟨Z2652,Z5857,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3878,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1146 7),Z4956,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1873,Z5493,Z1873,Z1873⟩,⟨Z2862,(R Z6961 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R Z488 u76 76),Z4296,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,(R Z5204 u22 22),Z1358,Z1358⟩,⟨(R u121 Z2117 121),Z5598,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u44 Z3079 44),(R Z7740 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4770 u12 12) u22 22) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1562,(R Z5311 u22 22),Z1562,Z1562⟩,⟨(R u107 Z2428 107),Z5703,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z4880 u12 12) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1761,Z5420,Z1761,Z1761⟩,⟨Z2672,(R Z6409 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3996 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4981,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z1921,Z5515,Z1921,Z1921⟩,⟨Z2888,(R Z7118 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨Z1386,(R Z5222 u22 22),Z1386,Z1386⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5630,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3256,(R Z7777 u104 104),Z3256,Z3256⟩⟩,⟨⟨Z778,(R (R Z4791 u12 12) u76 76),Z778,Z778⟩,⟨Z1595,Z5330,Z1595,Z1595⟩,⟨(R u44 Z2461 44),Z5750,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z4813 u12 12) u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u94 Z1646 94),Z5356,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2550 121),Z5786,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3801,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R (R Z4902 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1819,Z5447,Z1819,Z1819⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6864 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5030,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),Z5561,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R (R Z7448 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z654,Z4506,Z654,Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5257 u22 22),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 (R (R Z2267 u12 12) u43 43) 44),Z5661,(R u44 (R (R Z2267 u12 12) u43 43) 44),(R u44 (R (R Z2267 u12 12) u43 43) 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R (R Z4835 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),Z5378,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5841,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z298,Z3858,Z298,Z298⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨(R u44 Z1835 44),Z5469,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2849,Z6898,Z2849,Z2849⟩⟩,⟨⟨Z450,(R Z4248 u22 22),Z450,Z450⟩,⟨Z1296,Z5052,Z1296,Z1296⟩,⟨Z2044,Z5584,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R (R Z7595 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4738 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z5296 u22 22),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨Z2401,Z5691,Z2401,Z2401⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R (R Z4856 u12 12) u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1749,Z5406,Z1749,Z1749⟩,⟨Z2658,Z5862,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z4962,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1894,Z5497,Z1894,Z1894⟩,⟨Z2866,Z7056,Z2866,Z2866⟩⟩,⟨⟨(R Z492 u76 76),Z4304,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1368,(R Z5208 u22 22),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5609,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z7752 u28 28) u116 116),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4774 u12 12) u22 22) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1579,Z5315,Z1579,Z1579⟩,⟨(R u107 Z2433 107),Z5712,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3451⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z4884 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨Z2680,(R Z6721 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4004 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1208 u20 20) u22 22),Z4989,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z1925,Z5522,Z1925,Z1925⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7136 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z621,Z4409,Z621,Z621⟩,⟨Z1390,(R Z5235 u22 22),Z1390,Z1390⟩,⟨(R u107 Z2232 107),Z5635,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7788 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4795 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1601,Z5337,Z1601,Z1601⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z5766,(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R (R Z4820 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z5361,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2564,Z5818,Z2564,Z2564⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3818,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z4924 u22 22),Z1060,Z1060⟩,⟨(R u44 Z1823 44),Z5452,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2827,Z6885,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z415 65),Z4116,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5037,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),Z5568,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7458,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4543,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),(R Z5267 u22 22),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2313,Z5668,Z2313,Z2313⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z902 84),(R (R Z4839 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,Z5391,Z1724,Z1724⟩,⟨Z2620,Z5848,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z305 7),Z3864,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,Z4947,Z1129,Z1129⟩,⟨Z1848,Z5481,Z1848,Z1848⟩,⟨Z2853,Z6920,Z2853,Z2853⟩⟩,⟨⟨(R Z462 u12 12),Z4266,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1317,Z5056,Z1317,Z1317⟩,⟨Z2054,Z5588,Z2054,Z2054⟩,⟨(R u121 Z3048 121),(R (R Z7650 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4745 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5300 u22 22),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2411,Z5695,Z2411,Z2411⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R (R Z4862 u12 12) u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1753,Z5411,Z1753,Z1753⟩,⟨(R Z2662 u116 116),Z5867,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z3974 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1169 71),Z4966,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1900,Z5504,Z1900,Z1900⟩,⟨Z2873,Z7067,Z2873,Z2873⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4308,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1373,(R Z5212 u22 22),Z1373,Z1373⟩,⟨(R u44 Z2140 44),Z5613,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3211,(R (R Z7760 u28 28) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4781 u12 12) u22 22) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,Z5321,Z1585,Z1585⟩,⟨(R u107 Z2438 107),Z5725,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3757,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1013 84),(R (R Z4888 u12 12) u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1790 u43 43),Z5430,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2719,(R Z6796 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4022 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1219 84),Z4997,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5529,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z7252 u28 28) u104 104),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z632,Z4420,Z632,Z632⟩,⟨Z1421,(R Z5243 u22 22),Z1421,Z1421⟩,⟨(R (R u107 Z2236 107) u108 108),Z5639,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3318,(R Z7801 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z799,(R (R Z4799 u12 12) u76 76),Z799,Z799⟩,⟨Z1605,Z5341,Z1605,Z1605⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),Z5770,(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R (R Z4824 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5368,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2582 u54 54),Z5829,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R Z270 u22 22),Z3825,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1072,(R Z4931 u22 22),Z1072,Z1072⟩,⟨(R u44 Z1827 44),Z5459,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2834,Z6889,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z424 65),(R Z4208 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5041,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2018 71),Z5572,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨Z1487,(R Z5273 u22 22),Z1487,Z1487⟩,⟨(R (R Z2320 u46 46) u61 61),Z5681,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z906 84),(R (R Z4844 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,Z5396,Z1735,Z1735⟩,⟨Z2632,Z5853,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z310 7),Z3874,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z4952,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5489,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2857,Z6934,Z2857,Z2857⟩⟩,⟨⟨Z484,Z4285,Z484,Z484⟩,⟨(R u94 Z1331 94),(R Z5198 u22 22),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u57 Z2100 57),Z5593,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7734 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4749 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1556,(R Z5305 u22 22),Z1556,Z1556⟩,⟨(R Z2423 u43 43),Z5699,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R (R Z4866 u12 12) u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1757,Z5416,Z1757,Z1757⟩,⟨Z2667,Z5872,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3986 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1175 71),Z4976,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1911,Z5508,Z1911,Z1911⟩,⟨Z2877,Z7076,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z532 107),Z4322,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1379,(R Z5218 u22 22),Z1379,Z1379⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5625,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7769,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z761,(R (R Z4786 u12 12) u76 76),Z761,Z761⟩,⟨Z1590,Z5325,Z1590,Z1590⟩,⟨(R u107 Z2446 107),Z5741,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3489⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3776,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4892 u12 12) u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u107 Z1796 107),Z5436,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6843 u28 28) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4036 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,Z5008,Z1223,Z1223⟩,⟨(R (R Z1973 u104 104) u118 118),Z5539,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2939 57),Z7301,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z644,Z4452,Z644,Z644⟩,⟨(R u84 Z1429 84),(R Z5247 u22 22),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5644,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3323⟩,⟨⟨(R Z807 u76 76),(R (R Z4803 u12 12) u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5346,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z5774,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R (R Z4810 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z5351,Z1637,Z1637⟩,⟨(R u121 Z2544 121),Z5781,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u22 22),(R (R Z4897 u12 12) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u107 Z1808 107),Z5442,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6849,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4048 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,Z5018,Z1228,Z1228⟩,⟨(R u7 Z1981 7),Z5548,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z7413 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,Z4474,Z651,Z651⟩,⟨Z1447,(R Z5254 u22 22),Z1447,Z1447⟩,⟨(R u44 Z2259 44),Z5651,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4831 u12 12) u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u65 Z1700 65),Z5375,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5838,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨Z1105,Z4937,Z1105,Z1105⟩,⟨(R u44 Z1832 44),Z5466,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2842,Z6894,Z2842,Z2842⟩⟩,⟨⟨Z436,(R Z4241 u22 22),Z436,Z436⟩,⟨(R u121 Z1280 121),Z5048,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,Z5579,Z2038,Z2038⟩,⟨(R u57 Z3022 57),(R Z7591 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u94 Z690 94),(R (R (R Z4734 u12 12) u22 22) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5292 u22 22),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5688,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R Z4852 u12 12) u76 76),Z935,Z935⟩,⟨Z1743,Z5402,Z1743,Z1743⟩,⟨Z2655,Z5858,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z3879,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1148 7),Z4958,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1876,Z5494,Z1876,Z1876⟩,⟨Z2863,(R Z6972 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z489 u76 76),Z4300,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1359,(R Z5205 u22 22),Z1359,Z1359⟩,⟨(R u121 Z2119 121),Z5603,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7743 u28 28) u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4771 u12 12) u22 22) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1563,(R Z5312 u22 22),Z1563,Z1563⟩,⟨Z2430,Z5705,Z2430,Z2430⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z4881 u12 12) u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1762,Z5421,Z1762,Z1762⟩,⟨Z2674,(R Z6533 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z334,(R (R Z3997 u12 12) u76 76),Z334,Z334⟩,⟨(R (R Z1205 u20 20) u22 22),Z4984,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z1922,Z5516,Z1922,Z1922⟩,⟨Z2897,(R Z7128 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z609,Z4384,Z609,Z609⟩,⟨Z1387,(R Z5223 u22 22),Z1387,Z1387⟩,⟨(R u107 Z2226 107),Z5632,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3257,(R Z7780 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4792 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1597,Z5332,Z1597,Z1597⟩,⟨Z2463,Z5751,Z2463,Z2463⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R (R Z4814 u12 12) u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1657 u128 128),Z5357,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 Z2551 121),Z5787,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3803,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1053,(R (R Z4903 u12 12) u76 76),Z1053,Z1053⟩,⟨(R u44 Z1820 44),Z5448,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2771 u125 125),(R Z6867 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4072,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),Z5031,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),Z5564,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7450 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4508,Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5258 u22 22),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5662,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z4836 u12 12) u76 76),Z897,Z897⟩,⟨Z1706,Z5380,Z1706,Z1706⟩,⟨Z2613,Z5844,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z302 7),Z3859,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u94 Z1116 94),Z4942,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u44 Z1836 44),Z5470,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2850,(R Z6899 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z459,Z4262,Z459,Z459⟩,⟨(R (R Z1310 u28 28) u30 30),Z5053,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2047,Z5585,Z2047,Z2047⟩,⟨(R u121 Z3045 121),(R Z7596 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z705,(R (R Z4739 u12 12) u76 76),Z705,Z705⟩,⟨(R u126 (R u94 Z1542 94) 126),(R Z5297 u22 22),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2403,Z5692,Z2403,Z2403⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R (R Z4857 u12 12) u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1750,Z5407,Z1750,Z1750⟩,⟨Z2659,Z5864,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z4963,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1895,Z5498,Z1895,Z1895⟩,⟨Z2868,(R Z7058 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z493,Z4305,Z493,Z493⟩,⟨Z1369,(R Z5209 u22 22),Z1369,Z1369⟩,⟨(R u121 Z2126 121),Z5610,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7753 u28 28),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4777 u12 12) u22 22) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1581,Z5317,Z1581,Z1581⟩,⟨(R u107 Z2434 107),Z5714,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4885 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1787 u43 43),Z5426,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2683,(R Z6738 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4010 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1212,Z4990,Z1212,Z1212⟩,⟨Z1928,Z5525,Z1928,Z1928⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7158 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z624,Z4411,Z624,Z624⟩,⟨Z1391,(R Z5237 u22 22),Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z5636,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7789 u104 104) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z788,(R (R Z4796 u12 12) u76 76),Z788,Z788⟩,⟨Z1602,Z5338,Z1602,Z1602⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5767,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z4821 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),Z5362,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2570,Z5819,Z2570,Z2570⟩⟩,⟨⟨Z247,Z3822,Z247,Z247⟩,⟨Z1064,(R Z4925 u22 22),Z1064,Z1064⟩,⟨Z1824,Z5453,Z1824,Z1824⟩,⟨Z2828,Z6886,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R Z4192 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),Z5038,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),Z5569,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7491 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4548,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1478 94),(R Z5270 u22 22),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5669,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z903 84),(R (R Z4841 u12 12) u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,Z5392,Z1726,Z1726⟩,⟨Z2621,Z5850,Z2621,Z2621⟩⟩,⟨⟨(R u7 Z306 7),Z3866,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),Z4949,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5483,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2854,(R Z6922 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R Z464 u12 12),Z4267,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u94 Z1319 94),(R Z5193 u22 22),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2055,Z5590,Z2055,Z2055⟩,⟨(R u121 Z3055 121),(R Z7658 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4746 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1547 94),(R Z5301 u22 22),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2415,Z5696,Z2415,Z2415⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),(R (R Z4863 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1754,Z5413,Z1754,Z1754⟩,⟨(R Z2663 u116 116),Z5868,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z3976 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z4967,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1902,Z5505,Z1902,Z1902⟩,⟨Z2874,Z7070,Z2874,Z2874⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4313,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1375,(R Z5215 u22 22),Z1375,Z1375⟩,⟨(R u44 Z2151 44),Z5614,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3231,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4782 u12 12) u22 22) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1586,Z5322,Z1586,Z1586⟩,⟨(R u107 Z2439 107),Z5736,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3471⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3759,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1017 84),(R (R Z4889 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u43 43),Z5431,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2735,(R Z6808 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4024 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1220 84),Z4999,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5530,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7295,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z635,Z4422,Z635,Z635⟩,⟨(R u84 Z1422 84),(R Z5244 u22 22),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5640,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3319,(R (R Z7825 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z804,(R (R Z4800 u12 12) u76 76),Z804,Z804⟩,⟨Z1606,Z5342,Z1606,Z1606⟩,⟨Z2507,Z5771,Z2507,Z2507⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z859,(R (R Z4825 u12 12) u76 76),Z859,Z859⟩,⟨(R u65 Z1692 65),Z5370,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u54 54),Z5830,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R Z271 u22 22),Z3827,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1073,(R Z4933 u22 22),Z1073,Z1073⟩,⟨Z1828,Z5461,Z1828,Z1828⟩,⟨Z2836,Z6890,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R Z4216 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),Z5042,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2019 71),Z5574,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7578 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z683,Z4653,Z683,Z683⟩,⟨Z1490,(R Z5274 u22 22),Z1490,Z1490⟩,⟨Z2332,Z5682,Z2332,Z2332⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,(R (R Z4846 u12 12) u76 76),Z909,Z909⟩,⟨Z1738,Z5397,Z1738,Z1738⟩,⟨Z2634,Z5854,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z312 7),Z3875,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1141 7),Z4953,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5490,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2858,(R Z6936 u28 28),Z2858,Z2858⟩⟩,⟨⟨Z485,Z4287,Z485,Z485⟩,⟨(R Z1338 u122 122),(R Z5201 u22 22),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2102 57),Z5595,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),(R Z7735 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4750 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1557,(R Z5306 u22 22),Z1557,Z1557⟩,⟨Z2425,Z5700,Z2425,Z2425⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R (R Z4867 u12 12) u76 76),Z958,Z958⟩,⟨Z1758,Z5417,Z1758,Z1758⟩,⟨Z2668,Z6029,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3988 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z4977,Z1182,Z1182⟩,⟨Z1914,Z5509,Z1914,Z1914⟩,⟨Z2878,Z7081,Z2878,Z2878⟩⟩,⟨⟨(R u107 Z535 107),Z4332,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1381,(R Z5219 u22 22),Z1381,Z1381⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5626,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7771 u104 104),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z768,(R (R Z4787 u12 12) u76 76),Z768,Z768⟩,⟨Z1591,Z5326,Z1591,Z1591⟩,⟨Z2451,Z5744,Z2451,Z2451⟩,Z3498⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3778,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4893 u12 12) u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1797,Z5437,Z1797,Z1797⟩,⟨Z2757,(R Z6845 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4040 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5009,Z1224,Z1224⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5540,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z7322 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z646,Z4456,Z646,Z646⟩,⟨(R u84 Z1431 84),(R Z5248 u22 22),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2241 107),Z5645,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩,⟨⟨Z808,(R (R Z4806 u12 12) u76 76),Z808,Z808⟩,⟨(R (R Z1630 u30 30) u64 64),Z5347,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z5776,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3574,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R (R Z4811 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,Z5352,Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z5782,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3799,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u22 22),(R (R Z4898 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1814,Z5443,Z1814,Z1814⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6851 u104 104),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z386 u104 104),Z4060,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1232,Z5019,Z1232,Z1232⟩,⟨(R u7 Z1984 7),Z5549,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7418 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z652,Z4485,Z652,Z652⟩,⟨Z1461,(R Z5255 u22 22),Z1461,Z1461⟩,⟨(R u44 (R (R Z2264 u12 12) u43 43) 44),Z5652,(R u44 (R (R Z2264 u12 12) u43 43) 44),(R u44 (R (R Z2264 u12 12) u43 43) 44)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R (R Z4832 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),Z5376,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5839,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z296,Z3837,Z296,Z296⟩,⟨(R u94 Z1107 94),Z4939,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u44 Z1833 44),Z5467,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2843,Z6895,Z2843,Z2843⟩⟩,⟨⟨Z440,(R Z4243 u22 22),Z440,Z440⟩,⟨Z1282,Z5049,Z1282,Z1282⟩,⟨Z2041,Z5580,Z2041,Z2041⟩,⟨(R u57 Z3029 57),(R (R Z7592 u28 28) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4735 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5293 u22 22),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5689,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R (R Z4853 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,Z5403,Z1744,Z1744⟩,⟨Z2656,Z5860,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3880,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1149 7),Z4960,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1879,Z5495,Z1879,Z1879⟩,⟨Z2864,(R (R Z6996 u28 28) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R Z490 u76 76),Z4301,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1363 u28 28),(R Z5206 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5605,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R Z7746 u28 28) u116 116),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4772 u12 12) u22 22) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1566,Z5313,Z1566,Z1566⟩,⟨Z2431,Z5706,Z2431,Z2431⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z4882 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1763,Z5423,Z1763,Z1763⟩,⟨Z2677,Z6597,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z3998 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u22 22),Z4986,(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨Z1923,Z5518,Z1923,Z1923⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7131 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z615,Z4396,Z615,Z615⟩,⟨Z1388,(R Z5232 u22 22),Z1388,Z1388⟩,⟨(R u107 Z2228 107),Z5633,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7781,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4793 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1598,Z5333,Z1598,Z1598⟩,⟨(R u44 Z2472 44),Z5752,(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R (R Z4816 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5358,Z1659,Z1659⟩,⟨Z2556,Z5788,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3805,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z4922 u22 22),Z1056,Z1056⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨Z2825,(R (R Z6876 u104 104) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),Z4099,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1244 57),Z5032,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1992 7),Z5566,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,Z4510,Z663,Z663⟩,⟨(R u94 Z1474 94),(R Z5261 u22 22),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2295,Z5666,Z2295,Z2295⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R (R Z4837 u12 12) u76 76),Z899,Z899⟩,⟨Z1712,Z5381,Z1712,Z1712⟩,⟨Z2616,Z5845,Z2616,Z2616⟩⟩,⟨⟨(R u7 Z303 7),Z3860,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u94 Z1119 94),Z4945,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1837,Z5471,Z1837,Z1837⟩,⟨Z2851,Z6900,Z2851,Z2851⟩⟩,⟨⟨Z460,Z4264,Z460,Z460⟩,⟨(R (R Z1311 u28 28) u30 30),Z5054,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2052,Z5586,Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R (R Z7647 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4741 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5298 u22 22),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2404,Z5693,Z2404,Z2404⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R (R Z4860 u12 12) u76 76),Z943,Z943⟩,⟨Z1751,Z5409,Z1751,Z1751⟩,⟨(R Z2660 u116 116),Z5865,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z4964,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1897,Z5500,Z1897,Z1897⟩,⟨Z2869,Z7059,Z2869,Z2869⟩⟩,⟨⟨(R Z514 u12 12),Z4306,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1370,(R Z5210 u22 22),Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z5611,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R Z7754 u28 28) u104 104),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4778 u12 12) u22 22) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1583,Z5319,Z1583,Z1583⟩,⟨Z2435,Z5715,Z2435,Z2435⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z4886 u12 12) u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1788,Z5428,Z1788,Z1788⟩,⟨(R Z2689 u20 20),(R Z6754 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4012 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1213 84),Z4995,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1931,Z5526,Z1931,Z1931⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7217 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z625,Z4413,Z625,Z625⟩,⟨Z1392,(R Z5241 u22 22),Z1392,Z1392⟩,⟨(R u107 Z2234 107),Z5637,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3263 u125 125),(R Z7790 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z794,(R (R Z4797 u12 12) u76 76),Z794,Z794⟩,⟨Z1603,Z5339,Z1603,Z1603⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5768,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),(R (R Z4822 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z5363,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2576,Z5820,Z2576,Z2576⟩⟩,⟨⟨(R Z268 u22 22),Z3823,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1067,(R Z4927 u22 22),Z1067,Z1067⟩,⟨Z1825,Z5454,Z1825,Z1825⟩,⟨Z2830,Z6887,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z421 65),(R Z4196 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),Z5039,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z5570,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7526 u28 28) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4579,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1479 94),(R Z5271 u22 22),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5671,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3373⟩⟩,⟨⟨⟨Z35,Z3647,Z35,Z35⟩,⟨(R u84 Z904 84),(R (R Z4842 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,Z5394,Z1729,Z1729⟩,⟨Z2623,Z5851,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z308 7),Z3868,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z4950,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5486,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2855,Z6923,Z2855,Z2855⟩⟩,⟨⟨Z473,Z4272,Z473,Z473⟩,⟨(R u94 Z1320 94),(R Z5196 u22 22),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2083,Z5591,Z2083,Z2083⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7692 u28 28) u104 104),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4747 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R Z5302 u22 22),Z1553,Z1553⟩,⟨Z2417,Z5697,Z2417,Z2417⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R (R Z4864 u12 12) u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1755,Z5414,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z5869,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z3983 u12 12) u22 22) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1172 71),Z4972,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1903,Z5506,Z1903,Z1903⟩,⟨Z2875,(R Z7072 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R Z519 u43 43),Z4315,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1376,(R Z5216 u22 22),Z1376,Z1376⟩,⟨(R Z2161 u46 46),Z5615,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7762 u28 28) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z754,(R (R (R Z4783 u12 12) u22 22) u76 76),Z754,Z754⟩,⟨Z1588,Z5323,Z1588,Z1588⟩,⟨(R u107 Z2440 107),Z5738,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3472⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4890 u12 12) u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u107 Z1793 107),Z5432,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6819 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4028 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1221 84),Z5001,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1957,Z5531,Z1957,Z1957⟩,⟨(R u57 Z2936 57),(R Z7297 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z638,Z4440,Z638,Z638⟩,⟨(R u84 Z1425 84),(R Z5245 u22 22),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5641,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3321,(R (R Z7835 u104 104) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4801 u12 12) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1614,Z5344,Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z5772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R Z4826 u12 12) u76 76),Z864,Z864⟩,⟨(R u65 Z1694 65),Z5371,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2586 u54 54),Z5831,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z286,Z3828,Z286,Z286⟩,⟨Z1074,(R Z4934 u22 22),Z1074,Z1074⟩,⟨(R u44 Z1829 44),Z5462,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2838,(R Z6891 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z428 65),(R Z4225 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5044,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),Z5575,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z7588 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u94 Z684 94),Z4667,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R Z1499 u125 125),(R Z5275 u22 22),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z5684,Z2334,Z2334⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,(R (R Z4847 u12 12) u76 76),Z910,Z910⟩,⟨Z1739,Z5398,Z1739,Z1739⟩,⟨Z2637,Z5855,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z314 7),Z3876,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1143 7),Z4954,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5491,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2859,Z6937,Z2859,Z2859⟩⟩,⟨⟨Z486,Z4292,Z486,Z486⟩,⟨Z1341,(R Z5202 u22 22),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5596,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7736 u28 28) u104 104),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4768 u12 12) u22 22) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1558,(R Z5309 u22 22),Z1558,Z1558⟩,⟨(R Z2426 u43 43),Z5701,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,(R (R Z4876 u12 12) u76 76),Z969,Z969⟩,⟨Z1759,Z5418,Z1759,Z1759⟩,⟨Z2669,Z6233,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3990 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1191,Z4978,Z1191,Z1191⟩,⟨Z1919,Z5511,Z1919,Z1919⟩,⟨Z2884,(R Z7097 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z538 107),Z4352,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1384,(R Z5220 u22 22),Z1384,Z1384⟩,⟨(R (R Z2186 u108 108) u122 122),Z5627,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3254,(R Z7774 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z772,(R (R Z4788 u12 12) u76 76),Z772,Z772⟩,⟨Z1592,Z5327,Z1592,Z1592⟩,⟨Z2454,Z5745,Z2454,Z2454⟩,Z3500⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3780,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4894 u12 12) u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u107 Z1799 107),Z5438,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2758,(R (R Z6846 u28 28) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4042 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),Z5014,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5544,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7353 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z647,Z4462,Z647,Z647⟩,⟨(R u84 Z1435 84),(R Z5250 u22 22),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2253 44),Z5646,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3331⟩,⟨⟨(R Z809 u76 76),(R (R Z4807 u12 12) u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5348,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),Z5777,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35143 ok35143)
