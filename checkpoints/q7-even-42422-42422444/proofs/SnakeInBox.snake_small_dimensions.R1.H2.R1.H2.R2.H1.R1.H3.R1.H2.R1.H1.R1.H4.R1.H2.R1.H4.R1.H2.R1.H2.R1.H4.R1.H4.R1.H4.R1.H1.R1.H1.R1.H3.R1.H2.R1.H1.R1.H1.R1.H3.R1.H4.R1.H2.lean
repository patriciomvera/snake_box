import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s28408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13691617291) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 864793387331960860) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630151028807) (lf 1035940076964331578) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 747687702794911780) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 981886979388424203) (lf 1400971) (lf 1400971)) (node (lf 103915460059277) (lf 900819992575541302) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040845519) (lf 8486457146985404858440) (lf 16040845519) (lf 16040845519)) (node (lf 3211535) (lf 114362363281476) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 123154363039840) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685058197) (lf 7896026217641687826484) (lf 12685058197) (lf 12685058197)) (node (lf 1558297154224209946) (lf 93467615510536) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3350935)) (node (node (lf 32437539397651) (lf 9150449835259330035736) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356211743) (lf 8264979114614571089974) (lf 35738356211743) (lf 35738356211743)) (node (lf 1153045214430625952) (lf 747680006213517334) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3441023))) (node (node (node (lf 1597587) (lf 837768496066019380) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 1116998268757737500) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 9150593969139103825978) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 8560145025396877279270) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695889) (lf 1008911876090232839) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1116994973712973882) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1008923977966157910) (lf 1728595) (lf 1728595)) (node (lf 3162395) (lf 127558247841886) (lf 3162395) (lf 3162395))) (node (node (lf 954846693886673028) (lf 1035911484024258584) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 7379562419573154644020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 7674566187574735667212) (lf 15101305037) (lf 15101305037)) (lf 3457353)) (node (node (lf 15944730714125) (lf 8265096191712208519192) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299262110) (lf 8486403093894271664182) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 108203214782563847118798918) (lf 127553416003606) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 819738704125280280))) (node (node (node (lf 13221568645) (lf 1008905281906409524) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 1008922871206674460) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893214411) (lf 1008918479602712640) (lf 13893214411) (lf 13893214411)) (node (lf 2105565) (lf 104465013653546) (lf 2105565) (lf 2105565))) (node (node (lf 3288604689) (lf 109960491941960) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 1117002670294368328) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 8486484175180238897236) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 100615582834835) (lf 6862999526919656341528) (lf 100615582834835) (lf 100615582834835)) (node (lf 2040001) (lf 900818889976905780) (lf 2040001) (lf 2040001)) (node (lf 105784551419033653416149022) (lf 1044912086343794700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490139)) (node (node (lf 6375858207) (lf 98967589650460) (lf 6375858207) (lf 6375858207)) (node (lf 12953460897) (lf 8486466144289054965814) (lf 12953460897) (lf 12953460897)) (node (lf 16712016103) (lf 936833390257684506) (lf 16712016103) (lf 16712016103)) (lf 11543830556))) (node (node (node (lf 40133852209157) (lf 954863182198259723) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450121) (lf 1117019159478976540) (lf 1450121) (lf 1450121)) (node (lf 990904631520952460) (lf 8486511185782886891584) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260675) (lf 107764890763326) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 1117009263874179083) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 1035945573582946390) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 9150621008329054142554) (lf 52232641372183) (lf 52232641372183)) (lf 3424565)) (node (node (lf 1261021641035644936) (lf 8486322012608304431128) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855787295844221082) (lf 8265123228703135580212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556818512) (lf 93468420816916) (lf 193520556818512) (lf 193520556818512)) (lf 3424627)) (node (node (lf 53328528777241) (lf 954862082686615580) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490495683) (lf 8043645209526441345082) (lf 13490495683) (lf 13490495683)) (node (lf 16040911055) (lf 7674638256163890004000) (lf 16040911055) (lf 16040911055)) (lf 123154362794012)))) (node (node (node (node (lf 286739) (lf 116559775957003) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 963872580610506780) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 8265096210403906191418) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 107763145932836) (lf 1728691) (lf 1728691))) (node (node (lf 9887580933094851559428) (lf 1116994970222805003) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460010125) (lf 981884785868357686) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223433) (lf 9150548940839411433544) (lf 6510223433) (lf 6510223433)) (node (lf 3326223) (lf 1044946171204288582) (lf 3326223) (lf 3326223))) (node (node (lf 46731190542357) (lf 136348502573176) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 9150404814656219037748) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066955) (lf 9127378952) (lf 122610245066955) (lf 122610245066955)) (lf 3506497)) (node (node (lf 85231410240267290920763402) (lf 7896107267041817853976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 7379562420672666271798) (lf 69823216705591) (lf 69823216705591)) (node (lf 1900740) (lf 855766397270605846) (lf 1900740) (lf 1900740)) (lf 100064618266635))) (node (node (node (lf 1409359877) (lf 900818890580885556) (lf 1409359877) (lf 1409359877)) (node (lf 160531180961796) (lf 963880277192015900) (lf 160531180961796) (lf 160531180961796)) (node (lf 12101532530700077023240) (lf 1116994970625966138) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781975) (lf 909818389160575014) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695879) (lf 1116998268757737483) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 954868685662224448) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1035947774753685594) (lf 6107619411) (lf 6107619411)) (lf 3375389)) (node (node (lf 954862087250813060) (lf 819749700382408728) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1581239) (lf 8043645206227906461748) (lf 1581239) (lf 1581239)) (node (lf 53332690034775) (lf 747674508655378444) (lf 53332690034775) (lf 53332690034775)) (lf 3375445)) (node (node (lf 1279039888305635340) (lf 8043744270026546003992) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 981896881167351862) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857454854310) (lf 87971265249306) (lf 130857454854310) (lf 130857454854310)) (lf 900803497418096664))) (node (node (node (lf 11074183301) (lf 1116991672963498036) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 981902372551442460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 8043735284817523802176) (lf 14698537163) (lf 14698537163)) (node (lf 1720444884563640414) (lf 855780690921766960) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805715085) (lf 119860458774618) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 119860459044954) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 1008922873220038740) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162411)) (node (node (lf 118209782210711) (lf 7822230218754297856024) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 1117004869854494772) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 127552744914956) (lf 123710025195679) (lf 123710025195679)) (lf 3342687)) (node (node (lf 14966595743) (lf 13691617308) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8486484158687564480566) (lf 4765294659) (lf 4765294659)) (node (lf 1908937) (lf 114359544709146) (lf 1908937) (lf 1908937)) (lf 98965375057948))) (node (node (node (lf 9740205138888510980100) (lf 1035927978913873974) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 837768498280611892) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1035933475868033088) (lf 6376005711) (lf 6376005711)) (node (lf 3514795) (lf 999903577189695550) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 1035945571099918422) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 1035947772606201946) (lf 12550856883) (lf 12550856883)) (node (lf 12618104419007622332438) (lf 1117015861346893920) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3408183)) (node (node (lf 10268893333) (lf 918836588765986840) (lf 10268893333) (lf 10268893333)) (node (lf 12953559227) (lf 8486511179185817124916) (lf 12953559227) (lf 12953559227)) (node (lf 193520556703776) (lf 107762072190996) (lf 193520556703776) (lf 193520556703776)) (lf 3408249)) (node (node (lf 53330676293657) (lf 1035926877187244060) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747322053) (lf 864793391492759610) (lf 117111747322053) (lf 117111747322053)) (node (lf 909393) (lf 107762877497376) (lf 909393) (lf 909393)) (lf 136348770959388)))) (node (node (node (node (lf 1106053) (lf 136350985674872) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 102263037575196) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8043744288718243676218) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 114360215797796) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 102263910547514) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846771849111306380) (lf 100067101884470) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085556881) (lf 981894678385999944) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227927) (lf 15972810822) (lf 3227927) (lf 3227927))) (node (node (lf 46732801187861) (lf 819738698689249304) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 918836590645035060) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867162) (lf 127552476479496) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195205)) (node (node (lf 120409073868947) (lf 900803496814116888) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 8043645207327418089526) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 909809593067552790) (lf 1892455) (lf 1892455)) (lf 136348502523915))) (node (node (node (lf 2483134469) (lf 954862086377865268) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 109959619084316) (lf 12148121765) (lf 12148121765)) (node (lf 127557309112516) (lf 8043681241621995257920) (lf 127557309112516) (lf 127557309112516)) (node (lf 2039929) (lf 1044926379994955814) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 954873081225707592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 1035933478955040832) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 123158993551456) (lf 14295916739) (lf 14295916739)) (lf 3522845)) (node (node (lf 30238650343447) (lf 112161730002968) (lf 30238650343447) (lf 30238650343447)) (node (lf 2039991) (lf 864790092957876276) (lf 2039991) (lf 2039991)) (node (lf 69825498701911) (lf 792710504929165324) (lf 69825498701911) (lf 69825498701911)) (lf 3539285)) (node (node (lf 2214846487) (lf 8265123213309972791320) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 112162400878646) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121032807) (lf 91269800181786) (lf 8121032807) (lf 8121032807)) (lf 963853892201398296))) (node (node (node (lf 73735) (lf 837769590141796363) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 117656200593436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 954868682575216704) (lf 114912724082829) (lf 114912724082829)) (node (lf 17249018081) (lf 936845484885590064) (lf 17249018081) (lf 17249018081))) (node (node (lf 14026940553) (lf 136353133191288) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 13691617406) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120960574963908) (lf 981902374967394390) (lf 120960574963908) (lf 120960574963908)) (lf 3309867)) (node (node (lf 7896026205551489900678) (lf 8486313005409049673752) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1414164371814563866) (lf 8265096207105371308084) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099679) (lf 693635711173345300) (lf 122610245099679) (lf 122610245099679)) (lf 3490145)) (node (node (lf 12819095703) (lf 126455380754460) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 1008906380545622070) (lf 5570617411) (lf 5570617411)) (node (lf 1949866) (lf 90170691190816) (lf 1949866) (lf 1949866)) (lf 105562176487452))) (node (node (node (lf 7379382255801213173892) (lf 100064014286859) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234467) (lf 954862088592457780) (lf 11611234467) (lf 11611234467)) (node (lf 6375989319) (lf 981896882375311432) (lf 6375989319) (lf 6375989319)) (node (lf 3211529) (lf 114361960628286) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 117656804900950) (lf 12013723795) (lf 12013723795)) (node (lf 12550824083) (lf 123156846067808) (lf 12550824083) (lf 12550824083)) (node (lf 135254360342678) (lf 7010438362724686807048) (lf 135254360342678) (lf 135254360342678)) (lf 3391803)) (node (node (lf 88520954912905) (lf 8486340027006813945880) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559213) (lf 1035926878798266420) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 114359142055956) (lf 141302345490593) (lf 141302345490593)) (lf 3506553)) (node (node (lf 87046201075363972919820312) (lf 864791188308672540) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 14295867589) (lf 8265042167208377647162) (lf 14295867589) (lf 14295867589)) (node (lf 7449747505) (lf 999887084515278880) (lf 7449747505) (lf 7449747505)) (lf 100067101958198)))) (node (node (node (node (lf 1204359) (lf 819754097288069172) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 963875879145439260) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874311) (lf 8265123232001670463546) (lf 57729796874311) (lf 57729796874311)) (node (lf 8523800663) (lf 792724798580326438) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723245044590002182) (lf 112163071459339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 954865387127341114) (lf 3288719399) (lf 3288719399)) (node (lf 941365585509941392) (lf 1117002667207360584) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3408153) (lf 127556905664586) (lf 3408153) (lf 3408153))) (node (node (lf 117110136283283) (lf 954846689523630104) (lf 117110136283283) (lf 117110136283283)) (node (lf 12282388631) (lf 8264979113515059462196) (lf 12282388631) (lf 12282388631)) (node (lf 15101305051) (lf 82472767504396) (lf 15101305051) (lf 15101305051)) (lf 3260743)) (node (node (lf 981886983751221386) (lf 1117004867975446552) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 106115691405471) (lf 918844287360761910) (lf 106115691405471) (lf 106115691405471)) (node (lf 61029808365639) (lf 1044917583901933590) (lf 61029808365639) (lf 61029808365639)) (lf 94568201642008))) (node (node (node (lf 4630814725) (lf 981883680853491723) (lf 4630814725) (lf 4630814725)) (node (lf 1351813) (lf 136353133035548) (lf 1351813) (lf 1351813)) (node (lf 1663051) (lf 900825487046672448) (lf 1663051) (lf 1663051)) (node (lf 25233924200) (lf 8560289140584953397286) (lf 25233924200) (lf 25233924200))) (node (node (lf 3288473613) (lf 1117002667811340360) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 954873083708735560) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8486466160781729382484) (lf 14430134419) (lf 14430134419)) (lf 3277089)) (node (node (lf 84022336846697872777953286) (lf 1008900884732313624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482905) (lf 8043681235024925491252) (lf 1482905) (lf 1482905)) (node (lf 69825364451415) (lf 104463000387596) (lf 69825364451415) (lf 69825364451415)) (lf 3490135)) (node (node (lf 4228112411) (lf 9150593950447406153752) (lf 4228112411) (lf 4228112411)) (node (lf 17248559295) (lf 9150539923744552026166) (lf 17248559295) (lf 17248559295)) (node (lf 16712016103) (lf 96767358402586) (lf 16712016103) (lf 16712016103)) (lf 1116976279532273688))) (node (node (node (lf 1122439) (lf 900819990360948790) (lf 1122439) (lf 1122439)) (node (lf 1908903) (lf 119855223881756) (lf 1908903) (lf 1908903)) (node (lf 121510062301325) (lf 8265123235300205346880) (lf 121510062301325) (lf 121510062301325)) (node (lf 3162371) (lf 122057602613296) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252833928) (lf 1008922873824018516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187619) (lf 1035944474071318612) (lf 3557187619) (lf 3557187619)) (node (lf 120960574849172) (lf 1035945570495938646) (lf 120960574849172) (lf 120960574849172)) (lf 3260721)) (node (node (lf 13745439023113) (lf 7084369463003828371480) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 8043744285419708792884) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926440472734) (lf 87970862596116) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3285391)) (node (node (lf 35736342749213) (lf 837768490630152220) (lf 35736342749213) (lf 35736342749213)) (node (lf 115462278512835) (lf 7379562422871689527354) (lf 115462278512835) (lf 115462278512835)) (node (lf 8523735143) (lf 8191102054232423186464) (lf 8523735143) (lf 8523735143)) (lf 116557292929052))) (node (node (node (lf 352267) (lf 112162668757003) (lf 352267) (lf 352267)) (node (lf 103915728511147) (lf 1116991675178090548) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966989007) (lf 112163608838216) (lf 14966989007) (lf 14966989007)) (node (lf 3178765) (lf 8781695118660283990078) (lf 3178765) (lf 3178765))) (node (node (lf 7748434236364146507923) (lf 119855828156506) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856916) (lf 7084369478396991160372) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909905995) (lf 87970057289736) (lf 52232909905995) (lf 52232909905995)) (lf 3211583)) (node (node (lf 720660063086346376) (lf 918839887300919320) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356244535) (lf 918836590779252790) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714698912) (lf 84672461881366) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3416479)) (node (node (lf 123708011454617) (lf 981884780365135900) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 954875283671515194) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047094321) (lf 8560226086891635212320) (lf 7047094321) (lf 7047094321)) (lf 109962706092039))))) (node (node (node (node (node (lf 155653) (lf 13691617419) (lf 155653) (lf 155653)) (node (lf 8265006124671624741008) (lf 900822184887795740) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 1117004870257147962) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 91270471270436) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1663115) (lf 1008908580172857402) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 112162401255478) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 9150539933640156676168) (lf 1712209) (lf 1712209)) (node (lf 3244303) (lf 122058944790596) (lf 3244303) (lf 3244303))) (node (node (lf 46731190509587) (lf 123154631475296) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 8043600170231632674868) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1558295504352788506) (lf 96766150443016) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375425)) (node (node (lf 50029725442067) (lf 864774699795087384) (lf 50029725442067) (lf 50029725442067)) (node (lf 69823350956087) (lf 8486340043499488362550) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 91269531746326) (lf 6913024067) (lf 6913024067)) (lf 3506559))) (node (node (node (lf 1597603) (lf 864790093561856052) (lf 1597603) (lf 1597603)) (node (lf 801734203301724323) (lf 105561572507676) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 57729259970569) (lf 1008908579568877626) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712130791) (lf 8781505954281794551846) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 1008911878707740736) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 102266125140026) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1035945575730430038) (lf 5839167571) (lf 5839167571)) (node (lf 3195163) (lf 8781695136252470034526) (lf 3195163) (lf 3195163))) (node (node (lf 954862087250813074) (lf 1116976278524887064) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499317) (lf 918839889179967540) (lf 1499317) (lf 1499317)) (node (lf 14832804045) (lf 87970325725196) (lf 14832804045) (lf 14832804045)) (lf 3539273)) (node (node (lf 18143888187405) (lf 8486457120597125791768) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144030826654) (lf 9150485880549023481910) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726957799) (lf 130851950936086) (lf 135805726957799) (lf 135805726957799)) (lf 837753102634795032))) (node (node (node (lf 10000375941) (lf 1035926879402246196) (lf 10000375941) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 1035944469373550620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 1035940077366984768) (lf 120410282221763) (lf 120410282221763)) (node (lf 2105533) (lf 909820588183830570) (lf 2105533) (lf 2105533))) (node (node (lf 5436088337) (lf 116561923440651) (lf 5436088337) (lf 5436088337)) (node (lf 4362477585) (lf 109962706534472) (lf 4362477585) (lf 4362477585)) (node (lf 186922681647172) (lf 9150566961834990714964) (lf 186922681647172) (lf 186922681647172)) (lf 3227943)) (node (node (lf 118207768879251) (lf 7084360455804573614104) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711688345) (lf 981896881033134132) (lf 16711688345) (lf 16711688345)) (node (lf 105785658228184424395685918) (lf 111060070252556) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3539291)) (node (node (lf 10805829787) (lf 100067101294620) (lf 10805829787) (lf 10805829787)) (node (lf 17248559281) (lf 9150548930943806783542) (lf 17248559281) (lf 17248559281)) (node (lf 15638257865) (lf 10335338522) (lf 15638257865) (lf 15638257865)) (lf 11542953995))) (node (node (node (lf 40133852274697) (lf 963870384875814966) (lf 40133852274697) (lf 40133852274697)) (node (lf 1908913) (lf 126452293746716) (lf 1908913) (lf 1908913)) (node (lf 990906280989720716) (lf 9150593972437638709312) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293443) (lf 909831583300108350) (lf 3293443) (lf 3293443))) (node (node (lf 3422740499) (lf 116557293273172) (lf 3422740499) (lf 3422740499)) (node (lf 12550840499) (lf 1117010366875762774) (lf 12550840499) (lf 12550840499)) (node (lf 65426780905495) (lf 1035947769519194202) (lf 65426780905495) (lf 65426780905495)) (lf 3506485)) (node (node (lf 1261025489527685128) (lf 819738703521300504) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 855787295844155546) (lf 8486484157588052852788) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556818464) (lf 96766955749396) (lf 193520556818464) (lf 193520556818464)) (lf 3539315)) (node (node (lf 53328528777233) (lf 963869282075574300) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 8265006138411358617658) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911023) (lf 96767761055776) (lf 16040911023) (lf 16040911023)) (lf 126452897726492)))) (node (node (node (node (lf 548883) (lf 117659288002646) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 981886979388424220) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8486457139288823463994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16510501042) (lf 936838887815823396) (lf 16510501042) (lf 16510501042))) (node (node (lf 1206973497100812292) (lf 102263037575175) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 846773498580123812) (lf 1008906383632629814) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750363153) (lf 963880279876485192) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195157) (lf 13959299142) (lf 3195157) (lf 3195157))) (node (node (lf 29138736029701) (lf 136347898544139) (lf 29138736029701) (lf 29138736029701)) (node (lf 34638307581975) (lf 819754096684089396) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 111059801817096) (lf 122610245066907) (lf 122610245066907)) (lf 3522881)) (node (node (lf 85232590831888008332066826) (lf 8265042148516679974936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705583) (lf 918839889314185270) (lf 69823216705583) (lf 69823216705583)) (node (lf 1900708) (lf 104463671476246) (lf 1900708) (lf 1900708)) (lf 105562176487435))) (node (node (node (lf 2483101701) (lf 112162266054667) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 1008916274136809500) (lf 11611185315) (lf 11611185315)) (node (lf 12101532530700077006856) (lf 918844288031850560) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781943) (lf 936839987327451174) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 105562176995392) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 963875884916981824) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 1117012568046501978) (lf 6107586627) (lf 6107586627)) (lf 3391773)) (node (node (lf 1237015) (lf 837764098891923480) (lf 1237015) (lf 1237015)) (node (lf 12953510041) (lf 8265006135112823734324) (lf 12953510041) (lf 12953510041)) (node (lf 53332690034767) (lf 91268860657676) (lf 53332690034767) (lf 53332690034767)) (lf 3391829)) (node (node (lf 1279038238836817932) (lf 8265105198911463276568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1008918478931623990) (lf 175926223028272) (lf 175926223028272)) (node (lf 135255501365414) (lf 738675005982015514) (lf 135255501365414) (lf 135255501365414)) (lf 112160387686424))) (node (node (node (lf 13221666949) (lf 98965107228724) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 1008923970718318620) (lf 11745419427) (lf 11745419427)) (node (lf 14698504387) (lf 8265096213702441074752) (lf 14698504387) (lf 14698504387)) (node (lf 1720444884563640382) (lf 104465416306736) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11879456909) (lf 126457528541286) (lf 11879456909) (lf 11879456909)) (node (lf 12953460909) (lf 123158993928288) (lf 12953460909) (lf 12953460909)) (node (lf 186922681532436) (lf 9150621005030519259220) (lf 186922681532436) (lf 186922681532436)) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 7896017195049270280216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 112162266660916) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162959) (lf 130851279847436) (lf 123710025162959) (lf 123710025162959)) (lf 3375457)) (node (node (lf 10671579287) (lf 116559775957020) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 9150566945342316298294) (lf 5033730115) (lf 5033730115)) (node (lf 16712016073) (lf 122056126218266) (lf 16712016073) (lf 16712016073)) (lf 100064618266652))) (node (node (node (lf 9740205143286557491204) (lf 1116992772206690358) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994520702000933650442) (lf 864790096044884020) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449747535) (lf 1116998269160849472) (lf 7449747535) (lf 7449747535)) (node (lf 3547567) (lf 1044939574134489150) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 1035945571368353878) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 1117012565899018330) (lf 12282388643) (lf 12282388643)) (node (lf 135254830145746) (lf 1117019159881777254) (lf 135254830145746) (lf 135254830145746)) (lf 3424567)) (node (node (lf 88520954929289) (lf 7822257240352062128152) (lf 88520954929289) (lf 88520954929289)) (node (lf 12685107381) (lf 9150593965840568942644) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 9932685332) (lf 123710025212113) (lf 123710025212113)) (lf 3424633)) (node (node (lf 53330676293649) (lf 1116991671687872540) (lf 53330676293649) (lf 53330676293649)) (node (lf 13758963909) (lf 918844287629197370) (lf 13758963909) (lf 13758963909)) (node (lf 909361) (lf 8560172043696106668064) (lf 909361) (lf 909361)) (lf 9060728860)))) (node (node (node (node (lf 1204357) (lf 136350985551883) (lf 1204357) (lf 1204357)) (node (lf 3422871587) (lf 900825483422728220) (lf 3422871587) (lf 3422871587)) (node (lf 44535120453701) (lf 8486466146488078221370) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 122056797306916) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 900825487650652224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 864793394579767354) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085524113) (lf 9150593976835685220424) (lf 123709085524113) (lf 123709085524113)) (node (lf 3277079) (lf 1044957166320730182) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122309) (lf 837753097467166744) (lf 46732801122309) (lf 46732801122309)) (node (lf 11437512784544503578646) (lf 7822257255745224917044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253801626) (lf 666609715362562060) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227973)) (node (node (lf 837756402512576650) (lf 954875281389813784) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96114251522628260181950494) (lf 8265006136212335362102) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 61029942616135) (lf 936831191234428950) (lf 61029942616135) (lf 61029942616135)) (lf 9060728843))) (node (node (node (lf 4630618117) (lf 963869285364187188) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 116561923440668) (lf 11611185285) (lf 11611185285)) (node (lf 114362699776136) (lf 8265042170506912530496) (lf 114362699776136) (lf 114362699776136)) (node (lf 206716307161192) (lf 114360350015526) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1187857) (lf 963880280480464968) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1116998272247857216) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1117019165116268646) (lf 14295916691) (lf 14295916691)) (lf 3178785)) (node (node (lf 47830836387863) (lf 954857689203769368) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711606425) (lf 918844287226544180) (lf 16711606425) (lf 16711606425)) (node (lf 69825498701903) (lf 7674638245168773726220) (lf 69825498701903) (lf 69825498701903)) (lf 3359063)) (node (node (lf 4228128799) (lf 9150566928849641881624) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 8043735279319965663286) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274569) (lf 765696603746287642) (lf 7047274569) (lf 7047274569)) (lf 981868290710913048))) (node (node (node (lf 188423) (lf 864791193073483830) (lf 188423) (lf 188423)) (node (lf 1368229) (lf 1008926169741606940) (lf 1368229) (lf 1368229)) (node (lf 112713566560397) (lf 8043744292016778559552) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018049) (lf 11811733552) (lf 17249018049) (lf 17249018049))) (node (node (lf 11879587985) (lf 13691314302) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 963886880033259604) (lf 1466419) (lf 1466419)) (node (lf 120960574963860) (lf 9150593984532266614870) (lf 120960574963860) (lf 120960574963860)) (lf 3178801)) (node (node (lf 7896026205551422750854) (lf 9150395792063801491480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1414162721943142426) (lf 8486457135990288580660) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1008928926708973774) (lf 84672327663636) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3514795)) (node (node (lf 14966579351) (lf 136350985551900) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 9150620988537844842550) (lf 6644359235) (lf 6644359235)) (node (lf 15973564586) (lf 8560027928508030550048) (lf 15973564586) (lf 15973564586)) (lf 109960223064092))) (node (node (node (lf 1138699) (lf 864793392096739386) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 963869287847215156) (lf 12550774955) (lf 12550774955)) (node (lf 7449731143) (lf 1008918480139583560) (lf 7449731143) (lf 7449731143)) (node (lf 3227913) (lf 122058542137406) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 1117012563415990362) (lf 14161207443) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 1117019162968784998) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135254830145686) (lf 675614715594063880) (lf 135254830145686) (lf 135254830145686)) (lf 3440955)) (node (node (lf 10805780629) (lf 9150422813661565763608) (lf 10805780629) (lf 10805780629)) (node (lf 12685058221) (lf 1116991672091082804) (lf 12685058221) (lf 12685058221)) (node (lf 123709890896033) (lf 122055723565076) (lf 123709890896033) (lf 123709890896033)) (lf 3539321)) (node (node (lf 87046201075363972919787536) (lf 900819985864507420) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 8486403096093294919738) (lf 117111747289221) (lf 117111747289221)) (node (lf 860241) (lf 1044923081460072480) (lf 860241) (lf 860241)) (lf 100067101294603)))) (node (node (node (node (lf 1597575) (lf 819754091852234763) (lf 1597575) (lf 1597575)) (node (lf 12013838499) (lf 981890277923356700) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453641) (lf 9150566947541339553850) (lf 44535120453641) (lf 44535120453641)) (node (lf 8523800631) (lf 96768163708966) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 954868683447631936) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 963872586382098490) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229322190992) (lf 1035944476218802260) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3424537) (lf 122059750096976) (lf 3424537) (lf 3424537))) (node (node (lf 117108257235077) (lf 963853888912588824) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292311) (lf 8486340042399976734772) (lf 12819292311) (lf 12819292311)) (node (lf 14832853205) (lf 693631313126834188) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 8043618172539877081226) (lf 112160387612696) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084410014100092207262) (lf 7822320307239519846454) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 56631493189671) (lf 111060741341206) (lf 56631493189671) (lf 56631493189671)) (lf 94568200732683))) (node (node (node (lf 9463472261) (lf 981883684142137396) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 13691240476) (lf 12148121765) (lf 12148121765)) (node (lf 50033081278531) (lf 954875284074168384) (lf 50033081278531) (lf 50033081278531)) (node (lf 16712130793) (lf 8781650069469870669862) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214731785) (lf 1117002668079775816) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 963880282963492936) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 9150548947436481200212) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 84023517438318590189256710) (lf 1116987275789402136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2039989) (lf 8265042163909842763828) (lf 2039989) (lf 2039989)) (node (lf 69825364451407) (lf 107761535320076) (lf 69825364451407) (lf 69825364451407)) (lf 3359067)) (node (node (lf 6375596059) (lf 1008889887871205400) (lf 6375596059) (lf 6375596059)) (node (lf 12953559217) (lf 954863185017077814) (lf 12953559217) (lf 12953559217)) (node (lf 15638257865) (lf 104463939911706) (lf 15638257865) (lf 15638257865)) (lf 1116976278524854283))) (node (node (node (lf 1237127) (lf 112162400952374) (lf 1237127) (lf 1237127)) (node (lf 1450149) (lf 1035951066443415580) (lf 1450149) (lf 1450149)) (node (lf 121509793800333) (lf 8486484164185122619456) (lf 121509793800333) (lf 121509793800333)) (node (lf 3187075) (lf 127555160834096) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 1117009267364134996) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 1117010363788755030) (lf 1761367) (lf 1761367)) (lf 3309873)) (node (node (lf 18143619768329) (lf 7379517368183718068248) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911211163) (lf 8486466143189543338036) (lf 105015911211163) (lf 105015911211163)) (node (lf 1004422578034032798) (lf 90169885884436) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3482023)) (node (node (lf 35736342749209) (lf 864790088797028380) (lf 35736342749209) (lf 35736342749209)) (node (lf 1613893) (lf 918839889582620730) (lf 1613893) (lf 1613893)) (node (lf 8523735119) (lf 8560036935707285307424) (lf 8523735119) (lf 8523735119)) (lf 116557561364508))) (node (node (node (lf 614411) (lf 954865384644313146) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 98967590256692) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730831) (lf 7896161336625625464904) (lf 16040730831) (lf 16040730831)) (node (lf 3195149) (lf 13153910852) (lf 3195149) (lf 3195149))) (node (node (lf 1220629) (lf 1035951068658057312) (lf 1220629) (lf 1220629)) (node (lf 1387137825643986964) (lf 7379517383576880857140) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 52232909840411) (lf 8191075019440519381000) (lf 52232909840411) (lf 52232909840411)) (lf 3244351)) (node (node (lf 1269787) (lf 7822284261949826400280) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 7822257256844736544822) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564941984) (lf 7010483406417541988374) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359103)) (node (node (lf 864779649745617040) (lf 1008906378532012060) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 47833655337027) (lf 963882482926272570) (lf 47833655337027) (lf 47833655337027)) (node (lf 974931) (lf 122056528871456) (lf 974931) (lf 974931)) (lf 109962706608200))))) (node (node (node (node (node (lf 286725) (lf 116559775956999) (lf 286725) (lf 286725)) (node (lf 1008911880453030032) (lf 112162668757020) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 56630687883331) (lf 112162669314106) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023635) (lf 96768029491236) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1116994970222804999) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 954863188104085558) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465225) (lf 954873080621727816) (lf 5436465225) (lf 5436465225)) (node (lf 3260687) (lf 127556503011396) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122323) (lf 1117019160485757030) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 104462731952136) (lf 122610379350219) (lf 122610379350219)) (lf 3408193)) (node (node (lf 50031738724379) (lf 918844285347495960) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956079) (lf 9150422830154240180278) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024035) (lf 792716002487304214) (lf 6913024035) (lf 6913024035)) (lf 3539327))) (node (node (node (lf 7158066364012550996100) (lf 864790088797028363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 112163608395804) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 9150620990736868098106) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712130775) (lf 882796791127900198) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302663) (lf 1008911878976176192) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 900825490133680192) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 1117010369023246422) (lf 6107603027) (lf 6107603027)) (lf 3244315)) (node (node (lf 7822230218758660702340) (lf 83571339657240) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405017) (lf 7822284277342989189172) (lf 12282405017) (lf 12282405017)) (node (lf 1008927827197329612) (lf 8560009903114404757516) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3244363)) (node (node (lf 10477894764999764770828) (lf 9150539907251877609496) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 860289795624386718) (lf 900819989488533558) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135255904026855) (lf 8560289131788860375062) (lf 135255904026855) (lf 135255904026855)) (lf 837753102903230488))) (node (node (node (lf 11074117765) (lf 1116991672695062580) (lf 11074117765) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 1117009263874179100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 1117004870659801152) (lf 13758980291) (lf 13758980291)) (node (lf 1810621) (lf 936842186350706730) (lf 1810621) (lf 1810621))) (node (node (lf 5436219409) (lf 117661435486294) (lf 5436219409) (lf 5436219409)) (node (lf 1369129474381430800) (lf 116561924161620) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647124) (lf 981901275455766612) (lf 186922681647124) (lf 186922681647124)) (lf 3260711)) (node (node (lf 118209782161559) (lf 7379508360984463310872) (lf 118209782161559) (lf 118209782161559)) (node (lf 2039961) (lf 1008918478797406260) (lf 2039961) (lf 2039961)) (node (lf 123710025195735) (lf 114358605185036) (lf 123710025195735) (lf 123710025195735)) (lf 3162463)) (node (node (lf 10805829783) (lf 105564659515420) (lf 10805829783) (lf 10805829783)) (node (lf 17248559265) (lf 963870384271835190) (lf 17248559265) (lf 17248559265)) (node (lf 16712016073) (lf 1044919782925189146) (lf 16712016073) (lf 16712016073)) (lf 98965106622492))) (node (node (node (lf 9739988966106397196292) (lf 981884783385329718) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908873) (lf 136347898544156) (lf 1908873) (lf 1908873)) (node (lf 5436465227) (lf 1008911878103760960) (lf 5436465227) (lf 5436465227)) (node (lf 3318163) (lf 936853181466984510) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 981902375571374166) (lf 5570224147) (lf 5570224147)) (node (lf 12148170915) (lf 117659287928918) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672326) (lf 1117012562812010586) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522869)) (node (node (lf 1261025489527668744) (lf 7084387477402337886232) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 846779546229620890) (lf 9150566944242804670516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457250336) (lf 855765297758978068) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3252619)) (node (node (lf 53330676293661) (lf 981883680853491740) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931139) (lf 8486367067296275890234) (lf 13758931139) (lf 13758931139)) (node (lf 131407076245678) (lf 8560081971703559094304) (lf 131407076245678) (lf 131407076245678)) (lf 136348502523932)))) (node (node (node (node (lf 548899) (lf 119858310889483) (lf 548899) (lf 548899)) (node (lf 3422855203) (lf 1008908577555300380) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 9150539925943575281722) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2023543) (lf 11006427172) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 102263642112058) (lf 112711552868493) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1035927981396901942) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 8486484168583169130568) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162391) (lf 14898937926) (lf 3162391) (lf 3162391))) (node (node (lf 46732801155093) (lf 94568200765464) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633159703) (lf 7084387492795500675124) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 114358336749576) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 85232590957989897410068490) (lf 8486403077401597247512) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216672815) (lf 7822284278442500816950) (lf 69823216672815) (lf 69823216672815)) (node (lf 1605796) (lf 882787995034877974) (lf 1605796) (lf 1605796)) (lf 117656804573195))) (node (node (node (lf 4630585349) (lf 954862086109429812) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 1035937872303685660) (lf 1351843) (lf 1351843)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577650871) (lf 11140644902) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695903) (lf 105561572507659) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 981890283426496576) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 119860458668122) (lf 14430150867) (lf 14430150867)) (lf 3440925)) (node (node (lf 30238247673875) (lf 864785696656195608) (lf 30238247673875) (lf 30238247673875)) (node (lf 16711688375) (lf 8486367063997741006900) (lf 16711688375) (lf 16711688375)) (node (lf 69825498701915) (lf 765688907164893196) (lf 69825498701915) (lf 69825498701915)) (lf 3424597)) (node (node (lf 1279039888305586188) (lf 9150548914451132366872) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 1035940076695896118) (lf 175926223028256) (lf 175926223028256)) (node (lf 135255904018598) (lf 90170288537626) (lf 135255904018598) (lf 135255904018598)) (lf 954846692946640920))) (node (node (node (lf 13221798021) (lf 98964502642699) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 1035945568885194780) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 8486457142587358347328) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1720444884563509310) (lf 882802288686039088) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14026940557) (lf 136353133158520) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 126457528811622) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 1117009264277127252) (lf 117112149942421) (lf 117112149942421)) (lf 3244331)) (node (node (lf 7895918115861830975622) (lf 8043591147639215128600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814629418) (lf 7896161325630509187124) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162911) (lf 82473304375316) (lf 123710025162911) (lf 123710025162911)) (lf 3408225)) (node (node (lf 12819095707) (lf 119858310889500) (lf 12819095707) (lf 12819095707)) (node (lf 6644342851) (lf 981884782781349942) (lf 6644342851) (lf 6644342851)) (node (lf 16040681643) (lf 127553684439066) (lf 16040681643) (lf 16040681643)) (lf 102258473926663))) (node (node (node (lf 10268844169) (lf 1116992771199516683) (lf 10268844169) (lf 10268844169)) (node (lf 1342097980609806346) (lf 900818893063913524) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5302214727) (lf 954875284611039304) (lf 5302214727) (lf 5302214727)) (node (lf 3383707) (lf 1071961172301365310) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 1117010364392734806) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 119858311184474) (lf 12282388627) (lf 12282388627)) (node (lf 122060220809366) (lf 76974940848136) (lf 122060220809366) (lf 122060220809366)) (lf 3522871)) (node (node (lf 10805780631) (lf 7896044216647034552344) (lf 10805780631) (lf 10805780631)) (node (lf 12685107373) (lf 1008905281033994292) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490641) (lf 1044916484390305812) (lf 141302345490641) (lf 141302345490641)) (lf 3449251)) (node (node (lf 87045020344130017658339344) (lf 98964502642716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295834821) (lf 7822320309438543102010) (lf 14295834821) (lf 14295834821)) (node (lf 7449944145) (lf 936836688792567840) (lf 7449944145) (lf 7449944145)) (lf 98967590330420)))) (node (node (node (node (lf 1335429) (lf 136350985707640) (lf 1335429) (lf 1335429)) (node (lf 6644097059) (lf 112163071459356) (lf 6644097059) (lf 6644097059)) (node (lf 57729259987013) (lf 9150548933142830039098) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121147447) (lf 127554355527716) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828891447050372) (lf 900825487919087680) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 900822191598796858) (lf 1433647) (lf 1433647)) (node (lf 1008921229322191048) (lf 1008916276150272072) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293463) (lf 1071978764487606342) (lf 3293463) (lf 3293463))) (node (node (lf 83418980840614172431630340) (lf 864774695634042904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512780695877238806) (lf 7896044232040197341236) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990912328639266970) (lf 81373255860236) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162439)) (node (node (lf 981871590588432522) (lf 981896879154085912) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691405495) (lf 8486367065097252634678) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 10066903062) (lf 61029942616103) (lf 61029942616103)) (lf 83571943637016))) (node (node (node (lf 2483200005) (lf 963869282075574283) (lf 2483200005) (lf 2483200005)) (node (lf 1417381) (lf 119860458373148) (lf 1417381) (lf 1417381)) (node (lf 127556839309448) (lf 8486403099391829803072) (lf 127556839309448) (lf 127556839309448)) (node (lf 206716307161192) (lf 122056931524646) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1140957193) (lf 1008916276754251848) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 105564660023360) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 126457528434790) (lf 14698602707) (lf 14698602707)) (lf 3211553)) (node (node (lf 47832447000599) (lf 963864888458526744) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581237) (lf 7822320306140008218676) (lf 1581237) (lf 1581237)) (node (lf 69825498701855) (lf 96766418878476) (lf 69825498701855) (lf 69825498701855)) (lf 3408215)) (node (node (lf 6375612447) (lf 981868290106933272) (lf 6375612447) (lf 6375612447)) (node (lf 12953575613) (lf 8265096208204882935862) (lf 12953575613) (lf 12953575613)) (node (lf 66527500755017) (lf 93468823470106) (lf 66527500755017) (lf 66527500755017)) (lf 1008889888475185176))) (node (node (node (lf 319495) (lf 864791188308672523) (lf 319495) (lf 319495)) (node (lf 1450151) (lf 1035947767908483100) (lf 1450151) (lf 1450151)) (node (lf 121510062301381) (lf 9150548936441364922432) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248821441) (lf 111062486171696) (lf 17248821441) (lf 17248821441))) (node (node (lf 14027071633) (lf 963886877550231636) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 981901278542774356) (lf 3691421747) (lf 3691421747)) (node (lf 117112082825364) (lf 1008923972731666518) (lf 117112082825364) (lf 117112082825364)) (lf 3211569)) (node (node (lf 1253401) (lf 810731504266543128) (lf 1253401) (lf 1253401)) (node (lf 11584834533905444192282) (lf 9150539922645040398388) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008928926708973726) (lf 720657308937617428) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3539297)) (node (node (lf 1318945) (lf 11543756828) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1035927978309894198) (lf 13624713411) (lf 13624713411)) (node (lf 1654954) (lf 7674593220167616217120) (lf 1654954) (lf 1654954)) (lf 13690437643))) (node (node (node (lf 106507) (lf 864793387331960843) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 981883686356729908) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 1035940077903855688) (lf 7449862223) (lf 7449862223)) (node (lf 3260681) (lf 127556100358206) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 1117012562409111563) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 136350985601144) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 82472499068936) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3506491)) (node (node (lf 10268876937) (lf 837753102030815256) (lf 10268876937) (lf 10268876937)) (node (lf 864795044787683500) (lf 7084387493895012302902) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 141302345375905) (lf 127553281785876) (lf 141302345375905) (lf 141302345375905)) (lf 3187075)) (node (node (lf 123705863954585) (lf 112162400288796) (lf 123705863954585) (lf 123705863954585)) (node (lf 13758931077) (lf 9150485882748046737466) (lf 13758931077) (lf 13758931077)) (node (lf 860209) (lf 111061412429856) (lf 860209) (lf 860209)) (lf 102266124582923)))) (node (node (node (node (lf 1204363) (lf 837768495797583924) (lf 1204363) (lf 1204363)) (node (lf 11476983971) (lf 1008911876090232860) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 981886981804605498) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798679) (lf 855775193363628070) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 963875882433953856) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 981886984891613242) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322158224) (lf 1117009269511618644) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3490073) (lf 127557308317776) (lf 3490073) (lf 3490073))) (node (node (lf 117110136316053) (lf 981868287690506264) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577454263) (lf 9150422829054728552500) (lf 16577454263) (lf 16577454263)) (node (lf 14832853197) (lf 84671790792716) (lf 14832853197) (lf 14832853197)) (lf 3342663)) (node (node (lf 18143888236565) (lf 7896161310237346398232) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299327662) (lf 7896107283534492270646) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029808136231) (lf 114359276273686) (lf 61029808136231) (lf 61029808136231)) (lf 810731504870522904))) (node (node (node (lf 10000343173) (lf 1008905279020367879) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 963886874261880860) (lf 11611185285) (lf 11611185285)) (node (lf 1486230763019452426) (lf 963882483328925760) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 17249018089) (lf 792726997603581994) (lf 17249018089) (lf 17249018089))) (node (node (lf 3288473609) (lf 109960223506504) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 981894681473007688) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 963886876946251860) (lf 14698569875) (lf 14698569875)) (lf 3227941)) (node (node (lf 84023517546408279848181766) (lf 94568201568280) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711590041) (lf 8486403092794760036404) (lf 16711590041) (lf 16711590041)) (node (lf 69825364418639) (lf 936825693676290060) (lf 69825364418639) (lf 69825364418639)) (lf 3391835)) (node (node (lf 4228112407) (lf 1035911485635477528) (lf 4228112407) (lf 4228112407)) (node (lf 12953559201) (lf 8043744286519220420662) (lf 12953559201) (lf 12953559201)) (node (lf 1908967) (lf 882790194058133530) (lf 1908967) (lf 1908967)) (lf 1116976279800709144))) (node (node (node (lf 1368199) (lf 112162400288779) (lf 1368199) (lf 1368199)) (node (lf 1351817) (lf 1117015860944044060) (lf 1351817) (lf 1351817)) (node (lf 990906280989769924) (lf 9150566950839874437184) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3195139) (lf 130853695766576) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 1035944471588290644) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 116559776301140) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 9150593986731289870426) (lf 52232641470535) (lf 52232641470535)) (lf 3375413)) (node (node (lf 18143619751945) (lf 918834389742698520) (lf 18143619751945) (lf 18143619751945)) (node (lf 102816351084699) (lf 9150548929844295155764) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 7010510426915794632724) (lf 1843297) (lf 1843297)) (lf 3359091)) (node (node (lf 53330676293663) (lf 900818886352863260) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459205866317692932) (lf 7822284280641524072506) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 8523735087) (lf 93469226123296) (lf 8523735087) (lf 8523735087)) (lf 117656804573212))) (node (node (node (lf 1155211) (lf 954865381221548043) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 837769597792239670) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 8043735289215570313288) (lf 14966972619) (lf 14966972619)) (node (lf 3244301) (lf 999906875724578884) (lf 3244301) (lf 3244301))) (node (node (lf 15944596496403) (lf 1117015861950873696) (lf 15944596496403) (lf 15944596496403)) (node (lf 169328347742228) (lf 918834391621746740) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224275530) (lf 90169080578056) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277119)) (node (node (lf 32437673631771) (lf 7896071238244798824472) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956091) (lf 7896044233139708969014) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397716005126304) (lf 87970996813846) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3383707)) (node (node (lf 1008894837821472912) (lf 1116992771199516700) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56629748359235) (lf 981896881435787322) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 127554087092256) (lf 974899) (lf 974899)) (lf 109962706092043))))) (node (node (node (node (node (lf 548869) (lf 116559776374868) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 954865381221548060) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 8043735281518988918842) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023603) (lf 104464611000356) (lf 2023603) (lf 2023603))) (node (node (lf 9887580933094851559428) (lf 1116994971229945914) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511117) (lf 963870387358842934) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223439) (lf 8486466154184659615816) (lf 6510223439) (lf 6510223439)) (node (lf 3293455) (lf 13556596806) (lf 3293455) (lf 3293455))) (node (node (lf 29139004497941) (lf 1117019160754192486) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638307680279) (lf 8486322028001467220020) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610379350171) (lf 107761266884616) (lf 122610379350171) (lf 122610379350171)) (lf 3440961)) (node (node (lf 50031738740763) (lf 7822320290746845429784) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 837769594705231926) (lf 34638576148527) (lf 34638576148527)) (node (lf 15637979301) (lf 96767089967126) (lf 15637979301) (lf 15637979301)) (lf 83571943604235))) (node (node (node (lf 872488965) (lf 864790093830291508) (lf 872488965) (lf 872488965)) (node (lf 1315079680977813508) (lf 954873077803057180) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12101532530700077023300) (lf 1035930177333149754) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712130743) (lf 107763280150566) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 1116998269764829248) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 112163072344128) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 117661435412566) (lf 5704933443) (lf 5704933443)) (lf 3277083)) (node (node (lf 954862087049461892) (lf 810742501127651352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711606453) (lf 7896071253637961613364) (lf 16711606453) (lf 16711606453)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 1279039888305635348) (lf 954846692342661144) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 954875283403079734) (lf 1581121) (lf 1581121)) (node (lf 1108016365787996326) (lf 720660607472500762) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 864774700399067160))) (node (node (node (lf 13221601413) (lf 1116991671687872523) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 116556688949276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698520779) (lf 112163071967296) (lf 14698520779) (lf 14698520779)) (node (lf 17181671612) (lf 1044928579018211370) (lf 17181671612) (lf 17181671612))) (node (node (lf 9731940489) (lf 119860458373131) (lf 9731940489) (lf 9731940489)) (node (lf 11879702701) (lf 117661435789398) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 9150593983432754987092) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309863)) (node (node (lf 100615985488019) (lf 918833290231054360) (lf 100615985488019) (lf 100615985488019)) (node (lf 1116998272919437464) (lf 1035940076561678388) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123710025195727) (lf 122055186694156) (lf 123710025195727) (lf 123710025195727)) (lf 3318163)) (node (node (lf 12819112095) (lf 109962706092060) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 8265123229802647207990) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2040041) (lf 111061009776666) (lf 2040041) (lf 2040041)) (lf 98959536390155))) (node (node (node (lf 79791760533807327459983364) (lf 1008906381149601846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044931881714614408) (lf 819754099771097140) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436465223) (lf 9150620994035402981440) (lf 5436465223) (lf 5436465223)) (node (lf 3449251) (lf 12751257662) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 1008923973335646294) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1008926174841929818) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 9150621011627589025888) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359031)) (node (node (lf 88520954929301) (lf 7379535382582227583000) (lf 88520954929301) (lf 88520954929301)) (node (lf 855786745484361882) (lf 981883683269722164) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457250336) (lf 104463537258516) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375481)) (node (node (lf 35736342700049) (lf 1008905279020367900) (lf 35736342700049) (lf 35736342700049)) (node (lf 14295802051) (lf 9150449853951027707962) (lf 14295802051) (lf 14295802051)) (node (lf 909417) (lf 104464342564896) (lf 909417) (lf 909417)) (lf 136347495137291)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156845821963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644080675) (lf 1116994970222805020) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768159698950) (lf 954865384040333370) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523817079) (lf 1044925280483328036) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 102263037575179) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580123788) (lf 1116992774689718326) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085556937) (lf 9150566955237920948296) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211543) (lf 15570108486) (lf 3211543) (lf 3211543))) (node (node (lf 46731190509573) (lf 810731499300290584) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437260579116744491030) (lf 7379535397975390371892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867210) (lf 122054918258696) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178821)) (node (node (lf 120407194820755) (lf 9150485864056349065240) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672799) (lf 7896071254737473241142) (lf 69823216672799) (lf 69823216672799)) (node (lf 15570862244) (lf 107762206408726) (lf 15570862244) (lf 15570862244)) (lf 123154362793995))) (node (node (node (lf 1409392645) (lf 954862082686615563) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 1117002666804314140) (lf 11611185315) (lf 11611185315)) (node (lf 114912455598217) (lf 7896107289032050409536) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117028512710705334) (lf 999890383050162214) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695919) (lf 112163608911944) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1008911881190768704) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1117015866581385312) (lf 14698586323) (lf 14698586323)) (lf 3490077)) (node (node (lf 47830433718291) (lf 900814493675225112) (lf 47830433718291) (lf 47830433718291)) (node (lf 1499289) (lf 9150449850652492824628) (lf 1499289) (lf 1499289)) (node (lf 53332690034719) (lf 93467883945996) (lf 53332690034719) (lf 53332690034719)) (lf 3490133)) (node (node (lf 2214846491) (lf 963853891597418520) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 1117004869988712502) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1908841) (lf 747682205236772890) (lf 1908841) (lf 1908841)) (lf 954846693215076376))) (node (node (node (lf 1105927) (lf 98965375664180) (lf 1105927) (lf 1105927)) (node (lf 15503646887) (lf 1117010363385823260) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884026638398) (lf 107763951239216) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10805715081) (lf 136353133035531) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 136353133461624) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 8486484176279750525014) (lf 121510330671253) (lf 121510330671253)) (lf 3260715)) (node (node (lf 7896026202252887867526) (lf 8264952076524132401176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414164371814629402) (lf 8043735278220454035508) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099727) (lf 5903651739295679725588) (lf 122610245099727) (lf 122610245099727)) (lf 3440993)) (node (node (lf 14966579355) (lf 123156845821980) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 1949898) (lf 7674584212968361459744) (lf 1949898) (lf 1949898)) (lf 102258473926667))) (node (node (node (lf 13490069641) (lf 100064618856502) (lf 13490069641) (lf 13490069641)) (node (lf 11745468587) (lf 112162267037748) (lf 11745468587) (lf 11745468587)) (node (lf 6375989323) (lf 963882483865796680) (lf 6375989323) (lf 6375989323)) (node (lf 3178761) (lf 111063425695806) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 1117010363385823243) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 1117015864433901664) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951382) (lf 81372987424776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3359035)) (node (node (lf 10268893321) (lf 8043618169236979400728) (lf 10268893321) (lf 10268893321)) (node (lf 12953559221) (lf 9150620987438333214772) (lf 12953559221) (lf 12953559221)) (node (lf 123710025113761) (lf 111060607123476) (lf 123710025113761) (lf 123710025113761)) (lf 3473785)) (node (node (lf 87046200935750735069642768) (lf 837769590141796380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490495621) (lf 7896107285733515526202) (lf 13490495621) (lf 13490495621)) (node (lf 7449944113) (lf 10737991712) (lf 7449944113) (lf 7449944113)) (lf 98967589650443)))) (node (node (node (node (lf 1597573) (lf 11543756811) (lf 1597573) (lf 1597573)) (node (lf 6644129827) (lf 954868679756480540) (lf 6644129827) (lf 6644129827)) (node (lf 40136939708425) (lf 963872583295090746) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800679) (lf 93469628776486) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 112163072041024) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 112162669690938) (lf 3288719403) (lf 3288719403)) (node (lf 8265082710607389065360) (lf 1035937873914544200) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326231) (lf 122059347443786) (lf 3326231) (lf 3326231))) (node (node (lf 117108257235091) (lf 900803493189877784) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503480342) (lf 8043618184630142189620) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999919527894007962) (lf 675616914617319436) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227975)) (node (node (lf 981886983952621706) (lf 1035940074682630168) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691405487) (lf 9150449851752004452406) (lf 106115691405487) (lf 106115691405487)) (node (lf 57731273252903) (lf 999881586957139990) (lf 57731273252903) (lf 57731273252903)) (lf 83572212072472))) (node (node (node (lf 4630683653) (lf 981883683873701940) (lf 4630683653) (lf 4630683653)) (node (lf 1482917) (lf 126457528238108) (lf 1482917) (lf 1482917)) (node (lf 127557309112456) (lf 9150485886046581620800) (lf 127557309112456) (lf 127557309112456)) (node (lf 25233924214) (lf 127554489745446) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214731789) (lf 1035937874518523976) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 112163609215048) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 136353133084792) (lf 14430134467) (lf 14430134467)) (lf 3244321)) (node (node (lf 47832447049751) (lf 981879286968041496) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953493657) (lf 7896107282434980642868) (lf 12953493657) (lf 12953493657)) (node (lf 52232909938767) (lf 855760899712466956) (lf 52232909938767) (lf 52232909938767)) (lf 3424599)) (node (node (lf 2080595991) (lf 8486511163792654336024) (lf 2080595991) (lf 2080595991)) (node (lf 12953575585) (lf 8486457137089800208438) (lf 12953575585) (lf 12953575585)) (node (lf 8121032777) (lf 792718201510559770) (lf 8121032777) (lf 8121032777)) (lf 1035911486239457304))) (node (node (node (lf 581639) (lf 900819990092513334) (lf 581639) (lf 581639)) (node (lf 1368201) (lf 1117012562409111580) (lf 1368201) (lf 1368201)) (node (lf 114912724033677) (lf 963875881829974080) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303889002688) (lf 114361021104176) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14027202705) (lf 981901276328181844) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1008922876307046484) (lf 3959857203) (lf 3959857203)) (node (lf 990909030104334484) (lf 9150621006130030886998) (lf 990909030104334484) (lf 990909030104334484)) (lf 3244337)) (node (node (lf 18143619768341) (lf 6863008534118911098904) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559963) (lf 954862085505450036) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708908190) (lf 7674566191972782178324) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3457383)) (node (node (lf 18144022470681) (lf 819754091852234780) (lf 18144022470681) (lf 18144022470681)) (node (lf 14161584323) (lf 1116992771602710582) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 91270202834976) (lf 1957999) (lf 1957999)) (lf 116553869918215))) (node (node (node (lf 221195) (lf 864793392365174842) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 1008905284121002036) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1117004871196672072) (lf 14027448523) (lf 14027448523)) (node (lf 3293449) (lf 130854635290686) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 14161240211) (lf 14161240211)) (node (lf 169328347856932) (lf 6863008549512073887796) (lf 169328347856932) (lf 169328347856932)) (node (lf 1794139) (lf 84671522357256) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 10805780617) (lf 7379562404179991855128) (lf 10805780617) (lf 10805780617)) (node (lf 1564735) (lf 7379535399074901999670) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 693636810684973078) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3219847)) (node (node (lf 123705863905425) (lf 954863182198259740) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295801989) (lf 900822188511789114) (lf 14295801989) (lf 14295801989)) (node (lf 663601) (lf 114359947362336) (lf 663601) (lf 663601)) (lf 105564659515403)))) (node (node (node (node (lf 1335443) (lf 837768490630152203) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 1035933474257109020) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 8486511182484352008250) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798647) (lf 104464745218086) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433745) (lf 963875882702389312) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1008908582655885370) (lf 3154468903) (lf 3154468903)) (node (lf 1008921229187940496) (lf 116561923784788) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3522841) (lf 130855843250256) (lf 3522841) (lf 3522841))) (node (node (lf 810731505810817156) (lf 1008889885857382424) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577388695) (lf 837768495193604148) (lf 16577388695) (lf 16577388695)) (node (lf 15101305045) (lf 720652910891106316) (lf 15101305045) (lf 15101305045)) (lf 3408201)) (node (node (lf 18143888236557) (lf 8043735262827291246616) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327646) (lf 8043681236124437119030) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 65427854647335) (lf 122055857782806) (lf 65427854647335) (lf 65427854647335)) (lf 810731505138958360))) (node (node (node (lf 11074084997) (lf 1008905281637974068) (lf 11074084997) (lf 11074084997)) (node (lf 56628540137507) (lf 981901273039798300) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416455883) (lf 981896881838440512) (lf 120410416455883) (lf 120410416455883)) (node (lf 140754200477928) (lf 96768432144426) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5435957257) (lf 109959619084299) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 1035937877001551944) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 8265123246295321624660) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3162407)) (node (node (lf 84023517546408279781031942) (lf 6715425574329711493144) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581209) (lf 9150485879449511854132) (lf 1581209) (lf 1581209)) (node (lf 69825364418591) (lf 9395814412) (lf 69825364418591) (lf 69825364418591)) (lf 3440987)) (node (node (lf 6375596055) (lf 1116976278928293912) (lf 6375596055) (lf 6375596055)) (node (lf 106115557105825) (lf 8265105215404137693238) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835915977) (lf 909811792090808346) (lf 136904835915977) (lf 136904835915977)) (lf 83571944439832))) (node (node (node (lf 1122313) (lf 954863185621057590) (lf 1122313) (lf 1122313)) (node (lf 1908901) (lf 123153758814236) (lf 1908901) (lf 1908901)) (node (lf 990906280989769868) (lf 981890280339488832) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3227907) (lf 882809985267433534) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 1117009264881107028) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 981902378054402134) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 1008926171754922074) (lf 47834326425623) (lf 47834326425623)) (lf 3391797)) (node (node (lf 1261025489527685140) (lf 7822239225953552613400) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 855787295844221098) (lf 963869284760207412) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 91269397528596) (lf 53332689952801) (lf 53332689952801)) (lf 3391859)) (node (node (lf 35736342732825) (lf 112162266054684) (lf 35736342732825) (lf 35736342732825)) (node (lf 1459212463387459588) (lf 7896071256936496496698) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826438291535) (lf 792721500045443104) (lf 69826438291535) (lf 69826438291535)) (lf 119852807454727))) (node (node (node (lf 1269899) (lf 963872583899070522) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 864791195556511798) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 8265096218100487585864) (lf 16040714443) (lf 16040714443)) (node (lf 3162383) (lf 1044942872669372484) (lf 3162383) (lf 3162383))) (node (node (lf 29138736029715) (lf 1117015860944044043) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170901) (lf 7822239241346715402292) (lf 12148170901) (lf 12148170901)) (node (lf 1558297154224275482) (lf 91268592222216) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309887)) (node (node (lf 50029859676187) (lf 8486367048604578218008) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356211759) (lf 8043618185729653817398) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564843680) (lf 90170020102166) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408255)) (node (node (lf 1008911880453079192) (lf 100064014286876) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 47834058006599) (lf 1008918479200059450) (lf 47834058006599) (lf 47834058006599)) (node (lf 811059) (lf 8781695102167609573408) (lf 811059) (lf 811059)) (lf 13691617415))))))
set_option maxRecDepth 524288 in
private def p28408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aee3bb86ba8c071d8c30146618eba180a007c661001d197e32f800e8cbb197400746598cb2003a362c0bb00a21b127a7c0551e9d3d9607080531ec93ea60d78fcc9dc702047714ed181aa3b42226c0830899025603e8094812701f4049425180ba094213bc08104ed0876040821c8297016c0a5415180b605420a9c05b02a501c602c8070812301f4048408f80fa023a0a7c05b029d053602d814c9d6f01fc75b419580fe06520c9c07f0325066603f81989d5b017475646c59f5201920b3c1c500b6059c3624fcd80ee037c0ce81888daf115c24c46738ce61d9436b82c49edb02f47b64fa586e20a2a36ac6250c7d1b3636386cc8d971b5436546ff837201541858fa48a6f14dc7c1813f0a761a5437ec6ff072514de29c85370dfa0e4a7e5c6910df53f262ab85591f8f12d428a474781aa126237fc7470dfd1c9e38087268d431dd43504fc588f6117a043c075017200c404346c78eca1af41144663801e198c3634fc381ba055c09c4fc18af61272763c0e9004903e60a080f88d0b0104763424580aa091204cc68501313efe06b847901611996332808a9f7b27bc1c18a008e2b1c543374fbb83f615ea7a7c29f1e9d3dc604c8f7102753ee618580089f6f009c045426b80ee09aa7dacf850d991a2634480989f6701440ad813a8cff19fc04c4fb19ea209127d7c17302411bf637e80988ebf1de43af86029ef3014401580649eb3056c05d8299001301447bc87470d8e090c00480051eb13de602886770d2a3de237ec6850eb21bf27d6c6910d493d7e00780991ebe1972368c7470da11c4e3b287128e3b1c0438e46658cca0262340c68101313d8604c8f6103113eae7cd83b29f533e1c0f64fa79f0a19f27d2c0e1027109ae1a5826a9f4712a429484fe9f430abc1d04f9f80f209aa7cec37d07553d6e3bf86f18ef21bc2142c07d01960a147ad4f9b8ed61c1a331c7470cc53d1e2528f468cd319a4397449f893e158a7ccc60f0c693c763bf873d8ef21cf2377cf1d0ddd1dae3b6876a8d0f1a1c04c4f978e721d4c3c1472b8ef21caa7cac2d705f13cae1d58f2b0ddd3e4e79982f69f231864298864c9f1f0b5c17b4f8d85ba0e241a7477b8efa1dec79b4f8b85ae0d3c377877d0ece18d27c0c2d71f013e2613680991ebe1b2a364c7750d911b0e3b286c29f0f1adc7c2c7650ce53db602a8f6c9f07014c04c8f71027d3e0617b8f11069d3dfe3be86ee9efb0cbc1ce4f7b9e6618d20b8c03d02e13db601480649e6b3cd431a467b8eee19ea38dc7770d951afe02a8f7a8ccb19fc3ba86788cb71afc363865b0cca19bc38d8f6c8d071a0c04c4f6d9eda01a238bc7650e2d3dee10882449ef3019400181389eef021c162867b0dab1ddc36a4f75810611dc0584f739ee202627b7cf6f01311a463b286909ee31a443b286829edf1a1476c81388db7199436d4f6d800e102a346c7750d193dae029802b0176056c7b4c0651e9b02647a6866e8d4f1d643534f678e2a1aca7aacf550d7d3d960db81389ec71dd435f46a38eee1a8a38ac7750e293d863518f5f8eee1a027aec6b303dd3d6e022808e8d8b039c0a546938d261d643624f59827201947abc68d1eab1dd4337468b8eee1a2a7a9c6650d8d3d4636380990cca1a1a0cbc07f032d3d3e10882428da70b1404c86d31e9b1dd433f4ec19d7a18ca0cdc07f03350e7e3078ec0873b0e7c055839c9e9712242db8eec9e930fa4376c52309a119ae33586ec9e233c4437745bf8b7e18fa7a3c4c51e8b1cbc31b86698cd21dc27a1cf210cdb19b43bd4f4183c2158a79fc34f0c0213fa79ec185034d3cee39782d70cd21b8c17c4f3981f605e279bc60f0c993c0678086ee9e6b0be4799c7690dbf1de436f46678ed6199c38383aa8cdb19b43b386369e63187420184e49e5f180417c4f2d8c1e18da795c66d0e053ca62b184a30e9e3c9e39684c49e4b1d44334870907593c8e25284fe9e43186c3264f1f83d20eb278ec66d0e060eb278dc7030dcf1df43734f198ac23c5e39587790e993c560f283ac8dc31b841d686670e0d3c4e3bd8f118efa1b72787c2d505f13c3628e86469e1704d418947618ec2180a784c6ad0e5b1db4396473b8e761df4354469d8cd21a72783c7410ea61bd2782c7291e071df439d4f018efa1d9a77fc6670dd60c4a77ec4e51df71ca4399c77d0e653be63568ef78eda1b8277ac6211de704d42734ef18586079c1d94eef8a3a111c22e4eed8c663bae2b0849f8ed61db43a74495892a028424f4ee98c360e0c1884ee78946130a772c01300420fe2771c21904fa09da770c16701ce047a76fcd0d0832342276ec36d06c93b6e1b8864682e30164067817100e13b663ac86928437086c305416b819e07140b581fa9daf148422f47458eea1d1276ac52108c5081604d80a5040107fe102809d03fd3b4e559836d17cd3b462b78ecf88f212721dfc3bf01a60b42766c2b10bc913ce279860509d93b2e2ba85730c8d3b162b6856b0c8d155604183d51d89154e2aa80ad0aa53b260e4856f08f2155a763c05901a210bc0384ec5889e11dc226421d843a09da761c5210c8d3b0631a8ebf8c963af63b38ebb8efa1dea75cc6130c6d3ade07b81949d6b185431b4eb3896212cc0124eb18bfa0bda757c2dd06f20d32756c21d05660942755c5291d5312a427e4ea7891232ba752c403084d) (q (ReplayFast.packedGroup 6 0x441e31684eaa20b0b9c08c830287df14b427e43e187c20fbc012510387060eb2880c07d010208ec14850ff87da10d287ec73309cd43ee0849098a1f316ec2c450f7879e3d7a87ac2370b1543ce3b486df1f2943c617c90ef8dca1dcc31b50ed85aa041c17c50eb895a43a631484f09063147c83447db87120e7a3e4c7690dbe3e3a3d7c4a509891e5e3cb87c90f3e04443d747c98212041c41847978f2e1f2408687da9e17188478550e78c4204d408484e71df61312872c4a5021a438e26290e185f2437e3728730a1bb149c27f50d98c2a436286dcd67034234e277fceff0f01436618986370cd61dca86bcda90346347286ac52d09fd434e7d38752a1a3020c04085d4a19f068469150cd9eae04e2865c145219312b427842218442182a863c73d0e9a158a862c079052e1a1a861c559013a126a860c0550412196285fc0e11ee142f615281c10d0542ee1048226a17307341ad8192a16f185c32550b581a607240584219843209da157cdef1cce394c85a81c7055d42d61e083b71c9100fe01f80708ef71dec3b350b380b613ca78ed0431d690c5e78e84fe861f0c3c2fe8316a163194432350af836e03840c450ad876e07fa157c2af07353f3e07081b71f9e04ea855c0bf08ca3dc2854c0bd00c9429e1e5865d0ce13dc60298f70a14b06dc0c48fad02753ed67da8f9ea14708447cf50a18c56182a84fc2cf06e2023414746cb852e0b143658f9e9ee7072c0778152827b06c47b9813ca13b3bdc3834f4387123d0a84dcebb0c91426625184c4a12f14c484acf912127158c848c7510f05194e3298646a11f147c268508d896a1442094c0e90325048e09480130245422e1f58588a1131aac3a6508787b6130a842c4af09a13b8e15b8ee2a107011c229908187aa0fe283fc4890ac141f62968562a0f7146c25784d2a03f111c80f507989461cac2615077895e135a83ac37d06a141ce11d8302a0db147430784470a1e41b42e744f58c5a13d226ac4ad09a941c61f684d8a0df19542bb506d8bae149c324506b85aa0e0c1895069895a134a1b7c36f0c8d419e1f8858ca0cb1bcc77b8f94a0c709cc76e50618e5a1bca82fc51d088e143a82ec72b0a62416282dc73d0a5a41663a68560a0af18b40a284eea0ab0fb42c450538a5a1402793cf270e7d118e1f58462856b0ad41d050518e9a1d3c395876b098a17ec31b504f83d215a2825d04b05f141362228024a09717f431b50498be615a2823c1d50af541161b68646a0873e6c1d65041822206aa81fcf7f0d5140f613985d0a07709cc1af503985ae0d4a81bd02f0d5940d603b8075206707940d450319f461cfc817c76b0c6d0d5616e838906a940b62528502a05701f406480b0a053147428a5027808e02427ecc0d51fb134ce05f80b5017a34ca812c40b0e2b1c5403450238d1a19e2810c0330cc93f4620b8e4e9f0300ec0484f4f8a9e12d428746c5839603bc0c946bf8a163ada2bfc57f0c8215e2345c3a903661b12253c1bd061604e208acfd1053e0844028807900523db406e866f0ce219647b186c90d163d3c35f8f9f0c3e0c2418585831f020d3c08a86f3094e1cda80fc4b50a321514287501d81d2406e0e18192a033064c0cb80f70a1d405e0578498a02b071c1014f55815607ea035c41d0b2e01ac7aa8244a0270f5c1fc500186164002808c4ad09a1403e25284fca01b08247bc8f550485402e104802b1ef2402633882298d7608a2803c3bb0c8d40160b4811ea007074c0a54f5d8d1a3d72800c0550eb61a547a98f4e9fff02d43bec0270ef93ff605a802700c93fee1a581b903110e661cc80b09ff312b47a44ff781ce054a7fac3051e9d3fce0f780890cf61ad27c3cf8703dd1df63be80649fe30b5c1a64fef8d8e19f27f6c52309a51a4e17b86df0e0a0eaa124c69304913fae76c800e9fd303243ba4fe7813e02741d04fe58512191a7f1c1d502f10ee61dc86469fc304ec7d6818a9fbf05cc0fd4fdd86920e6a7e8c0bd052e3f427edc2bd0bc93f662b782009faf039c0a54fd59f0a01927e9c1af033a00a43624fd1841600ac1368fb500c91b3610580350d993f3e7ab80649f9b082c366c6cd04d93f0e38583ac87af0f5c3054fb780ca3d5c7b24fb3857a0e8a7d8c1c703f53e2e37386dc9eef1d442b04765817200c43b24f6b8d763d6610482288efb19c433d80888ef3056c7b247778652080a3bacecb09391db638d826c8a6f070429b476580ea3dda332c0750cc91d8e02a8fb08ec318547c5465b80ae196a3aec1b11ed51d6e0d88fc28eb306c47d9475783623d623a9c0751f6d01a6028806880cb0144032406b80a201aa033c05100cd062603b818884870154121408b80ea022a136c07904d9062e03b818a831b01dc0c6440b80ae102a21ec07b0879102602b8408881f015c207440d80ae1032124c0550491091e02a8246827f014c09f413b80a604ea09ec053027904e60298138811301d404447378eda1d82386c76d0e6d1bae3b686ea8d371db434d46ab8ef21aaa32fc7650cbd1af63b286bc8cff1dd433f46598eea1962385c70d0e151bde38686f68dcb1c3437246b18e1a1ac234fc70d0d3d1d463a987508e831d4c3a047398ea61ce2397c7530e5d1abe3a986ae8e931d6c3ab47218eb61c82330c77d0cc11c0638087488d731d6435c465d8eee1972388c7770e21) (ReplayFast.packedGroup 6 0x3a342b78def02b602ec02e8e2d09060f6c12f84271c1a1c7c01582091ef21b7c33886bb04c6394c3ab8f0f044d432e31690ca9ea309a4757456da1a63de2242c4851cb239a42b68e8c9cd31df41318e529cb3106c20e878b0ada45ac74e478b9d42098c72c4485882202a404d805d00b6013c05e84850836105c20e878b0f263a0c74d8d9f1d42097c2ba84991c2637ec22b802b036245e46a347938caa029c052805b0ae215b46fb8d9d0eae0c1418583a31ce11e2e71a856d1c65121689784851d1a38342b6825f0ef912162ed86510caa12147a88209053202f43ab878b0eba1e443c985b71f323af479045db80b63652242c6510caa12147a88e69114e16dc2ed4f519d1a15c46f74e698caa029c052805b075239a41d183050eae3652734ce650ada39a22edc8a711563e6430785db1d7a1922369c59f042a01643698d0900b23b7c89d84111a1a344420984671a0e45fc12f8cfd2306017402c8cff0412344402d8cf5014e029402786550ca215c41318cf91a0606c406182990f1634141d1830504861b0c34187910f2617c41cf478b853206c4027830b0752090c3c58f50a30b1dec7cc51838b02191c8c0c17300320044180811ea2ff006c00884cf22fb14841fc46d3882202a404d86d3093144e61b68192861b104418646d38b3e085489d856f0ad6029c052805d00b601640278019002244e48ba8d0919ea33fc67c8cfd1a0e06c401c84151a22098c681829901823b14180917919da11448bd8d0b023e442c1b6807b08da0cbc369839b075234128bcc299041245e28bdc09b0022023a8bcc6650116100433e86c3048945d612f85888fe3047c3f68345065e20443f891618c2a457e7bd8f0ea27308542cf913b1d8a0c041f890ef80320044093509b88ae0a4c4054681a1de3e522cfd15f22b6104405480a50d02426c20d841d0b3e23ec8b085592271167e208805d0b3e44ac719509ba1361044054809b00b2344424e8edea1371a048af915b0152029402e80590b5e343c67f859f11f645842ac459f9e1a23f42cf859d0c661d9c84d89008d03457c20880a9013601648bc91751a0e104c3405175a2b63c3447e88d900b245e420883db22563b7c8ba5179a2b63c3447e915f082e107446c91758e2e18e28afd17522bd45de052809b02e607f28bac4830152029c02c8d090efa16f41318e530be2179474851738ed245c636f8f0ea25f0174716477d9d16109474747178ed20f4e39584ca842b35ac8b7841d1aea45bc208821522560f4620d8d70842b10448b78417083608546b98d7100b601642b78d4d1ab205e40ad85bd225d0c36054809b09310c260cf877c842b35cc41885451ae2016402d801b002215bc6b48d4d1ab205e41fc815b08ae452468a8d53033e1e52109c21504261982005c59d054e1a0c38b840f00160f4c1e88f83061a0c2431986610ecd45be02c8cee9fc7016402d8fe2a2b71574244915b082202a404d80590d031274686412d8fca079445340e38532013c3408687224e19747a9859f0b36038c07282430cc204b43b386330f71459e2008244a2b7456c2d784891b4e459a8b6c2a51f7145ae1318e56a2d30914182913ca2cf456c24484111e1a02a404d805d093a38cc12f8e11005608241318e57017a0a648b287b900ca403419f832f0cde44f47b18244a2cb016c6ce80a5013605540ad81fd1bed458e2ec8648a2bf10448af51618c5244fa8afc0a90136457a8adc489082202a404d915b22bf1274745515d8672049a8adc41d09121044054809b093a3a728acc6df05f9369e77586389a3f10448954d1b9a36369c0d08d1e9a37068c0ce8d1aa2af056c6a65155895a3fb28a9c60f0c91454622385ce827b0c2c152813ca29f0e8c733514d876e080a8a5c209224d42fe0db90bea293029400c8194a28f029c05283b5074543ce8798638a04b055c2b1400d8dc23e52002c00d000a4092096c131025a3d7a8a2c05b083636540ad8deea2873de433782410cfd1a4e16a8692a27b029402d8d9d1d160c2c2ce8e711f663a7a786cf0d22793a8e05480a500b615647518556a283017402d805919fe360c0ad8dd6a27f016c864513d8682017471a805b1b3e44ec05380a501360d141018dfb02b60cc43d0830b074639ca89dc0591a1d44e6054809b093a3a6a786c0a9014a016c2ac85570c4a3a8e25a84f09d2b006400881209d2702a404d8f0d092d38ee052809b03f938e67498e391c5e164c71d4e939d463a4c2ca8e949d47165c2ce8ea2a26f19347bbcf770f0544d61d591338e161e12416c2d5021a20b2898c6df05f120b617c8ef70e9d1f663ec882ca25f1edc3d484030f6144b602e85aaa25702a404d849ca253043484c40078cea1c6420d8409000e019a893c2990ec5196e32d82449e373c6c1d6512585d20db41b04725854e091201dc03b018e01c2389c7130e49448e229912187aa1132285c50b033504fe0db80e1027d447e02981bf0d0d44760de813e9e9f147421f8f4e9fc306dc070819d02ae3f8288dc3f70092163288cd0430c71445e3968706a22b03542bd511380b601640fc8178905b1e543d681110f391f6641687c5021a1f62416c109020e20b239dc4ff0e7606a2888c3690c8d443e256910d8c5a182a885c6551db544262fd85fd21c53b8e2ea8ee30b9d42062238460809b162c2c4804d2101))) (q (q (ReplayFast.packedGroup 6 0x674052809b00320044048845708a236ac6e1819501360044048845108ae148404780fb00b60164762850f02f2136430490730fb136ae04d8011011e06740ae80bb0052029402e805b009e0064140828906da064c6df8dab1b6636f46d78d7707963de406e8e090ce134ee0d18d3a9c2b026c008827f011d382603c82110cb934ee05b80888b3f42cc4764579814a00641ab81928aeb006c008851f22f9121602e86290b551166185875688ab056c1e8cf8700c90f0e1e19006861317642d042278cd218e2016c5d9070642da005c7310dca0bf2004c0090822006c00c80110016148428f83f9044e049c19c81208017002c00484110152026c24b8455005a089e02c8cef1ad6105c6b4402d8012104400580a90136125c32086451d26452422c852308aa120c01685272166016c02c8019002245dc74a812702aa0cf419b82270612138467a84171b1d0c2647388d50fba23b444e905103ca15a2113c0591a1237bc69f8dc301c702ec184400b801200b4293801900220f44005917701c60eec7458def084245142af8e7b0f6a133c8ae40e38a4e002c8bb82150a4e42cc02e805b090a106c7198d9d1bee056c369916a80170064008857f0a3e3eba004c02d0a4e42cc02e805b00b2089c00483d100160eec23882151a06343467a8cff018a0a64270878d04be447c67e8f530412090c182830b1a0a038c701857681c7029404d848502e64532005c00b0efa44bc293805b1d16394c6ca84690532097c70680e322ee37bc2af878f0eb9038e052809b0aee15e432a8fde8017149c859805d00b611c4098841d083638cc6ce8e5704be06fc27080bd0da638443c6815500c208248b291270aee0ff431e80e28013089c0168527082202a404d805b009e002c68f8009082e107470a859f1a9a361c6c78da10aea02f412f8ecb1afe12646be802b08ae06d48bc8d188b3f104401682270016347c0048417083a385429390b30b3e35d472d85750da63b2c0ad8dfc8b3f00b40048411044e002c68f8417083a385429390b3014a026c2cf8d630da605540ad856d03f635622cfc4e1037e104420b8527216602a404d804f0aea12642cf8fd1017a1b4c030815b04be37a47048fe922f234ea70ac527216602a404d805d00b6357c6c18e271c6e15d42708e1480130174716805b1b2a089c0048e529c2b167c24c4009805a002c68f85270012056c6b58def0aea3b2a004c299001602f401681bf1a3e149c0048fb9060a35ac73385750c8e380e05380a50caa0e8a369c471009e06fc270878d017a0a6433f8f710cde000c032400b9a3e45bc113802d0a4e016c02c85751a06342467a8471037e138436990b300b216bc3c6805d19fe016c67a8d09009e191c2b68ecb0c7a227467c88ed11e20b0c1d4800b073d1b4e01680591a12149c8b785750c8e1944701459f84be426a2bac643230215ea2b6c6550c8e0ef42bd422780b2089c67782271ad610741318d7487a345bc1e88d6a844f00b42b682270c86149c20880a9013646047e0456d8ada089a10ac131042915b632384110152026c02d8263093a126412d86510aea1b4c701859f083a115c6fe8da11c2a15b46a44e03805a149c859805b00b233d468884e11c051b4e04d84110152126402c86d31a11380e2db88ec8da7016c21184571c1a37bc6ca8d3f0adb02ec0ad856c884739ec2118e8e8b3f105c20e8e84890b149c859805b00b233e46868cf50abe138447343bb80b23422113c2bf04c608540988e68842b016476f8d108263106c20e8e9c805b10448ad82150b3e1b4c016841b082e089c09884110836105c113841d090a191c8c083ba8fe300640088373023d0eee05380a50136016c1dd825b04c638546fe8da1005602ec0ad81b100ca19d435c81ef05a20db414381291a92067c6e6456b84c63a12113d17f1d0615ac74041318da608542cf8485044e04c48c08580826308542cf86d3005a089c20b805d00b646040988de91b1e389c7e880bb02b606c43ab82991f720c148a38e60861b08443b14131842a167c369802d044e460420e805d00b604c46fe8e371b42396c05d815b03621d5c14c8fb9060a451c73a4131842a167c369802d044e460420e805d00b6006400881311afa361c6c1830104be0a646bf87f100b601746c1820901760294027801900220db4094811f1af2055403b81af1ef219bc7b191670cfd04c610a86d3230201740988e1b1bc6097c05d815b20163812098c2150da646048ad805d017a04c46eb914104be06c4701802b00ca19d435c81ef03e60e9c1d48e1f061a0db41ab917b1b62067c695430d814e029402e8129073636c41828fb682631b4c016830d089e115c7b5813100f6350a7b5c299089e04c46918d4304be11b43ae8d2682630a6405e804f004e022c33e8f850d8601940ad825f1ba208248bc81310485089e2428646805b08542cf86d3090a00b42088e8b084239ec8bf9182805b167c3698e8d090a029402e805b0ad615bc6ca8e2d1bde02ec0ad81b1005a3a3c32382271ca60a643ab8fb9060a399c1da8fb30bde3a42113c25b1c1a00ac02e8e2d00ca3dac338402d8da6016c6ca859f1d1a15bc6f7815b0176456c1138e7b005a019402d8d950ade37bc0d8815b0176017471680a7014a19d435c81f3074e098c729875707520c148a742278b5e016c6ca859f0da6) (ReplayFast.packedGroup 6 0xd1447641898012037403280fb0822016c02c82af031233e40bc81b10342119c1ff846d1a1a04ec685868f003619ec68380370f5634ec2288cec83430abc02c800901f6016c0c481790f0e33e402e8cff00ca10440d083050616341421183bb1a221054683828519da068c3ca442380b2002407d805b02f201942088d0d0826122468387b50aea380c2c043bb8362017402c8cff0152026c02782631a060a6406080990d72127405380a50aba07cc1d383a283431e1c0d8805901ba104402787a103423dbc06180b7018234346768d03050a341c20a82631a21068602e805919fe0a6468182631a220cc42db87b883130abc032800900b2068410a8d0d0826119c6838425084611540c481bd077634120c4c0dd00b2013c7b7807500f633b4685845303110eee208805900ca068468684131a0e15c42ba81b719ee15e41dd442380b201940d08d0d0012037415784670846017467f80a7014a0c1418583a31a0915c603281a100b2343400480dd055e119c2b8442580ba016467f82990849115602c84548ae3029404d842304011156062842584c6340a211c05d00b233fc02783c1076e340c6828299018a0c2c0de8f6f0f0e0cac3c441a1855e019400484110152026c0d0849c87a30ecc2b483bf8ea21c220d0c0dd014a026c02c8019002215742b790b31a1e06fc23884e104f61a5c38087dd0a8213dc0ca8cf7034213ec6768d0b08a20242157c05900ca0024052809b02aa055c67c83bf1a0e104c68681fb01f638ec2b984d9055d0efe02c800902ae33e40aa80a5013607f4208800900b2055c67c8575077e0f141de8646877f0164004815502ae33e4052809b03f50eee03280591a1a119c76f821500ba33fc00480dd0c8e098c31e85711a0642cc6878299018a06fc270878d11da23c42f88f8306160e7a1adc30b10c50a16054809b0dad09ee0df84e10275019603283bb050a394c00483bb0052176c0ac835b04f644bc7b686710d76097c7ac8e0c84f7026c008827b0121006e00d8011089e155483d83f886b7176c0ac80bd005244bc7b686710cf6022c69f408984120a643b28089074e19f435e86c32176090c17a8305068d0abe0fc83350fb1096e12d858a850b098c1e08285057e075420880a7014a026c3be835b03f605541df836d065e0aba1adc0a901361dd2157c05d00b6365469f82af1c5a02d408a42858312098c13dc77d08ae108a0c4c09b00220242032c0651bdd04560de916c80cb016c6c48065022a06c46ca41159d160eec004815d017600a424483d080cb36241dd800902ba02ec052809b00ba016c00c8011034606740328e2b1b2634f46e081b1011e064c1a48115050a09ec7058e451ef2082414f8fb4822b006405281930692016c6c9805d1c5639443b08f6d1f7219bc73286c92172428c72240658012068c1dd815d0176026c02e805b009e0044210842508aa01946c08d171b1a3664048845304c636446c2876100f611947b6866f0cee19fc36d81d90589019600c80a500120eec210842508aa064c0d180650136017400881151a5238947188091011e098c2298e191c5201ec23281891c2a0d6c7008e1d05361d720c4c26304be0a2a08ac1b1001200641dd8421084a11540ce81a302ba02ec0c48d4104c634c43b08fb91a6e42e408a8d2c88d3147422f4189814a00640ca80650776002404d80110122023c350828504f6109421084691aee114c13188831c1e391c03d81889aef109421082631cfd11a623484651106114c2868e7c9107098c74446a191061d8404d80110122029400c81950a3a06c4210815d0176114c2868e4d1cfa191c3ab855f08d23ee418286a11cbe380c3c748838ec2029400c81b10326057405d88830d421194743488380f201ec721835b1f72398a3b0c01905320a9414f8e49217238f2350c1b102ba02ec014804f1ed111560ce815d0176026c02e805b009e004468d8daf1aee36f46e280910362114c6df826300f611946db83599eda0a647a640659b12190c322858100c9062614f875c80cb36241dd800902ba02ec01480a7014a01741ac8189010a068c6d58e090f2a12247158dc1067e0cbc0328fb70cde0c2c3508e651fba42ba0c4cd8906b20eec004815d017600a405380a500ba016c02780650cde19d434686a10d7236cc0c48e2b1b2637043ad819d215e3f4c37f830506920e9c1cd8e6483130eec004815d017600a4032866f0d42016c21284890f6a0cfc19c832f068a228c41f886711fa0b5422a8d7721b206bc06f819d06f2062222ac15d017600a4032866f0d1a026c02e801101ba06c422a819d011e36bc1b684a70ec2220a6d9cd8906b20eec004815d017636ac68d8d3d036212240f74359877600240ae80bb00ba36cc6d581b106b234f46948425091235043da82631a621d5c182833f06ae0a647dc8d3686af029c052835707350d6600481a31b6636ac0d883bb02ba02ec01480a500ba006470484891c56064c1ac83571c8a399414f8fb89c1306c405d84549b57002402d8d931a2e12246d54db3814a026c00c80112272023a6d5c1a30fc1362605380a500b636ac0d881af036635dc6c48db3076a0d5c1d04db39b5606c402d81b51b2e3b1468f4dab882202a404d849d077600240ae80bb005236ac7ea86b69b5715741dd800902ba02ec0f78009077636ac0d18d3e9b57)) (q (ReplayFast.packedGroup 6 0x3ccc7cc478d8b6236243c687809c173c4c3254e098b6e18ca701c3eb21f138062ec85b1073d37062d786389b7f18dc364c7690dbe1cac3644dbda1be13126dbc22507b6163206ac0d5093936ce7c986389b5f40dc38e4dab8dc23c3a6d3c5bd0b1136661bb8f149b270f6c2644d858b7236126c8c1e5035936362e387648ebb0b2c3ae4d898c2e458a6c2c6230b493606088810d124935de8ac87689a8f130c27284130ac134f601282f10a1712e430541318262142a69dc111021a245269bc52d230934c684e83b29a5b3c0c3a54d299dee1cfa68fc0ab0405345e3b887730ea21c2c2b485f707651dee3bd8636916314c42b148838a620df40f290948fa70b2c14943ff822207941ff90988f670fac2c647ad8b7a162a3d5d11721311e8e8b98eb48f430fd43c9c23d0b191e363b58f988f17176485b4789838602c23c3c10d0222247a3bec59705091de611a858c8eeb00244144765846a163a3b0c2350b151d7611a82928eb700243e947538016132a392c00911611c760f281a68e0307a448746db83ca15a484481a68daf04440f28d588da70e247c686d19eb6192a1e3c1d506ee0f1a364cf2f09891b0e30d8f428d7f02dc7f9421581760852184c6170611001e05f80068d7b015485e46bb88f2430a350c03101151a5e28e90808d1b128c873468b81c24292135c2a104d50b460e782d08cff0e0c790467d83923f6233bc0530eb519c605a875288ab073c22a466d86e64402159c1cf0d7d0876159821c800b1674002466980ee01e481c466789020adc058465b8cd23ae22edc5b90c7d15e617b8601098515d605e80048ae30574014868a800b001432d456ba1b636ea212c425219e36a22b3c51f09a5150630e86130c3233aa098c1311dbd142e688813182621df222ac0f70a15090e10482a50485031e0638f80884712bc2884357839e04a2142c60f1d821922123c3a507460da41b24215836e056c7ae8778837711142e741a1805242a209bc27305150226023808e80cb07f488581fa80371674392400980b610440328137048e106c6ce912b00b6017409b80650012091c6c1841100b2106c6ce84171b1e10746d082631b0e0a1468c80b5005203ec2ba801b1b3e15bc0d08ec502f235f412f81a302ba1a2c6bf842308aa362c044833106ad006e208805b048e105c6c78059083636741428d1901f6006c0bc8d7d034605743ca401b8822091c02d84171b1e15d4293856d014a026c0fd805b00ba091c6c1841d1b42105c6c7825f1afe082429390b30822106c6ce82631b0e0a641428d19016a03ec00d8d9b079e11b403d8029009e05547b6866f0cfe08540dd907b229235e2123c05b00b233d210ac04f1ec609142c88403048e1e3432c8339020a0852271c52309ad103e25284c287ff1cac3a68568877719b432443598d82090a170c6670c71096e131825a85a314340ca42af9f3e1b44862427b814e026c19f82d0848f235420188dc842b20cc2018842831312fc30541378012019407d805d0312106c0ac82af026e085471982472226098c72b80bd1eda0a643378f6304be3844806820922d1091e20882af00ca062420d8417026e3a042ba805d1c660854004815904f63a6c0d0858122d60174719815901ba02f47b682990cde1a347b1825f094e3844738900d04120edc8b441a180ca106c3c98e58826f0abc004818902b2019420b802901ba03ec02e805b00b2013c0d081790f0e09ec1dd81370f6220c42a287ad0f7e1ecc25284c30e523c0c27e84ff08da0f3c0db813b0d1e1a5c351865d0e3a103c30b8585042619846eb82e11f5104de004818902b2019402c80fb00b606840bc8787083a105c02e804f07fe04dc713856b1bd23f4405d81b106b104de03283ff08060abc00480dd0312056402c80fb00b606840bc827b07761e1c208841d00ba013c1428ec509c6348c6fe8dd7016a098c6f18f6d053219bc7b1867f026e091a271c05901f6016c0bc815908aa452483d84e30f460dac3ec44e3814a00641a4819288ab016407d805b02f21e54212c1a3033a3472211c05901f6016c0bc80a500320dbc88881930f461e543ec907b0f66061486b43bb8822019420b800901f63a0c00d8285077509ee29384e121661ec20d0c2af082201940c4800902b2037407d856f216609ec00d828503421ec427083ba84f70abc2b790b3001206240ac8065083a105c02e8e271d0615ac3698fd08343002407d82af222615bc85981d50aba1044032818902b2107406e804f00360a141dd81bf08e2138413d81a10f1a227434b87010c7215042a187730e160eb41d98383070a0df405e85368777019420e8009005201747508e351a8e3a5c3c58075079e3db433790c104be384a0d0c4e103410abe004818902b2019415783bb0a4e138485981a10f610eee03282af0776062400481590836037407d805d00b6016478687b902f207542b387550e16347c10a8e33067e229c1318e571eda19bc34684a707590eee47e83bb1e190abe20880a90136127415743bb8a4e138485988e6855f00240c4815900ca107420d805b042a0abc27985271b4e1ed402e8e33067e0cbc2de8867227a23ea157c0650312106c10a841d055e100c27084e30c661dc43a885610b7a23ea157c00903120564032841d083603ec02d805911ce1ec431c81790ee207543a885688343) (ReplayFast.packedGroup 6 0x41c7ca403d807a01c27e0c5891f820f8290dc1111f29486679e92179df23e52821d0430c69485616b9213820e43c2784c4a5021213147848f3ca13b42748f145ad8a5a3c8210ec5d1043a16b28b6ccf71b7636c48b68d78a42301f40418460a41f01fc041851485cf4764173431d863a182a906c3f10b11482e3528691027d48261f38588a40f0df45875205845a09341758222a407093411151a98c1e46a2900c5270af547fe1be8956833712bc259819aa3fb08bc2c551e5894646728b1d1e518d5336631691628a83150466c51fb8a8a42328fcc5450af547de1f384b109ad47d62fe864ca3e718a428551f18b9e113c02643d581060f5253ec38306fa29f28f7c37d069d45a68ec82aaa21b11e42ac42b186f22c2a155c4b52219072e15582b10ba1052e04e916881df072c077814a87ab0f540125157a3d635648ab8ceea3db037409d51eba3d633d40ae8d7ca3d7055c0ac8cf88dc31b8417b51a98a8246a2880d1010a2947a66dc83a91b511d5e6fe8d111cb636843ab8e36a3cf186c83551e598520de45eb51e386fa0eb28f0c44b0b9d3e2e76f8f8b20d5477e31591c1a3b2182a7add1c11eb547761be8b76a3b703cc30542e78c5a142a172c2e505ce00928ecc2eb05da009275fc60f1d7d0eee30783ba9eb72f9c1c48b9686a30df43268f5b06a1475e882830305ca00928eac90111f214a447851d387c2474631684b905da182a798c4a90a723cc28e7c52705091b461be86d106a12df61be838316f947365e68eaf1839472e4a68539129547261be834ca38f0de44ba49a9935226c429c89aaa38b26d429489aea3872f741c48b8ca3830e0c1be8b84a37f2eec6078eaf18a105260a484f4a37b0df41a68f5b0c9d46ee3758780a37303ac076860aa36f02840568202a36b03dc30551b385ae0b545c051b18f923e628d7cbf9193646b61be878a99b3184466c51138c6a3e648894399872e0e628d5c4f1200613aa0b0c41702c11fee00487faa353185c66b51a7813e02741d151a5817a05648064ef38a723bca8d1d0db0c65468632a836ea33f0e0c1d54ef389523bca8cec619231a19228cdd1330c9546661c18e951c3116fe31186510b7d0c5e30c853909520c5c324519789221234058519583aa127a8c9c729098946461f184d6a31f186409a867f231b3e5c27350258ed21d9c3b8872b0e661d44812477b8c1e1dea87ed0fd0ecd0abe14b82aea3171ccc3b35189a1be13228add15b0db9461e7c582f8a30718642548539062e19328c0c2d5021a0be2849d0930c9945fe30c861b160126a62968531135145f678f909da13a0be28bdc6df0d31401e09a8621095214a47d1900709cd45e67818eaaa2ef172c36a51738a52158a870c10d21c145be16a90e4a2d702842ac4ebf9d7e18da818c6132061364e25283030b1a03ec6c95169815a125a8b3c0f3029d459625b83d8a04b426481284e6a2c712dc305515b9e0613fa82ed05d1dcd456678c840ea29f14c46c4514d87b6103a8a4c2530b55451e30b8c869e6704347995145821a1eba8a0c6590e1e0f7289ec2d5062544e631585aaa26b149c8a9512f83d20eca714c52d1c520fba7a2c6151e8a103a775ceeb0c6d44ae086898e87f3005401183f8a1ab129486a512787ca163288fc3eb2179445e30d864a82cf059c27651138c222dc2880c47d0ab11ea600487a8a1cf430c1af50db8c1e18543088bd4a1af08b42c650d38b7a18ba867c489166543167d185291c512cee2db8b3a86c701fc04083628abf379c738855f1ce5430e17782f1004942ae03d90aaa17b17242c445fb8bf6140a85dc5291c523aaa797cf2f09fd42e62988f7722a5169e315824f0b7a169a854c2d305ed4296302863ea14744d4325509b8a72454a84ace19070644d2844c0fb21e142162988284a1030fb487c50378a72192272fc4a91cbd40be0ea83aea03b146c842500b8a623d02803c70d0e7d3fce73282fc9fd31dcc75a4fdf83ca158a7eec1e1034d3f6608381df1b553f560f48fd09fa70ba48874fd1893e18da7e1c0fb1e1d3f06116858a9f73183c3088cb49f6f18a43054fb583ca440a7d9c3a306bd3ebe7758f989f570e0c3494f9f821a13127c9c10d1aed3e1e0868dbe9f0309a41484f6f83ca36aa7b6c10912a93dae87084ca9ed314c43244d47880616d46a386368ea708941ed87529a8f1dbc3a485a08cc30b5430f86608e731d4439c872f0c32128c2988d469ebb128c6de8f0e9eb318ac7604f4d821a245a743ce871d693d0e16a8f930c6d3cce87091289e531cc434f815e9e2b07940ef894e812b011404a4edf85aa0bda1cac36905d20e541b04ecb822236fa763c04501213b1615f828a9d83093c2d54dbfa21236fa6d5c3831b553a6e25e81910a213a5e2988f288b4b18a42d24e959f861e12749c23505153a2676e835f039a0652743c2d51f2539fe31485ac8fa70dc43e94e7d83ca37ea6bbcd770c6d39a62f583aa9ccb3ccc31c4e638c9217a42b04e5f8a7213f272cc08309a2134c1ea8ec69ca31bcc307902e8ca70dc43294e4d81d2047a724d01d0af5391e0f28e45891215a2721c3791e3938f600488b8912700244494e3187063c72715c185207138a639e90589c4f043416a82fa9c4b3eac31b4e198c360e0c3254e158e821e0c3244e139e223fc2707c37d1f323c047f84e0d9f2a)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc26d80a50136016c101855703d204d46be42a980d6229c78686250f3907f60f682a903fa149c03590b30f3b227429888aa8f1f3b9c3c785688aeb0de444342a98aea01ac0f481e50f2a01ac0fe82a90c1a15d40f2879d05aa43c407d8fe28f3b01ac293879d0a621faa3cec79d0f4f016c27988628f3b18b43ee45758c1a01ac68b8636878b1dc43a885f70ad10aa60fe884b0a4e01ac02d853109e620ca0fec1fd065e183431b87671d760aa41e2884b0cfe20621e2c2a900d6183431b87710ea23f7c0fe81ed00b6016410287cb02f20b5484442a983fa07b4306805b00b2208c42982d5040a3ce487841fd80d607b430680a9014a026c02e8059040607f41e280090aea1e74316889d0ab20aa23cec1ed0c620d1a2bac1fd014a0f140f6809b0406183403586370ee21d447a080090152029426d855900ba01643e882a98ef60eec15481e91bb237c467d8e2508e61df42ba43c580d607b430687a70c6e1dc43a88fdf0f2907f60f6806b0c1a22ac7ea87be83db183403581fd078a1e7443381ed067e1edc47888f90f7e12a475c90310ed21d9c3b8817b0dbe1ccc3a88ef509ce158c4378157072a3e5444648b38872173a0f6c1fd10ce1e7403583c50c1a07b43db88f111661efc75c87710ea23d043f548b3865621bc16a908920f51ede0f680a903fa02942ac8867078a0ca4004877b0c0a1ce442b8f4910b51ce602e805b1c6a0c2c6cf472586ee1dea205c6f1110d07b605481fd014a1564433879d00d60f1420581ed0c560cac02e805b00b2006400881251c6a367c6878e8d1ae605643be87b683db18c402e862f03da1c9439c83ba83db18c4317805d03da00241dd88b30e73175c2dd85a883db18c43178591074e183431b84a30ed21d9c3b890250e563aec39987510e7242647738f3722a613942b0856302220f240d9847303d9102e46c88e283db030c0f68f670815236676587ea91a706147d148c582223c3a072c0e501ba131245ac0091166228e7a488c4910f0b5c1a7483f907e1f72433c06b03fa219c337879d078a18343ee8329041a0b5441f90f090cf0f140358eb90ed21cac0fe800908e214c4337879d0c0a1fac433909911c63d24469486781f6044483d88e2907f044407d907b11a91f8625184e48f3b0f1403581fd106602a4052805b0ab2212c29887e11b2e20fc3ce81350652206241fc05d1c5e016c6cb877b06160cac40c47e180d607f4419884b0a6202a40528559078a017471a860d00ba1df4421862b10321ed426f87e10b5e16a42eb83ba8fc3016c6d285c30ee91df62ce877c8f6b1dec18590fd1d711e3e1ed848308651ba6306864d0c920c2c2ce886b0c56241235ec17b1f1919be03591d50a6214b447245578f7e14c43d843c586820f12238c8b30a6222f21e2c1fd06520cfc3dc806b001222e4306805d12120e9431785c30b52175c32487830ea23d043f243a5921214c4476420d90c614c443741fd8c0a07f41d286ed03fa002410688ae874b002410683f1115d083605480a5216647ec2ab41fd8c4a1834035805b00b2006400890b30a4e07f442283a5041a1e721d2c60d00b6016400c801108e107f685985270c521834035805b00b2006400881fd074a0f143db84719fa20754203c12702f10f168598527067e1e343df43a580d607f485985270c1a016c02c801900220554106c1250c6e46548ab41fd8152029485985570c4a026c02d805911be43bc10687b903fa455a106c6250c5a18a448290b30c0e016c02c8179076e0ef41e287e5022208341b085070c8d0dfe08884ca841b21ac48480a7014a017444383a51f2a0e2436e8d5d1aca3aec2ce90b680d71ba447e806b11ce083447d85b11202176414285272165083603588e70c52002445a85c3225901ae035820d107e0c8c433813506721ed2106c37f11f608344338009116a170c912438182ae0eb2106c37f11f601ac02e82d5001222d42e185a90bae2404106830b0701083602e837f11f6002445a85c30b52175c374820d11f90e061c088a31c3246ec774437f8dd223f4309837f080e002431a88b50ed21cac2c483db07da3b9c46c44078dd216c447e437f80120dfa1c0c06b067e0ca43da813510cd0dfe2e488b4841b3afc480406b80b636541068339107e0cbc43382d5067e228c3748155001222d467888fd0c261e3c02d805919ea3d0c86c90f1041200ac1c0837f01f601ac0bc8da103aa170c71288fb017a101c85f420d80b61ed471d8d7d041a0cd445181df0fc1083602d80590dd223f43da8cf519e238ec6be80bb23d60024309878f107e3ae48788d770ece1804106802b0e6601a4273866f1f0a11c44808f630d7a006c75f4cf180b601746c146e98dd20cc443346e98dd23c3429390b311ce04d467846e98dd233c61a287b48dd31ba419d883e8dd30cc41a088a302aa026c052820310ce0b54053805b00b224041d1861b070641ac6788d7b0dd20574898522985ba0de41885227a0f21da2912c05d227140ee1b6903aa3f70fb480e46638412198c121475d86e21d72003c467000d06c60ab81b0826f0db409b46a181721a828a1c51923f542fe02a91428a6f014c29b413d80aa04f22edc6230bb506c60d891ec9a6301dc85f42cf9a623e52164c2cf059202c2911c51f0b01438689482d721c148860258ee50241487e0ef8f08a43b) (ReplayFast.packedGroup 6 0x31a60fa854d0af526ee30a9042935309940bc4901948a04344f548fd935247144dd48fb86f23abc1d582691d8923e681483570a1d23ce05e8f7891e303ec83444278a460fc426842e785ce00920fec42703fa103a473c05111cd23b616c82f891d32ad43c58ab091cf014c02b8cf291cb0a5c04c46738ce63de2471c14509e12366296915291ab184c2948eec919b18648c6864c916b128c30c8f910a6246320cac51903291c4e1e5843d0e260f72459c4ad20d2134402587b6915712b482b48a79062147c02584d091473b9c2518efc8d130e2416e834c845308a4360447398d22f941c48b94800b11cc00240c38366030c344489d9d5e0de4795487f8a461362433d1332205214e88a8576906f20dc689483f9a2a354c0cf8d58906f35540cf8d508db300c47f786a08d731ae436c48339b0e056c6814823803e047a09dc0e1027520668dc811e8fbb088413b47d18fa2455a3edc51f0af51f46418851f03a6134c259814c8f8b147c32a86468f7f33dc0ad8d788f7333dc20e8dcc8f6f039c80247b5813a02b424c415381e6054a3d8c2dd069d1e760e781928f23074c0a846cb84161b2a3bec44f09311dde52d892103d2287a3a5c94f129614c44aa47398ca21602392c5b90b151c7e0a8814f013a004c03847198e3231944c181e114451c6638c8a5f03be26ea38cc1e903ca249237fc47508d61582374c05300aa0c52340c447205119be0b4859f81ce053a0e8c1d102a111c6086913088a3114456785b70b622adc56690f908a22b3c2db8ab707da2b141ed8471158e129e32d8ee688e3114456784a70c5211c2253c451159e16c456685af0b56094c2c5406f80de10da228c5af094e2b1c26f8acb08a229bc1a28331068224c45418aa705aa2b441c1917d0aaf041c4e444df8ca21b52253c45114de129c5628345066224c4541810d0c42137c56844a788a229bc2d784a71596194431f86050c1a189c5688567150603ec26fc2d5068a0d044988aa7026a461c83544a788a229bc568833115060b541a2834112622a9c09a838301b911f61b5830288e316c456644518b5e43d2211c47d08991036304860709dd102e2ec85b10fb510262eb839e876f112c28743a58ca218fa001d2271e59000603b800100063d821cac61b1f150d6e30d8eff1e41003e1e58039001d0aa623683cf08110a96066847708a2024400b844c849317242c542138b921d82102c40b0e09080e28d842283fb1cac38f4139a1be4262096c05b1afa13846f740dd8c323bfc7c8404f825a02a4052855900d6017402d81fd009e183c79687671d76080c2988f9122763a3471a8d9f1ae61ce415284df0efa03740de81590272084c1244203809e07f409680a9014a156441982030cde41ec46a883f1b7d080e004805d00b601647468e351b3e343c6b983bb0ef61df4239840d01ba06f40ac87191db204ea027c1fd025a02a4052855900b60164027883311da3c34337907b11aa0d143d8810d1a9a455c052809b00ba1ec4101810d076e0cb46b3835b1abd013e035805d00b6016402785310c323c3489d8e8d1c6a367c6b987910052137c0ac80dd0f7205e40ea820511be41ec47985630e9a1d2c39e8ebb04263aac7d18f91079e3fac37f420589be186429885630e9a1d2c3958ebb04263b9c7c883c91fd6129a0fec12d00b6016442581fd02f2075410283451211081600488bd11e201ac02c8eb90ed21dc439587510ac619bc83d878f11c507f6478806b014a026c02d80590f7e455c0ea82030682242475c87690ee21cac3a8912911c641ec3378562825b07b400c8011025a212c08f88f101f601ac02e805b0fd60d14484861321e23ae416982d50ee621bc385832b06423664455412d8032004409380a9014a15640f681fd0cde3c34096883311da081443182a901f63cdc8b8877e8553081439c8862840b183c07d805d00b61dec1bb832105d21a0443f412d83fa19bc78680a9014a156410282a911e602a4052855922763c3404d805b025a1ee46cf813502b621ac3bb8dfa825b01ac30c8f0d01f604b44358f0f0dba3aec78186491d560e462eb88b2825b3c3405480a50ab201ac0b9832b025a37ea154c2050c3203ec052805d00b600640088e8d1c6a367c26f87b5023e06540aa8dcb1eca1a547a9877b048635da102c6191e1a01744228837095238d43da88190f8a20dc03580a5003206546e58185103a0e5410241fd80d602a4052855900ba016c00c801103fa3c341548619072221147468e351b3e137c3da8819023e1f141958205840a39f44114391895e07b403583911e1a38f47a488cc87231864257851b0a2205ec07d80a500ba016c00c80111d1a38d46cf84df0f6a0e946d7811f032605541a490f10ef60b6c15281bd094e3f2c1c843a580ba12bc28d8511014a016c00c81930f960ba43928320855312bc45a41fd83fa01aa106cef9034d07f629884af0012228c23841ed874a07b40fe820d0152136c05285591e1a242403582a900ba016c7468e351b3e1ba43c187511fbe1f921d2c1ed03fa0aa41068f0d0152029c052805d11da18b4314886b120a24241d183831cce387c2ce85e51ced08360f681fd055201ac05380a500ba149c1d2859f0c4e188c31283a3041a23a447883831cce387c31d85971ce90e960fe806b09b60e940f681fd05520d14313806b0a62)) (q (ReplayFast.packedGroup 6 0x2e2c5d38afd13ea2de45d581110a8a15ec0ea8dd89703191491d8b8123f22c1291dc5451d4547e6022901f07b62ed47ea89faa3d71b14278501d822248ea2bacc9f14762d2c6028bb102220b541bc82f90dba1b7c7bf87050aea0eb40bd81e5228632c235ec67f23d61dfc5a286f10d7a450a802c1d523f10d4613483509c932d2451c8c03188a32bc91d8cb6844719141b9836d0c8640741f3900520d2392411191fca00b19141b9924306e241ec80291d1068d44fe90a8a149c9312d490790691c9248bc0f6c1ed227d4916813828c9d4712d484686c509d9088e25a864509a20f9c2c383f70c860db472483732486483c1b888b309da3a8c8b4834704b248bc13882230c0f181c2785243896a1ede312901120d20fdc3db84f0a48306748f1523f87b63f5291ec37d0ef5406e8a18545203615f291dc1e51bb13a8e0f68ea2a07f1c7481f92389c93450c2a28e48a4730df444352378326145291ac0f5033148ce254853909c948c61c48f20a317184c25485290c66462c2724bc58c2a183c5e2522f822e046c0124d99835e36628ddc51f23753da60f492268a8f18647b444438886151a8c8c52323210bc628c82f08a8318c42a048a7895a229a22bc0cd08ad48b628f84d89a8f184c6a34ef38c323bca2a0c60f0a8148ae17590a09b3302dc6cc5005823e048c025901c827706dc09d477d82ea3bfa23bc4770ef92a8e55190051cf5489e8f18f9b1e590f460f283d0a44b14c489b51418a6247aa7d7c5e91f5d16162c29140a4231bc43d8449f893e3ae28ffc52d226d3b3e7678479013a15628f6c5d7050947ae0f288669fef0b7478540f38a3e054c199814d01ce03cc2b3415382a63fdc2694fc18b923f028eec3eb0ecb17243b251db83be478a8eac3db21f1471e2ec9198a38b148482243af8bee0eba8ddc8ab106212b40b3465b8212196c84c5005a00a3a2a749c37105963a4a8cdc853093215da8cac111034d3a962448ea48d831b0433d86a0a31b31440888a228d2f111c47c84bd0242012c0218696a30f17542e782b70bc945ee1de81fe9f1301e47c45171865e0c8c091416782ce15ea8b1c4f101ce46aa8a9c135218d451e13a822285f70b5c17d513b830a077c1bc8f3d207e1ec23afc2dd0ebd44ce25a905ea247014c02881629fc30d6c3bf87850dbe1bc43858f9523c63f848f747c98f923cb288ccc4f066625ea88ac107021a285a047cf8f05fa041c0868a06808b3bbc2c68697008a09fc047511187d6163a79bcf3721fb1dfc79fc6f10e7a3cfa87bcd671ac635346778d5908b2357a0c9c1930332073c2874f55813e3d524f4c9e921ee04240888950a1ef268c0838b528e2b195488846cb86f20e2461c434b81820ea41a586ca85531c541544daf80f636ba87ac54b09e53a261b6827303223a22877c23b0b19431e083815f22f63c3a85fc23b1f9719147e5858c971f2df45c74d2d8ac634b427e50b78a5a431c27f50b38baa0a4423f9122a15f09cc1b682909e273b7c7898e18a13b0dcc1728302a113077c08382cea0e7077c88c4c698c86191463445ab8c1e18446718615179a093c30685bd0b5541c61b99072a0d7008400b811ea0cb042408689e6a06340a451f8107169d40a6084810d13c940962478ed4a01304447935005954610846844fef86d2064a186c29f06193f8e16a92129fb712b42134fd582223cec2654fcb87ce0fdc26791d69f5b0fa443f4fa78bae174271bce37061636827d1c2730ba93bbe22385d4811f023c0668eee92c708d43d6495992b2258c1c1838912c9198e18586629f17179423f85d49edb11042e7447d85c611f2034c2090056402403442438616090a0a5c44f02951a0e07891da854301e4150868280d302fc03442458b2e0912186c0790619031606282a7083600127b3d065110d309e09f8fad215d2e0e2d1860a95472a8c683841b1d012a8e20984171a1911ce2398c2706f22f52549c47307060df45c14a7f94fa29fc5498389156929f653e8a9106f22a8a4b1c959238e260a4acc95912c53d6e7ad91629ecb2e4c1c48be29dbb0db476e4f63989e28840888b2e9ec336044d34f439e863d844e5810d13813d86083810914e13d0e499890d0222249a7a0ced9001d3ce602181269e57012c0934edd9dba07341af49e99242290c08689e88a0f073c283819692b347fc4ac4d819b023db44f64f27894a3c9c27e4f0786fa0e0c5c04f0181ea064a77fc0d100793bf61c191dc9df32eec607837918a1305e60b8bc506f2315a77ac619228d107e20f8e8a9ddb079479e4eab895a3eda74bc4a50212131241fceb51e023aba212c425107d39f629183f1242138ee1f690109c6b147c838486790ce19fa717c07d0102190c1484e1f83d23a5a6f8cf070a05376616b909c9b5f11b487b4da582fa06047af4d1b810201fc1748edc906f346c41b4d99833e07ba50fc6410da9151e01084bb20521e74287443f94461e2c50f42f1887e151c2874191804209cc178903d0baa3b7423f819108991e4e1fb87929b2f09cc1b6813701970a4406580909af708bc8334d65846a419a1aec35d0c1535761b98231051535561be919b23c5354616d810105f108161be820523c5345e23f8fda9a273e9c338493f927e257c088891099f704244f14cf38c2a3dec76f4c7f98fe0444515445788ae409a678c1bd23d9) (ReplayFast.packedGroup 6 0x12b44538ee1053a1b943b980a71d6a1edc614429d86da3c3c053c0a7170d08560d386ad0d523bdc7818f2e830f15347aa83a10ade07540cb818718be260c0c28107242e069a0c3c1d5030e3f8490c8cc51faa0f6c76a8cac830f075425688a7106203ec77081871b76061482587b719c9061e41880fb06f248645e680a78c5a4322051c0010446136c1b9836d06e2191405185270a9a152c0cb8b3116ce213c4aa8b1f109a212c0ef8f09030a2d5c6d488a710623d542b78065023e03ec77090b50742372405980db22763cf46bc8db91b761aa414d837b1e063e0c232850081470004111837306da0dc43228643203a15ec00e81d5038a071c2068b3116ce255458f8f09030a2d5c6dd910f056100061b9836d06e200044f689d913b6028c04789ea81471914321829c811f171c26f401d90a63eea000c22306e60db41b885752422149c0008377073a00743bd8331141d0076908837106da0dcc111857500020e74293801d247a023c4188331030d023e908854d06e20db41b980010742029c051839d0c5a048c83584ad114e470200ec6450c8648442a6837106da0dcc11180011fce07ec2c083a1057a0ad427e91f5095a423c2aa85d280030db411192110a9a065c29386430c8a0dc41b9857509fa15747948581000212b484788a710621a1407d87f1023e007407380eb011e3e5436e86e50dbe3aec7bf87730e0a3cb410a87b7144108561be867f2472478c68282151b15023e26d8a01011e379c6d489251af9023e0478d0502b6362a047c3a9070620cc4f78fbf0c5a0ab419040018a9a065c29384db0246309c0478a0b14021f3450383d303b6079c25284c51ace354c7938731070a35ac372846d05f223b400082db1b5d023e09191f506fa023c6b3818702ba137c1328d04984f379c6ac8c2706fa4452794c36d044648442a681970a4e190c322837106e615d427e84db03aa15bc03280d3243e048c61391f523c60df43818e711c963aec2f8864e984f282c50383d3184e1294262812b1e51487e32284ad114e20c4770921d8f6e43243168346a423190c32288530af60194900c1c509e547d650d8a17222a3cea613ca0107a635346b38d53124b0e0c613457594b2284416b8575148e229c41880fb023e0be407386e50ee6432430686250c6e29922bacd811e7513f648e8913124a24542ba84fd23d712b43db44fd89be0df416b84fd03aa478c3818ebb0b721e2c49044fd86fa15ec29384fd0efe19fc488c331122113f648c84a50de21cf41a684fd225b09a43ebc4390ba915d648a8923053b489c91e81d52401061e52b8901148a3cec507408f8c1e18dc3b486df011e061c2ba8a06830f183c31b87730e161da437886df05ae0df47ca8e51244e48f47ce834d1d7e0434818818703ce14ec14e820b0fae3e22846c72b0f5d412e1d687050e0e1b7c3b5904aa0472d9c90f89549e773cec3d7501d8c8a190c429857b03860192106cf9503be0832480d01d120204240838b54a03b2694491811112a50ac61588b1e9fc3041c7b042ed820e0bb27dcc5b1183d3a8e15f828c9c930df45fcd1f523dd022e05b808a942b408c04548e386f21ec21f0c37d06f227fa1a8c1e523c50bb60ef8dd884470d441988ea30a8a149c1b6822306e60dc492382ed211a16bc7f088e307c230ec5fc8a3303ca4072471cc4124222ffa1f0c5af1fc23b2c50a42eda48e47ac75185450a4e0db41a8862d044612d4322920f06e60dc48fe82ed11c628547248fb90c6e1da43b886df0ea2490c5ed8979243a2c8a176d0f9214244b417683e0a48748447ef8bfea423484491e9004a3d70d4431684b511c647aa18cc31909e147ae111864524860a248f58fc7210616328f5c36d06a218b425a91eaa4870dc41b6837304460d447518527248e0cc42a28a1503fe048c31684b523d6109250aca05142a277c51d8a3905ae490a923c36d06a218b425a84f10d8a1a02921c60f247a43c45fc811114094846588923d169535560f28d54a11b28e4724cc9d16920444724501da44e401651d8ecb193d3f865918b1116962d241be91849ca3394491c4ea386a212d41b68645211a1b1427a4daba42e46525d5c11112f52e2e088891493eb171c3b046bd83d2077c50645759b7e0f4e1e98a07021a244a1e9c111020e25aa1a8c22306e60db41b886450c8627d41a886bd07a615d45888bf9140a04447b78dab200a2ffa1e9cf4f096a0f4a35ec4b517b63d3c1e9c44720be1a048c385511e023eda1a8c22306da0dc4322835113ea0dcc35e838905ba12d45c582350ec216342d783db24863c848c2877f1ec60f4c6274b8b8c4a13ac278852702560d6a35ec4b5203a311a1a8c36d06e6088c32289f506a2136c27b8ea30a4e1af45d585748d7b0de416e8fe10cfd0d464fa83790c8a0db41b9835117162d2c4ef86bd03ca149c881908d0e0a05ec9084b8b86da0dcc4fa83510c8a2e2c921c5271d452e2e1bc84b524862e2c3d852438dea1bdc37887510f0a1c1433f89ed075f07941d7856486a3191425a924324762db430d905f0d023bbc293817b06a1490e5a291f9a286151436284f2970303d491b49f586e20db41b98223170227d425a901da0be2eae7a784b50aa2111c34085cf1dc6461c7808b830b152e2e0bd868093eb2ec45c58ba715fa27d480e8b78970319143218b811762))) (q (q (ReplayFast.packedGroup 6 0xdcc1b6837100fa0a941408289050e3ce422b80cd0032036c0588295014e021c7be805100ee362c7378e411c0e398409d83cb041600ac7f540a780ee38fc7028e551c9e361c1058f410275021e05d81af075207cc33986b71afe1a4409d406786da0dc40a28169073a34546b3828105120a1c0c0405380be0554111836d06e203ec06f802902f2016c0a290d1073a021c0ce80bb00a61adc35a8f850d46019c7d480a31a72399c22b84171cc1028e1f080a31445021e03b8def1bce06e46918051054a0a04144828708ae033405882951bea37746e88de31bd20f2c236820b017a3d7a029c1af033a02ec0f7400f805e15bc00081550aba136c0538053001e3b6409d808680a71574000856f005e029c06f807702aa088c26d836d06e21adc35a86b30d221a8c09d8053033a03240a2816f073a33b468282811ff63402064ccf51a320a9414484571b3635fc6c783cb006a430412b8d82801f1574000856f005e029c0aa800f010f014c0d7819d03de0304043816f1a320a1c6c3405399f205bc6be400f8d9e037c07d802f0ade153403b800102aa157411184db06da0dc4029812b036e05e406480d3054a0a241438457065e095c1ce82150d16038c6fa8dd1001e37a2071c1ef03e203041f08e4a81a705ec1b683711a4610940f780c11a6a09e4697826b1f4234e2064c1b701f605ec0aa855d0192348c21281ef018234d413c82831a5e082c69340c981f604ac0bc81b702aa15741b68371054a0a04144828708ae0cbc12b839d042a02cc6e880e31c0902ce10582091c2d029e0aa822309b6029c09d86911db21adc05980c902ea33b414082891a02082c67e40c99a2a0a041448d610416356a059c0b3014e06dc070805300ee055406981751ab20324071c0c103dd034e67682a50512115c6858cfd001e341a064c07702f61094152828908ae35bc6ad800f1ad102ce04381751a2a0a1c6b1408799da0a1c681402f800205542ae84db010e067c0d78d990d7e1adc01780270d2204ec053c0a702d205d467a40a79a9a05bc67740878ade136c2ae808502f60554043813b1afa05bc0b48cf9084a3ffa043c08502f6055434780a70cf605d4130825d084a378c0438dd080730004111837306da0dc432288b3053a155432191bb0ade20c42ae81750071028e1c489f08073115c256815509b600e487490cb073a028c053813b19ea038c6be40a78d223b6435b86751b323ff467c40a380ca239c6918d191a8633b469c8d3f027602ec2368691022a0a846958ead1a5d00e622b83571af236a46e38d1d19ee02dc013807b19ee055426d90cb1b860e742368dbb027a0aa46d882590f7100061b8837300720002032c1b9036e362a01cc6451062229c08f80e7095a4872000c0a30002088c1b9836d0c8a190c09192110a9a152c0cb80c900b6029c6a98d6b00ee015c0328581084a3564152828105120a1c22b81af1ade35846ad8d631ad211b41e78297041600e40608da5055d019602b836d032e354c02d83710c8a3d542b7806502d640ac1d08d710166034c677856b1a2a119c6b1802703720a6c33240a786da065c1b9812306e2029c0be81851b8603f40ea8f5520560ac41d0856a81fb015c1b68373014e05f40c28797032e048c1b886450c86160421282a505020a2414380cd01620a546d48dc71b7236d46d680c1006a082c08081d701fa36ba080c0570202250c4a481d9020636ba080c057022204044bd81d91b5d05f6818899f02222532064c36d044648442a6819706e6048c00083710c8a190c0648fe707420ad40fd82bd0b02109415285d281930db411192110a9a065c2a583730246028c00083710c8a190c0be858103aa019405980cf0192034c2b581870563029c1be82b1020e2eaa158cb2912863c2459240a7814e0ab61e98940830f354c6a68d631ae233bc68a81b900a60a6c013866508ce35aa0bec36d0446065c1b981231d92109403e82a505020a241438457019a05f405881870576174a0c3c187042a36a46bc8dbb1b6a40046d8421580ee067406f8d7d1bce37d46e88de91bae014c1e580350cc5061e6ac8d531ace06066ad8d610696358a0bec12300b201743ec90f6814f041c0848b1281470dc43228643014615ec900801c8147028c000822309b60dcc1b683710c8a190c2a68197014e160410a817d030226d40c28187053a048c7f08d52853b12b484741878d0a115c67b84251a3a012c08f80db01ce35e43ac868f0cf619c20c0c1df020e317c0c28d53024612b484788a70d0a047c07387be82fb08543228643014e16041b682230a9a065c051800109b60dcc1b88da900ee06140c0817d18be26d40838d591f2a048c37184ad211e22cc34e855508ae35f40b28df51a4602d40c39089053a3e0c1828379055908563228643014e1604111836d0a9a065c051800106e60dc45f48975183a077c0838da91ab205fc09184ad211e155434284571bea33e469180b5004e061c10a42ad873a379a14ec29505360e846f34215912222344458c050cca0a548cb418788da37ba053c22306da15340cb8527014600041b983710c8a07547aa856f00ca0e8405980cf0192034c0c3888b12ea3074083821502fe029c4188d7119de15ac68a8d63181e009c14d8f2708ca1992053c00104460db4322837106e6028c2a680650192061c4ba81070246) (ReplayFast.packedGroup 6 0x1dcc0f481eb0de21d443858eaf0f620eac14b8d310a56121c2b040fd81fa0dcc1b689d906e2276c91389ec81fb0dcc00089e706e2276c0f4832f121d03de0cc80f703ad01960c380fd04460dcc0328103022a05f44f2410386e6000407e818700ca07cc0818371164a25247b48b56822b0dcc00080fd030e01940f9822302060dc41058943121e0454811420b81fa0dcc000818700ca07cc08183710212276c08a89ec83e72d44832894e80cb0cbc032416b96ae0df40b5800e80cb03f4032837313ae061c57f822316060dc40008af9160a07940818185094a42dc58541d7832e073c0a440fd81f61914834837101fa019488a81d7171a0cbc4bd41dd86a644b40ee850083e309a42ea41ef8b5e1d820eec52d18a1075e1b8822301fa044450d81d7044a162c2d781b38c7206cc3b441d786e203f408881030f92288a07ec21301f9062e3d98a32820b16ec8fe91d321f103f608182d7044607bc07e8111020a075c1be9227247a3cb42998e51022a07740f587690ee601dc0c587df0de21c2c353834d11ca3e720ebca3114b2075c2da896314c503f60f7864501f641a4081822301fa28fc52381158a5a48f207ec1ef0446191407d9069020607949138cc5020607bc0f292270446191407d906906e6061407e85b7022903f60f282d70c7236cc3b48773044a1aac378870b20660d4c1d9808501f907be32280fb20d2040c000822303de07c465f8185148107c6000864501f641a463f822302060b5c0888a5303e2075e0eb863883e316d44b18a5a83df00040818e5103de044452f41ef8206000432280fb20d2394466441d79b661da411281b38e5605be8a6858c820703ec32290690c8a0dc41b68373021e088c00081031632276458b8b1303ca12940b783db09861cac3a681b1a0fa2c7a0b7c37306da040c032806706e60db4410881d162247442c687a1045e4134771410386da0f4c1b98065065e019a032c065098219141b8836d06e6040c0878001036204440b78b188363088c1b68373141627640d88f44834308942c640658c8a0db408180fb00ca41a450340658c8a0dc41b683730206043c30a80fb0002088c8348c09180e07940d0863502060dcc1b681b30a5a01920d9c64506e20db41b98103021e17cc2b287550e1617d41d941a1820600041b6837106e619140878c0903ca1dcc385910300c905be0f28e3100c9043e07d8a01161a04448348bdc82071854111837306e20b740b781a103ae104431b87690ece1cac37381b30dd2040c088810f1652209459184a5081e380c3af83cd0b0a2cb20ebc37106e600040b781a104460b7430a86370ed21d9c3b886f10e561b9c3a886e90366040c088810f16562ca44128b21030a12942078f4b09121ec41a9875f079a14ac2978569070e085c0f18f5e83670dcc1b88a1b13b6103c0d8cdb71d0d0686000822306e205bc07d837306da191483483051896312450b81a1007106be4b18c4c8343470c296800e830f191447841838aaa173a0b7c2dd0c2a136c1bc8eb51e3a43643b4876703621bc4373868f02de3aba0c0c5f50c6905be188871b053e0844136416b96a214b45a741698baa174423f844c828b1db4347413d8e861d0437b878317f104566428a311682029c648407d80fa0a32080c3ad1f363e6207ec2691d45038e5b28f3d13d5037e6c08f61148e041c5ab40d385a60b5416b910f16e903268e890cb023d02f62d58f34817715ec0b681c50039029e0c281111b55021e2f185ce80a706148ad8f9480532dd44628b0c801f061479b4007a2322cbc62e8f631e750006003832f0001001e00086450c86003c2c081f703aa15dc2a5852706da088c634819702aa136c1b98371073a05cc0b68177106200a402980871aa633bc6a68d7102763b640038d6a810f0194433806795ee27bc0888b7a80cb2c7c5088111181d014e29384db00a6019403383791b7639c46c58d0502763b640038e6680cb0df48f18dbb1ce2362c68287050e0601dc06f8065017e1bc475d864f0c9a11ac2fe8f7105460d32033cb0b13fe04445dd40539aa6359c051837d06f206145e64029832e014c01c802913e22be45c88b8d00bf044479d4029871236ec7388d671a0a00a405f838905ba3f3c1ad4053832e2f74500887310ee2c345f081110162354c6778d4d1ae23c9c14a818302fe42aa01ccc5f166231448c68f3a805f028c7de400f80020cbc1b68223000231a40cb800f005e0a1c68e82831b5a00c40aa855d06e20e746dd80391b5206cc35f80b7084a05a40ba825522d900e60008371007100be000832f00020db41118c69032e003c6dc855d06e20e746dd802f23d200e633e8038805f136c14d8155005e36a40b9816d02ee354c6bc8cf703423d5c678402f836600ba028c22b04660092007c0010c861914007857b007305b4279402f81820b1435c81f2801f00bc2b7854b0a9a01dc01c800102aa15741118373001e0144029805f1a463564152828105120a1c79c84571bea37746e88de301b637a4105802b214e23ca02fc55d000215342a5856f005e003c029815509b606bc05d806700be346409d86950d223b647a986b70cea07cc0438d3505063de4693408786da0dc447983a91a4e34e413e8253073a34bc7fa8d2a80bf15bc000800f00be00bc2ae854d0a96014c033817900a200e40aa822309b6)) (q (ReplayFast.packedGroup 6 0xdb41b991eb000e038c0198a53197e00e460c40338c8a47ac0198a0d1812044419891b303ba0be2019c03314823cec1a2878680670614019808b020e0d144d0408b82d62ed4199820d134100ce0c284db094a0444053921b03b21b743718f031efe1abc397902d09fe48e482084c908de00cc04585430e8a19e2003c0e3001e0004111837306da0dc4322800717c6316450e8c63030a47ac625921b0222129436e86e31e061abc397902d2082132421c808507b611846204007800e088c1b8864506da0dcc0078c5d23d631245f08a1b01c600e691f8d8c800f0dc4007800713ea313c6b28c44805346e4795400781c6003c111837306da0dc400380291da60614510402986e20db41b980e30c8a00a41a28d3b1e7500a626d810f0f5e1cc4395869f0e9a00a44b2916f03d500a61998028800f130426d864500721a643a681d7060a07ac0aa8333000e3b4a0f5c1eb0e621ac43728d3b1f2a0bf4500802b12c907ae8a28b8b0f5d075e260802905ae3cec87281d71ec500a6500810f0052077686f87ae83af04441a2891480731304395873d0f5e435401c810e81fb061407e41b18b8e18fa071c7610b8e038a0b6c16d03fd038e000822306e6003c1b683710c8a06c458e89eb16ca06145978b6b03ca038c3a685650906122459f8b491ff22d54252873b010a118a071cb1d13d62d940c28b2f16d60794355873d01c63c8c07d906916a906c61b98001001e088c5b28b6b0a5a2dca0ccc6f30e5a1eba0c5cb851ede30a20c3cdd919c9060690b8eec82d73c3c78888e2822b48e438e8ce8820b08146664103a0d2331a07ec3790dde238a069c2d7133e32fc5d9837922f902fe14082890b1a420c2ea40b7940e478c5234065a11a1da2007c00f00ca02fc7ca86e50ee602dc2db8638816f003c05f80650446191405b80d3020603f40828e3b1f2a1b7c38289f3022a3c7c8658916822b0df451841059f2a1b7c38286e30d5e0d447768c910c8a38ea07ec00f00ca02fc0698f950dc61abc05b8223020a3bb407e410580ca003c6df8a27046a062a081cf950dca3fa207ecdbf1f2a1b7c3828a3f06a23312069c22306e202dc00780bf00ca191406984ad1c76109c61540d39b7e3e5436e8f7f1e060b5c6248a17030a077205bc00f017e0b5c032800104460dc432280d31866316450e88a11c76061462584a501fa2e4c7ca80a70dba1b8c7818f7f0d5e1cbc81684ff069e06ac264846f03820e1c05b902081fb0dc400080bf114a01ac0078065020a318430882d70b623cd2069c00f017e0b5c032822301a6040c0c280fc8207003c03280bf1f2a1b8c3978001044619145158a531c76290425284c907b61d92069c00f00ca02fc7ca86dd1efe000491c810301a6297a081c00f00ca02fc16b822301fb16ac87840d3801e019405f8f950dba3dfc91c86e30d5e00040d58085192a003c03280bf1f2a1b747bf82d724723c0c3228e3b200a19141f5858908c216bc21c85fb1e6902fe069836d000202fc6b28bfe81a7003c1b68001017e01946df8c08817f034c05f8065001e0db46df80fd140d034e05f836d001e01941b88dbf17b902fe1b68065001e0dc4081896317ca184406990f0805707840b2815f034e06b42b480bf0056285409f410384460db4000800f00ca040c50581150d7a244c0b587690dbe0be416a90cb13dd05ae7968a10822b0454878860f142104562fe86370ee21d4483e8a108207003c03280fd83ca03f41d98e250e0a17f489840fd8bea07941e2863881933bf45fb400f80ca0004111837306da0dc407e8103001e2c645868b1701922c4c0f2816b075a3c743848af70ea20454455416ba1962bdc1c18b1e822b149c7ef40c983ca41440d8400f8002088c1b98065001e2d840648b51022a1ca43d741158c8a0db41b98223000201941b880fd0206003c59580c9022a2d845a884a5030a3c0c7bf902d09fe238c21c8527160a05ac3b486ab035602142308b4482d705ac82b84b9108201ac7e0411596c22d44252818507b613243948f0309fe149c08a81430332354a0a1c4b9028613b20b5cb3b0c71045679584b901ce13b2064c0fd0002088c1b9800f16c206141b88b2b020619142569069023604540b587050ed20eac0648b050c2a06020b5c6f10e7a1ec41a78b050c02437482b411586f2432c582400f81fa088c1b98371001e2ca40f2922716cd003e08180fd0002088c1b9837100ca061408a81e502d6003c59287af1e0a3c8a007c37106e6019400080fd0206088c08a816b03ca003c8658af907122cc2007c37106e603f40078b3082d707940b541159e7a1ab435886af0e5a1d5438487af022a158c0b5c52d166104561a883ad07660de40b58527022905ae0b588ab161504562fb8564820703f4000822306e60dc4032836d020625044a6894f1286061438e86af0e120d444aa410386e60dc4000822306da040c58c8b0d162e1af408a874f036104561b6800106e6040c1b88b0d0d7a088c58b80650ed61a6c396863702be1ebc308812b162643ac58d410381fa0004111837306e201940818b2b16c2077c79e86af0e12478c5b6410381fa088c1b9837100ca040c5948f6916cd040e0f08f3d0d5a1ac43b58755209218e207bc0f71a9d03f6111837313ca00044f3836d13b20dc44ed84db01fa275c1bc82dd1d6a3c7486c87690ee2) (ReplayFast.packedGroup 6 0x4761df83b080d7013c035811d098208cc30a805b00b200640088e2503aa45740bc411d8672013c03584c10022006409382bf0c2a08cc02d805902f2075408e81ed025a16bc31a89bb0ed20e0c36f8f0f109507b626080110032049c02c805b02f2075408e861503da16bc31a87690dbe3c3c3f641ed8982004400c812700b2016c0bc8437086a19f41ed84f3094e202a096c05d00b208d4133411d823a04b4088884312c61fb2096c2bf00ba01643f185c304ce08d43e0411d846604742d889bb07061faa08ec233022216c44dd8383109501ae027806b068a1f941198339108a044478786dd1d7600b4484406b868a24144b18810809f07b403585270f4e013c02c811c80d7013c02c806b10c60d14435811d823a04b421b411d8c2616bc31a811d025b123c42d411d8ed21cac02c843307b63b9c42f83e910b501ae43781ed042a1e34434404f823a013c03582330f9607941a2886b025a127a0f6c34510d50476027823300d6016c02c88630f4e149c0bc8f0d01f621ac08e885f20a23f7c3e5411d823a07b2027c06b03aa013c43187a70a4e3c344358fd10c22158c434874f090a1dac6e0404f82e6075403584db047e21ac19e804e847f016475c87690ee21cac3a8917310ca41ec3c7885e8467224c02c85c9086a0fac44b422387da42f210bce9109c2368a0e4c1c91b15085602e84851cfe16bc8f6420d8b9e175415b87dc8417171482a420580fe1e220fec415083d07de7428e8f08263a720f9c185230507ae347871107b907763098bc483b33acc26b41d799b20b9a0e4ce7309c2399a0d6c5d911b1062e01082d0830f182c0c0c4bd097600920bfc5c5211502ee28c8651096a18942a280bb09dd05ae2c081c90aed051604391868277116c81341159f4611fc81e410f80da07dc06c4105880620da081c2710ba103f6040866681470274056849c805f00bc0518a1081ef3ad475e8e1881c712d427740d3826a278a05bd1d90639029e74a878a811311541ab850709a500e622f808908b900ae0008a4f005618744b18a6080570004527802b148a00e451780a714ba12243bc83db20ba2992053c37114420db450780a706fa2992053c963005629140538a57007228bc1b88a210002293c53080b701730f6c3bc40b7880616cc3228643081e228c0fe87310a4e120c2fb870b205e15f2053c039147200ac3f287e90f4219141b68443017e111c7778ed704e209bc0129197097a063c340403986e627ac51c83eb06da283c0008a4f0c8a190c2c682251fca3b8c0228f8f204a10e452b86dd22f22972019c2251f1d00ae6b28a38801f09c490140078966047a000c36d0c8a136c000800f12c6038c0038033005629745078a6105ae00e4522906901f63e5436e86e71efe029c0f48923219627f430f837911c63abc1899229027608fc1208144814f03ec6ec8a648073088c019800f0056295c25280390e5e08d4843858c8073003c019802b000e258c530836d141e1e0c8d68a648057000400782230066001c071836d005630843228039198e029c07d8102814f33740c2816b1f2a2f3c37186af1e7a077c86589b8807333740c2811124361b743718f7f0d5e0452015c2230066003c01c802b0117084c647402b846a00ac00381e501c612242b4874d0b1a1cac1ed837e807300e400381e5001e00cc1b6818501161cac3a680a71c8a2fd2053c033001e0db48ee8c02811700ac07181110f5d00e6071802b0222001c0f2800f044600cc1b691950d5a3bdc39687af2436306a015c00703ca003c111803306da00ac6618c0d030a0db40078033000e303408280e28057001c00782230066038c322802b007207940458185179641a41bc80fb0019022e83480fb207e05ac5eb40398056001c00782230066038c32290cb007226cc47881808073079408380d3030d00ae111836d0066003c60d800701c6136c322803912e6022c30082d505b20b6c08381e5016e0bf4053802b0e11029e08381e5016e0bf444288891e3e0ecc14d80a70e9a1d3c355869b034e06b40af817f017200c409f8f830a6e1a3c696843b0cb9029e0f280a680571a743578751005502de3718751014f41f4614408b820e22140f282f922fa1b8c36f869d0d5e1d4438281a7035a0ecc0bf80b9053638ec5fa8fdf02ca14ac03086648073191483480fb06da00cc007800701c6432c0c54033800e038c000822306e60db41b8864523d600cc01c808b068a07fc09180a7066202dc0698b7b1fb2303a069c107030102de09181ff0dad029e321834522ee079405380b70222034c4b3895b030a03da069c4a503ca1314395874d1c8902de1a2833112bd029e0f282d5014e03f44b540a7894a0444871408b807200cc322836d06e6258c8f5800701c60d14053808b1232244c490861f1e76044c06987290e621b9c7bf86e524523abc05b8ede81a7103c1ed8d8c81170b540f490e51486281c30f837901163c7c8be86e10de21c1c0858eaf0dd648a405bc2411f99029e053833113ed029e48890e505ae0cc44f7408b83d21c1405b4039800e00cc111864506da0dcc8f580e30072282c16b8a3f068a2474086917d06f20cc44fc40398c8a0db41b991eb000e038c00082230072301c1a2833102fa034a01cc3730c8a47ac1a2812301c60444019800703ca0dc400081ff1ab100ce11180010c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb62ca85931c391ba611b858c86f3308c632837917a11b5e04f80a10bc907f660b8b8f07122df45ef41f783ee07f474084191cf50f6622583d88d9f3d6c36590db0e2e18ca065c0cb05151b2e77c91c306fa0e0c5bd46678baa199c2e746bf9d4e31da35ec58d0502083235cc5191d350c36495893d125a24a4205830c8d6f132c56d46b5a1a202d2359c52121611a7e7388d050836399a34bc0210a36112c91b468fa1a2075a345d1010a2109de13b86708d0711142ea43a1a1a247cc1d080248cf344848c3414d854a053233acd031cae106c72946739cea38dc3ab46719f161742336c0a1230d199e15b82768ccb37f4688815b1b41118e02584628cc7357c0ac8d828243008400b81208cc3235448e460988f215ea303c3f1092917ee5fd852917fd17d691c92411f2917ce1c4878a8013419c1f88d7b047a0022120c23b224e08ec33687a1055105368fb824107ee05322f3ca3d1486100c51345d3895219822e1ce7d079b0fc421390d707990abe157866d21de41c48fb83f703a116ee21d87ac8b6b38642d4c5eb233d165e117858c8b0b078455744c787ce074220fcd3b222a25ea15ac41f16d905860b084e8815302a415a89dc82c3058426345779b420544337871f038a35d4688815d1bf913f678a84fc8aeb186491945738b7616922a6c17322f5110e28e84428a8712c48c84537a1661742297c51d0d2d14ae30a8fe286c7147447c4005854e0012157c66d055d0a561b182948a0f16f490644fd8e02279a276c2dd15f912e61b68edd1f6512de1ce8e74893f04d48f3414f829e167c259856689370b741a9448582224262239ca9308e511be30886130c2a2f020b3c54502cd0a3e147828a88db04447b5446b8b62320222bc18506a5033606684570dda0242234c2b120d1119e307864a88cb486c088813888c746e409043dd87ce0f7222ec4b30875115622a85af0b121d842d8845d07d62b3222ec5b70b622afa22ac5af1eb110ee11c822d00490c7e1f5848f0861004618f8147002110d604f80af09350ee61f283a8876b0ed41dc43dd87ee0f7220fcb1906fa2caa20ac77703be07944db428f9d8e0a3a1ddc8fd077510361f28588880f14c47ef4201814202b410043e98a32191a0a4c4b50aa205221f1c09d22d50f86257860a87bb02d415043d5a0f21dfa1e9c3db1dcd0f3e0008290824b024c09243cd8a4612c405a82b107e613621e5c559039e14521e2c60f0a5a3baa1e0c0b50562159a1dfc37d1e5a1dcc3858ebf076f17bc1d543b18be6179c85c43a9825a075a1d0c4b71f6d0e661128f80870f17d42f3909486f70e242d6852d030a43f21abc4a523123e520b3c4ad0a3e059c418434f8a42160206ec13501b90d2e28f910a867b06747c64321a286151436280e2861b0e2416e860f01ee3ad472187690ece1dcc36181b50de21b9c38584750d120c447ce80c1061903260648b8901921b2c5ec40c981920de477e8ba4863b077c863431b83c2454a181c185200d0b9e04f901685cb0b1c16680b085a307140a842c9814202b40fd42c59066378a15dc37903d23c6c7fb4085810a120c23442b581523d320ecc1df22a5002600481d881fb002407e4205801208120c3c009030d0606004818083af00240eb405180120142158c009245d02de00480b6855f002485f42a980124272152c0091f950a8e0048f74854300248ef4297801234f214ac00921cd0a0e00482c8850300241ea427b801245a2119c0090731074600482e4832b00248cb414d8012475a096c00923b1049e00490c2824b002472c40b1801202c2012c009004902d60048eb28017002c89440a9822204244a2400d83be041c00640a58636074204dd0190a25025e0c28e9720c21ec2049c3f72236135a026c5bd009901760048181076e009202dc2691f4d01667928568809f02d48068f79012e433200cc3e30dd90046341814c8013013c1a08009052a00640088283023e016414a8009009e0b2c3cc4059809e016c02c83c122ad002614a800904f60a0c140805d0136016421a80a90465017602c80a50136016c00c8011091e049c092812d012601742b991570f2a0654212405d8fb2004400c8125009e195402e805b00b2191c1de83b521ed002600485c91c7900262e48008852b0cfc027428984760a4a143c52123410a0e19a804e850309ec02c827d8b9210da13dc0091c7909e630486068013013c004833f06520cd43d48857105218547f1875a84830904181426d9d7648c2135c51b20ed09561d286050acd094e27b844c8483182426b423f846e0922119c3eb093507b616a8f3280d739e471185971cd9013e0f6804f00d6162a027c25f009e002483388ae809f013c3d480a50136016c02c8019002207ec11941ed8b9207b2119c12122ad07b602c843507d6084c3ff404f865e002402781ed068a22e20f6c339009e1dd40048857046601740f6823f116e16a42eb80f7117908fe2d88cf3042b08942c541ed8012013c42b82330c2a16bc2de8635116e1d9c75d802d117901ae11a87fa809f01ac027825f046a201c093c05921fd013e02e805b00b20064008804f06721724133827b0eca0fb4203404f814a026c0b982011c6a0754035804f00ba01641a288df024e16bc2d8826711ba258c13d412791be185411989bb0c6a0de43b9887b0e160ecc15f8137100d) (q (ReplayFast.packedGroup 6 0x5a4023c04701221b5c11b40cb86d6010400081050c62025c2c690d10f260f9c28d80cb04e211a41a340418b1a0dac1ec8631012e084c08183f91dca0bcc1ce83db061a1eb431786392026182c0e287690082011c250872b0986077424a869f18d907760828519061a16341b583d9042618e43b4872b07b6128426186f104b60a4c146864304d246fc75f91850bae149c2e78449233506260fe80c9080611ca081c1050b1a0dac31880970f5a18bc1f08103237241ea081c51b095e0f64179923704e2040c22486d71d9a4912082c36b0b1a0414000858b0f5a19e4050902702d3098c14941058b1a0dac1ec8631012e084c2c5810507f23b9417985bd031104162c683e702d2077404b858d06d60f6418686310b16084c3c983e704e2080413486330ed21bc486880250f5a19e431780a12372409c0824201a1a2009405a86310ace434c8dc410583ba19e40568201032e041414043e98c8a0a4a1eccd97008e42ba140c281069a3fc4276428197d62ffc1408f4a86d7162c2de836a87472b142078ac886e7271c54088c514d90dae2c683db061a0dcc1d1836b0a3a0f5a1d1d1a30ece3aec3b4872b0746103c5568a8915d200b457643a3a3461d9c75d83a287af111c8a891870dae11ec01c43a3950a2aa456c802d15b90de656b8ad315723a9456c4373a0ce0dae18691a30ece3aec5668ad1154e00b454143658c160f8435a867904ea02bc338401b84121b0400d436393922a9c5658e47156d0d863b9870b0ed21bc45e68c1d11f6317a0c4c62f03110cee20485d0867319541f44323881e0e241c184c317c21284836430d8b5e162a181ccdb149e30541bd8bc2860309c429b42ff85fe28f42548a3e85ff12942518a4884830904773840f14910b8e2238ee2858f16bc2c442af926227245638a8315962a5c1818ac8832b065476b42a99976330c4698cc6854b0fd42c6423f847e0092144c27101950a062fd8bfc8087365c02190ae8497348c69a8ced1a56346422c8d38800b39746818e530cea386c6998004818b352c69a8ced1a8a34fc0628d2a848327dc503883f142d06261eb8188847f06041ec42378ba202048f08024827707a409d41fb895e111c1b1907a83a312048c341a789121c4a04bc323012d05360ef81a68277077c4e7411986f23c1c7b240e983d2016204bc33501d208dc2c5826306760ce404b8f5b023230a44df8c6b17ae0b7457a8d5d04d20d343788705075a077c5324119866a0cec0748097047e1c4437482370b16098c1ed90d10672053409d84c707e2046415781d082770f6c0a681d106e60a2484185cf230e1b5c05690270276090432384631fae195c87a862e83a32bcc1d189d2829b3d6c4c08c67172e2f9c3c582dd0efe1e0439586eb1e1631546229067189e103c62e81219e9e111c8c340978242025c19a833b0e22436c11b858b0b5e18d43b9870b01d243443748339029a131c1f88119055e0d920a6c121012e0cd438890db046e162c2d786350ee61c2c3b4872b0de203a413190d1047e1ba419c814d06e60a246ae9083008e09a42e79187237e1b5c0568481204e04ec04d83e503a2364c8e6414d94fa0b1a090c097066a0cec38882370b1603a4131823f0dd20ce486d858b0b5e18d43b38ebb21a207ec26383f102320abc0a682a50c8629fc8c2878b0202149c0ea857b082904661808119024107ee0fd858b0b5e0a04125837304620a22125d0db0c6a1d9c75d824a8503436c2c585af0c6a1d9c75d90d107ea0f94154824b94fe0c343c5907313a107ee86d858b0b5e18d43b9870b07b603ec3678e69073d025e19a871121b608dc2c585af0c6a1da439586e90672025c4c181fb144604241258c5083f70cd437483db03f6092e1f88c4683f7132c6284097866a1c4411b858b01d208fc3748263012e436c2c585af0c6a1d9c75d824b055e07ea125d0db0b1616bc31a87671d76092c1b981fa849707ec14482410463420c3369026812f0cd419d871121b608dc2c585af0c6a1d9c75d80e90dd208fc19c82ff0602025a0fdca7f11d1025e2c585af012e44141f88121899a133c0fd860b0c8e18bc32b84f32476152c33c409781f60f6c91086cf0a5e1e2c21f86ef18b62f944bf8097172903a6374823708fa0cd41b582e3049608c42c585af0e220cec19c80e915ea0cd419d87110dd208c411b847d06d60b8c12583390b1616bc074812101f60f6c5798a8f005a1dfc3958acf20ce1ada090c33506760ce438886e9046e162c2d7823108fa0dac171824b156603a602590d121b618d43b9870b02422ad4074802507ca2b42074c2e306d603a41b08377058d048686d86350ece3aec02582e306d643440908281073e38641bb836101d22a0c1f280248503436c09086350ee61c2c02582e306d6175c2e7828101d20d841bb8e688243012c171836b21a212e41cf837706c203a401283e7024112e62ec8ab087472a3c1c180a703be24ea1b2ca7f058f0eb449e81df13a908c61718335046209cc09b82c70971092e8a38275049607321afc04b008640920e6c35f07460d7c0e68364894f123c21b41c58d9607f42538f5a80e301040384153838a054a0fdc0ef1fae400c10180ad0cf105ae0b581fb0b0105463c88151038a15ea263c3f7098d1c4611b87ac820b00bc06481fd020a11ca380c1810a211bbe6278e011899) (ReplayFast.packedGroup 6 0x46a4326400f85d6003a01cc0a10882123401c40079f5a0d7c0034363870a3d7a1b0c3d50a8d08ae174903a801f08ac00741cfa0be4544777868107c6073c07e433ba0be111c0e8433985d208da087c491011a0b3408742f18302417a13fc27f08c10206290920f05e202c203ec08100f9001e7a480071f5907460e885ce864711140124277896a09da077c0ef09dd06ee0dd85d104ea0092190c18521a90c06735859d1c41073613981cc85df3b7c53642e58a42442a165c5d720790abe46c839107dd08ce2238fa2822b09cc81d8115213e08ca140cc07118a282a13bd15120be175c8e7426784e640f42f181cc849b0bbc8a342498ed21dcc36f86f10e1617d2120c00106e901960328f98846309a470742218bb2351a005c10d001505062578696803312c400c40118282004202ec07f00b907760578144833304440cc40438c32489200bcd9707b2010c00b826b02cf3e8c08a844c80ff01fc041851281f31eb402040478c121602020c1dd0082011c868858d07ce0fdc096910f0a820c3431a876f0e420fb41ed80f9194e32c465a8ea518f103e60ee8041008e43442c683e707ee04b48878541061a088431a87671d760fb404b824d0462003c05a802501f231bc639914f18e903e688786350ece3aec13387710ea21da437890d10482059c15880f9049205ec91c8bff229e3002133c1671882453c621424d8a8218d43b8875106c50776020804721a216341f383f7025a443c2a0809703ba28ec1268231001e0f045a58c05242a266a126cad103bb010402390d10b1a0f9c1fb812d221e150418682210c6a1d9c75d83ed012e0774118800f078209041268beb235a31d2126c97716422f6490a8a128483090431a87730e161d9c75d876f0e921da437886df049a099c6008b470bea28da133c403235a0c245888a0512d217fc909424d97b62c8c89f8978848318d43b38ebb02cd0776020804721a216341f383f7025a443c2a0830d044218d43b38ebb07da025c5638ab704822b340ee91ad152d077631a87670e662b3420185750ed21b7c5ed8b23187e07747ca4241861a011c2c683ed008243441f383f7025a443c2a08ab7158e147c11b80250c6a1d9c3998ebb159a100c2ba8ac91b12149c74d4237849a451a118c3d90b19059e61e8ca3235a2fea023c0470a820c3431a87690e561bc40b382670442025c186858d07b20f6c2618ee70c0208c411b824114a23b2c5af42678442011c2a0830d0c6a1d9c75d81670b1a0f6464f91af187509265a2840713bd09068e4837d04d20cea11bca09018e2c52118cb27018e2862023c631008208840b38047008208840b3858d07b20cbc11881838cf20b242a5857f08f6060a118c62d06410526265840f205205f448e4047a3a2163486880010cae191c29284b505560bac0239107052605242a782e482cf025c2c683db061a18e43b4872b02cd01a620d806884430ca4020420d80b61a22100c09714dd06b624483c4818f044488486c90c65024608891891189010602080910fa63a4c4b182cb018e3ab413385c9035a08c42c641ad808202443e989631d26025c186858d04e6409c05081ad21b619e431a907b0ed203ec36f8f9501f60c348af8b7883bb03ec83d41ad96962bf4588840b168d05a673288c48123025c2c680910b1616f418691a30ed21cac1ed8167958a27241bf8a6e8123162c2de8091061a468c3b486df012e2a0c5378fc320f502462c585bd061a02448d187671d762b345648acb035a2b42048c0910b1616f4124858d008219540b38ee502d20ce428c914306d2406c3da8fee82d30104048858d0b1616f40b383db061a08020b3c65502ce05a2048c041067e0c3404b82490b1a0f6c2c585bd03ba18c4317820d044202448d14221a1a20f9c1fb84af0a360f84110823701561f7433842379e021a2a106c1dd0b1616f42c683db00820c3410682018402468a106c6310b7a18bc86883e707ee0834110c12706c9083619f82ae83bb010432a858b0b7a18c431782490b1a025c0ee83f91dca083419c851906d209dc179809f015e182c24c81450a120ef42be420d8b1a0f6c0ee858b0b7a11bc186863304031da439583a283bb18c4020858d0b1616f40b4862f0a3e1c5425783e107ee07742e882210d7a03d41018527061a2b4414285d9159907762c585bd0c6201042c681690c5e147c38a84af041a11241f085d70bca02ac780830d0406149c1428ad082d3147c1f3867902d2173c2aa842320dd05a623d848120dd02463b787210ed21cac7a184cb06f101063d6858d00820fc41b583db0b160c3486d86330ed21bc4395809b020a0244000853704d208040b484530b9e175c75f81dc840316341b581050ece3aec3b4872b00820fc41ed80970d9600bc207837f06c20c8c581409b888e454428e8fa3230e1204056809a81230c343d690db0c6218cc3b4872b0de2163402083eb07e20dac1ed8105038a024405f84530a6e173c13485d7073e07761b0840f237d02462c6836b020a0f6c3d6804107e218c40e2839d0c5e0c3486d86330ed21cac1f287a121a2096c048828d004a09a48dc82410ad648d48da410586da09cc29b4103818a032c67e820919fd032e6898ffc812316341f583f104e20c0405f828c8083025c1b582130b1a032c1fc8041020a12d41ec8ee505e6182c31480010b16))) (q (q (ReplayFast.packedGroup 6 0x39a206ccad70456332406ac37705961242065c6110b51031615682fc817f0f2c2a940b189ee1552054c123023e03b426840a38b16111c15e409d846a03e203ece9b008a3bbc13a83f500b901b6112830c80d3103421d858a809f0114777827120da0fd40c040298c4618fa008c0a9130e289c0838b34800b08d42c591dd046a419c2c6826305d602fc1cb82630b8e00140088265012e08d42c682eb06e20d1c087828d00fa00a40fa826f016100a611a858d05d619148338963012e15ec28480010c5e156c0e9802902f1004611a82630b1a0bac0008305046a163403e83e520ce1e84132825922e20274051800f004a036c008804f1a6a349c6768d2b1a320a648d2404f80d2013c67e806d1afd013e36c8d871a06056402740a39a2a178c6ad409d840e0094008809d1a4e0824695409d80d2082467e8d7f1ab601b60ac80ca80d333fc33180ca800b0e5c11a858d04c60bac03685c7046a419c2c6800123ba0dc4322807d07ca1e841328259065e45c40ff80050906028c0078371065e07fc11a906722e209942e3858d00020db41f287a10b5e0094008850922ae065c212802b1236198448f4005846a0a3403e809708be01a406c85cd12020014284800f04de009405881470bd6455c1dd80de80db171c11a90670b1a098c175828d072e258c1b8864500fa0f941ed87a1012e3ab40368207004a09941a38155013a117c2e68102813b258c11a828d1d5a47742e3837106da16bc24e80d5014613bc284819705fe1094073824b019633dc0cf8cf880db258c11a8263051a3ab4833858d05d64774322809700da028c22f85cd013a048c0aa8265000a031436c80cb19f9027611a858d04c60bac8ee89630b8e419c1b8836d07b616bc04b809d0a120bfc21286c513520d1a04ec23504c6258c2c682eb23ba027405585c720ce0e5c1ed85af038e0814284800106e20db40e2406d92c608d4131828d1d5a171c833858d05d600048ee8371072e0db403e83e507b61e842d7850904e209bc0cb802501620e6c03681c585fe07142b542ff800200ac17f846f0c661da439584c31482179c51e918b147d01b604b80e702460554036854d0496032c68186d919f90e5e11a858d04c60bac322839708b5178e36c8d6288b711047e285ce872f08d42c691dd04c60bac83380be80d3356c6b88d6b19de01a46af42eb8c8e116c149428f95e60bac6128907022a32ca0e5c1cb051d0bae67582eb0bc50de629681851e7d0bae17a83791f1e1b7c38285fb19ce32cc29082ea86f30e5c633837d0c123fc437887050bf6339c3798ef71f2a0bd4175851f06f11826112826915e60bd417586451d8a0e5c633837d07561c1436f8f9519660bd4175852306f117ee1cb8c6706a22982175c39718ce0df45b78a610a821e141758f951bb21b7436f81e51efe1c1467388871f3a05ec0c28ce1228646a42f5864a85d703ec1bc906919ae0bac29c907b19c10e5e65983970bf6309457989070f4240ec1398683024d0e5e2fd8c2515e60e5c1398670888b078422245fb99d62984579837106522f4c659809b19c20dec2898ce68beb09a43eb85028bc7025c5b745a98c3e185c5eb40f78b5203da2a3c53107621182286c5311eee151a211c50d08451726596895103d22da200ac015104515fe27b8552884f32cc6c48cb685430dd453c41bb83763fb214ace131f29099e6bd8469084d04563d0836d046609cc81e8fa30d060a540938d1720c6045476e82671d6e0a821ecc2730b1a041477783d88afb0b541c1917c8aeb16e4311914889671b7c395857c826f171c1d240418aea04dc61784b30afe31ec55d823506820104644457f826e30bc1a08c891f0e0cfc4c4457d85f218047cf4137991612cc64385d90afa2fbc09b8f13173a15fc1988c888aff12441bb857e826f15f45f784b31dea08942e490a3057e04dc55d45c987062e741bb857d17de15fe1158aba8afb12cc77a837d0afa192c3c28541145115f625985d9190d15d604b8b3687bb18ac1ee82e9202512ce4b18aba87e713846d041bb896621fc1f981ba8a9717041d245418e161b9437b85f48a5f18d47cc8611192d14969038b2089cb0e2402141f18a3a026c1eb41eb85ae06140f58199087207c41a942bd8baa077410c41eb8222061417d8d29205900de25186170a62151c1b0919d0efe1e043c1872b0e1a1d4484c84e50ac600dc33b840503d507361b6903d04e61e843418295024e0af40e645138caa3b0a284c963013513be04f809d07350abe3b487670e7a3aec15744eda36e1b5c68f85e4899b077c8e344c7932226f420189ae897311ec2f24041a0ce0102248c455073d123606f85d913d1015602a8210853f165c234908e8423084414f8f88856313441f382b087530f941fa83a888fb47f4012823d0b1511a63c980b488c714b478c87ae88c33ebc842444d8a3a194a222c44520f90ee600787790f420ee2222cf170f5d0f0628f83c1016a0f9c268443f9f2e362220ac989229e2632204c51d088e48da203c3db0b110fe677d87ae87df419c07c424f849e16f489c40198032419c22e842687c314c41eac561212236220a0c6270b723b02096c4af0a360f840a0809302590e8e1f283f5025904f61be852d0642061409e437999960444530437595b604444e9436b830a2d921b2c185110d0d7e8958b3e85d7) (ReplayFast.packedGroup 6 0x9ba1e9c0c512da420487c83d312d509de4b480a912e605bc3b38ebb12ea1e9413b896f009e24aa13bc973018a25b40b787670e663aec3b4873d12ea14e484d8f310bae25c42e78439201e141c4b540c5818a25a20b7c9751f3225ca062c973018a16bc84585b7015103167ed896b12ea25cc7cc80c50596071c13b896e818b25d44b980971f321da43958fdb12d6407c4b780c5044a05ba062c97512e601947cc87690dbe0312137cf990ed21b7c13743b98bfa0d8e22a863480db185477b876b1dbe01b431a426f80ca46c406240a984de0d7c4c78985125e245c0548ecb130d02a63d082f50012148c1f880a886bf27d449743218712445a025c04b10310afe15f8f9c853f12241f042978c2a44f211fd0d1064108de084844484630fb414f40398a4200e2004ce7d0011006673e8018838317847b6419782aa15da082c1071fb9037606e8601231d036650f906880670eec001c3310006434401980d9020a04545604105832e2b048688235064204120cbc77915810366868832905d2115411b80f9046a08e411681d700822b0c0cb85890b7a03620cbc32901f2089422a90d105d2075c02086130c6a1da436f82f705b60b6417e87730e161d9c75d876f0e920f7411883c10ff21ff45528abf125e36242ec878b02163bc40e0853d032e0d8a11bd0d105d208fc020862d23a2336421d82370b1a0fd414b423f8652434408a8455049e03641f8823195723b2c4e340d98c2618d43b38ebb21a2435c2c68239158608fc2ec8abe80674344001833105d200cc8878041087e1154309863507de1da41128239045a1b7c05a82fd01f63fb41f7823515a2151c5654033a1a20ca4174832f006618b48e882ab19b210ec2dd82370b1a0a5c1fa867901f212548db8c93186e263c35f81e91bed00ce19782f50082093c01984550a5e1da439580d9132244a464240d985ea010401984550a5e1dc43a887671d761da439580d9082a262a06cd12901b230b40f488b08067324c64c8c371906263c1af8e1e80070cc4211845f000623045188bf700663214232804115860ee463c403387de08d423e848e8007117c019823501f2419c2068655046a38bc07c839b0b1a0ee41ed80410006289c5f68249185900ce1cd83290ed21b7c1188a9500661eb2118ca95158611541188103154908c62eb85d90ba208c461a448f88aa093c297447d8ed21b7c54a8f8f08df08941f7445f97ea28bc22dc43f19062b0463b805f0a12323a21fcac11aca31da211c3290cae10fc22a840d152a108c11287ad0a5e1d9c75d8ac3154a46b455f443f8652195c560800518ed10964b1828e884746c4561440d846a001407c4405992632645fa8a2f110630da1e5cc9914623b2c64243bb87761d8454043bb974a21642d785c717463e643b487670dbe3aec5cc89f30776089454083d9009e419c5bb8b9f00be2e6a1ddc9f310b20bf407d811117360024540439b88aa3e621aec0c7021d0ad61dd82cb06ba0ad45b48b6b07362c142058b6c8777084453b82731d250e6e1948210872f06146f89074842308445b482b592c629da108c2110b620d745b542118b222cac41e8b6d0c2e0d745b591130ed21d9c3b986f11d761b9c38582b5160a386433f85d70bbe0e5c16591e31f3a3abc91481b5018208421cbd03d14ed0ad62c8835d16d6444c3b38ebb05690d764fa8a76856b2db43c58a7706ee08ac15a42b385660d72190c1d307b1068e6ba8e5b1a22352473a81a31bf90bae206847c85970b2c1758c2085970b2c0fa90bd046a0fac54b42cb8596043c5f882eb184216dc04b8b19018e2832175c9f5153d0026291800885970b2c61083ef046a2a7a165c3310596258c54f42cb8b8e0bac1a082ca85ff1a840c681a485d7307c7dc85b31842082c5f842cb823212da157c5d71b09068e0d18570855b107c4ed426f812e01920bfc3ed058d021628480848293188c2a5406580ca251c1f88779124d01960328946810b0f6c0a4406592922554032894b0c3202144a9826f0c661da43958ee70172249a042c06512aa0b2c0428945055e25440f8894b12aa25348e5843f1e61021624785c522220fac12e843280cb0194042817f128902163cf8085022a249a042c065129225544a089270002243c359894f09120ab44a6844d010a250a156d05b064101964a982eb055a255430789451c121da4395826f1292407c4a68065081e0f6c2c682351e850bae156894512aa183c4a78f4b0a4e14b4899894c8597252c30c874b129e0ab44a284891e960f544a98951055f15d4392404987da147c71a804901510ab64a391dd124d09be2db85b1128a380c4a8406780ce0bf2125c097167d08fe5528ac3073e0a1484d837d0a4e2af454a86b9047d081e084810715fd062e0c58422840b08d41ec41f58f6603e20e9cfa3045e08f40c8844b0049071e25282ae810b255425a868102f6417c29380850dea1e0c72489410466249a042d01f096a417c293868102f6111c3a886af129e13f44878565010a06a20e2c387020103b622a80ec832f10142c185a0821f043c4fa8ad6821f331c56b809d198e03645da8ad7012e2d44664861511b6043c52086350ed21d9c67986f11d7608941ec804f181232fc0a3c1851f19043e0f78ad682070df424840d9998e0ca46258cc908aa0364604837d01db12447cc87730e16)) (q (ReplayFast.packedGroup 6 0x74e117823d012e01cc08a80d503a6060402283a321420cea10cc809035201dc355807504310cb607c8104834b207c83a884c80fb041403e81a50c6d0ade04b881a834b04143078615034a21c20fdc6f10d5601dc03a8669056d035639e86f100ee01ec06a832d0cd207ea196c73d0de221f433480d483f740b444040d580ee01ec0fd407d81aa069403e41d38de201dc03c832d1036126c40f41ab9f4e192a03ec07d0ece3aec03980970356175c0e9881b109a0c8440f81151055074e03e8769065a1b7c039811507b2074c11290a91d110cb637886690dbe1aac082807700ea21443e78edf208208941f7887c839709cc08a81ca835701f43b486f106861da437886690d5601dc03a832d208206ac07d903d068f21e4004887c8687025c03b80791036213481e8355103d0cb681e87ce856f41043e7407d80ee04143b486ab00ea1fcc03e809707de1fbc4048219a0821f0a03ec7690e7a1b7c03b807b044a01f4406902d1012200410c8655102e414c40742198a460dbc76f87ee80fb1d9c75d8801020a454428e8eef0bae0adc10c807d226a205a0fdc82f205a20e20d2c32901ab1fdc0fd8105115a069406a822a834b0cb43b486f103490cb608281fb073622b20fdc32d0fee0bd442a810500e601b43798343039a22620d2c0970685041608281a5068e1fda0d2c347034a06a604b87ee834b0d241a381a900ee01d40fd879b03be041c0d286ad1dee43b419887f286931f0c1a3c9f503510d0e412866910e90cf604b882e864b025c4264317847e21e20fdc345035106ee11d87248353204c0d48509119d06a640987e7020a22a403b807511ea0cf481a88ff035603ec039807b00f206a447088310ace23bc25084b112160e5c18b88890bae06ec0b341a98fce0414454807700ea0cf40d481df0f7601cc03d902d20821d0c42386f7064a07ec46781cd11110cf6082807700f61aa4781902d0a06204c47084a9067a23bc0c188fe867b01dc03d905312150cde086810e865b025c412410586820412119c10900c90416409810505ca233a0fdc669046504161a0890b03f60cb41a081050f760cdc42388f500ee01ec829852d0e861d0437b87830cd22224194886d0c3619242eb903d1025041604b832d03f60d0447a8847121601dc03d90530e861ac408287e683f70d043f381fb0467025c42341fb902608cc0fd88e0846701dc03a90410d523dfc33488890466233a0fdc8cf046607ea196c34111fd0c9e04b8b26829f053c6ca429d8b822eda0c8d0350f8d04ee09d82b48307000414e8831114e3f6c1f38289032203ac08b91f323f2060a144d0d100a20a24012432386d62c7218cc3ed0ec9020e0418322855f443c31684ad063103c625691ab01e213c2103c93f040e27dc08689d681e303c428540a38146048a154c155026a100c6ca859f1ad50a7e7458e9f0b3a38ca10ec09716b504ee7ca82ca825b025c15a40a3895a458a021c043121a24b40f28938808704ec2c289c4806f00dc88f803700860df41c485470a62136c2ae80a309120a7c28685610bae1d3439e88d3025a0cd410e91511b0a0cb45e4421d8e7a1b7c147834922a22d945e5921b1f2a18ac10e82a901f60022096c5d7025a454462e412d8bae45446c28c5a814700dc021837d0712151c1a485310c321574051877f229e19242eb812d080a361461a412d8bae0cd48a885d104d204b40c288d30e861bdc81c8b3f1b0a2cf2096cb9f065a323a051c03700860df42a386df0e7a234c051921b1f1e0894833812d1859028e39e88d3006e010c2a383490aba028c20280c9064e1492021c5470a6218647c8877f0f061b7c37883790ea23f7c021909309120abc05180971641028e1a48335167e2ce422680a2855f221c0ce8f94825b31f4641844d157100de441812d006e0d1c1a08c2b09120abc2864037825a14c401b833d0686220c62143438416326c1a1832d132e1a345d6433d825a0ebc105833d1f221e143c1870b0ea2402c1af835118750cf6105838906fa2e9c1968c3a825b151c0968037051e0ebc19e8c9c875f14c430c83af0e9a1dfc73143af8e564754773412d8a8e23441a485310aba0d1c35f80430ac20e241be874d175e311436f873d0c560cd44698b491956486c0968c9c867b00dc1a491fb067a234c39f876b07624204147433d8a620f4c655845508c100de20885d9229e1dfc3c087830de21cac39e876b0ea2234c1d88037067a32ac8fd8c9c867b10442ec914f0efe1bc439587830ea200dc3c2870b0a620d041058c3b06fa0eba01bc531094600dc262833d0ac50d7e1a18992868f14c430c83f5068e31d42ec914f0f1a35543c18c7718561d44805834306bd0d1e1fa8347069214c430c8f4b09120a7c02188cb051e15841c4837d0e9a2eb462186df0c4e0cd45a3812d2436326a1a3c3f507ba0d1a1faca37053e28921eec531030a234c18b873d0bb21d3483f8c7487a714c45d48bfd146a0e2491887810f061dac3a8900b132a0ec41e98caa876318641d8863287a7157426d855306860e74739434799520a7c63841cb8ba219c436b81ca84ef025c5a940a3814616e40f8426f846227d4495423192e6031422a8957061a025c1128e8700c905be04b8346818b25cc495809704ee05bc3b38ebb0ed21cac062896d12ea1e940fa83d3044a25c48a782cb0462) (ReplayFast.packedGroup 6 0x458407d86e70b160e9c1ec80c90022410c14b81d5025626a21a1c225046a29b45618cf31e2617bc7d542ef837e0fbc1128097036a08d45368cf30b5e483455b404f837e025c0da86150c6e025c0da87690dbe013c112823505dd013e3b38ebb0ed21bc436f81bf012e06d41f7820d009e0dcc55c404f837e0fbc07c858d0ed21b7c0278a13118a06ba027c3db037e0fbc3b38ebb0ed21cac37890d106e20f641e5804f0a6e09a43448a0306fe2fb2106ca6d1682092c587820d0641092e8688115166506fe1258a2f08b62fd456088bb022a31da0dec1bf09c206f219ec25d04ca162a19dc239056d01ee112809700f629ba0d3c561034e403a196c09714e9087e03a87690dbe03e4112821e864b045418b43158e661b9c16a85d3026a0c542cd84e8860316bc84585b708d5069e24381a6856304448c942679d323a8427d8dcc843f0ac4537406b8392026c180806a80ff01fc380421da1a207320dac3bb15f5026e651821d036a32e45708a4d11d6045404d8325182506d657088eb04cd030670c867f08ea0e0c16a870b0dca19ac1d583ad1dbe3ba406081b5043d0c9602f8cce86031bb418041af955206bc19285d918a10c9617f80350662313a01acc5105fe12441bb803505d240ec554403585fe31442488bdd07162aa45ee82ff00ea1d9c75d87690de2314417f8455012e2c948d8822501f2383450b803505ae226c0278c491f9a115a17fcaa905f627d462742fb95520bec6268b8d113631442058bdd022a30ea17dc96315510ade15280f885633e3c54b426b92c629ba123c53921360e44754423fa3a2014210cc09716ad030e10c835880db01b4061423180da3d7a10fc06d22950866036865c842301b432c409980da02620fdc06d0d0d07ae036865e83a701b43b141bd80da3e0a0a2c6d7097211ec23b814483533dfc78181850bea40e20d2c4690562134a0c8c2511d5a087c12340bd95aa273408880bc827318d43b486df1f1e282c09c8c0682cf2a244e68cf322c2044411280fb15aa3eb407c4161846a07d20a7d0bd07d62d0a082caed020a084c648413982220bf42d58f7a820b04e46728345020904e6576809716ce29647658cc5046a0fba082c09716ce26d40828ce50272317c52c814f0c721da436f90ed06522f320a7c1050b6e339209cc09716ce041467289b50b5618dc3b487710ee61aac36f869d0e16296487681df020e354490a8e2502be0eb46bb81bd05360e4c37c86a30cf60bfa082c9b5020a334409c809716ce331408684a306622f3416a8621026a460423886e30d321cd439781608273025c5b3810519a226d409c8cdf06622f3418d8a58827304140a4833119a2338c20189b5179a04d40a74105820a26d2090c10d096504161a08c5f0b8e137c66f81e9012e2d9c1988bcd091232b400c8cc5105a15a206ac2d905ed01f630088cc80f73a1c541407982720bf2039c61b0da5011604b806500e609bc03e8225008a240417d86e30e5e248c4d281eb213226cc4d6893b096a266411e822f0d02102409080f5074101164cc892300e609bc03c8981012e01941f880451366061403d86dd1e063dfc81c8269127617541a584391372414c4df407b812e01f4112806500e601ea03ec58d07b6248c04b806500e609bc16b899920ce11b44d2407b9f1e09ba03cc9bf00f201cc11840799276025c032892300ef15043c291ad084901ce3de893b022a2662036c10500e61da4036807588aa18e2036c06d020a01d403987690c2a18d42db8817042622fa036c10500fa01d403987690c2a18d4186822500da1dfc1c18e190bae17bc81e8693035101d603682050fe501b603a888f064a01e4082807d10e23abc03686f280eb01cc3b4810500ea3e6403b807900fa041430786d100e61c142f78f9c80eb01cc3b4810500fa21447cc877f1c321c142f7919e80e7025c0398225042101ce03d810501aa01cc0e9885d0dbe01d40e9819100e6069403d81050c2a18d42d7823f2412059a0c8c82f1dbe2182039c19103a6069403e83a700e607320e9c07b0dbe04141cd83631d6221320c8c07b020a035606a86f10dbe01f403b819081ab03541b1407584221aac0e9807700ea07ea0e9c4c103a60692108c07b042106960d28218842304141868638834b04141f78225012e01ec36f81050fde3b7c17b83b90fe506460c888e30cd20ada0c8c81f1dbe214206ac6f10dbe01dc03c85fd06a60bdc40f407b812e035403d87ee81ab069403d80d50ece3aec355807d074e025c1358191042109ae139807d074e04140c18835109a184c0d58377070608ac40d41a5812e01ec378807d00ee01e40d2407b8de219a403d87f504d601ec06a832d044a419a196c6f10cd2130436f82fd01f60d1a135c07b0de219a443c407b81aa1cf436f833b06920cb411282fd05ee03ec300826b00ee01ec1a1432d867a0cb21a4c33d0676041407c86df044a3b7c3f98095020a11542c380751a910cf606a83f101aa1b7c19e822505fa03ec2a180730a46117426b43438a06203219ed06701a90cee36f80d507b2089417e82f701f60b4c0048317847e3a2206ac6f100e6086406a88c3062e045443e43178cd20cf206ac7671d7603520fdc82b20821f5206ac07b00ee1cf481682190de204140398097062e074c1ec80d503f6013c4264317812e20ac4638669062d)))) (q (q (q (ReplayFast.packedGroup 6 0x3ec04b8a7500120272097c09701b2016c59481df01462d942d586370ee61c2c3b486ab029a04bc8ed8104825f05ec04b8b17020a016c04b8b290b5618dc3b9870b075a0ddc7188b03224a29d2070c0d90146025c0aa805b02fa04bc5948b65169e077c2d5865b0c6e04143b48771244e38c4355869d029a057c0db80e124160632097c15501b2025c0be805b02660f6c09785ab020a3cb490a87690e560dfc0d78c0703be041479687730e160eb41bb852b17661da4355814d02f6449456a412f82660f6c0aa80d9012e05f409180a300b6317466181df1ed604847ea837f05aa0b6c34c873102be1ac40a681b7031a1a94348812f027d04ce05181330ef22baa099c15501b2025c0be85ab034235da06cc0a301b2295c1f78235139903660518a57012e279409c8dbf147d028e006808f0146036452a8a49080616cc2e38e8e81b3052400640a381b200340998141014620c40a481668147050400680d9012e05540a480a302cf0cc432881b1020a3f645de8bc9080618ec2d98e8e8147189419880a28283003406c810700b6052462d85c709be0cc462982a9172104ce06c800d00b6059c1988133172207b40478c5282670034047809702ce03640ef815502460cc40978141177904be0908699020e0594030815f224643ec8708f33025e04cc39882d90d6246540c686a503d60fec6b5416781b2016c0d78331176605067ec810481b30cc42e3809701b22d645818135001a1944208863f032e188c2d98b6281b3025c1988b03020a003426f805b012e2ca44f281df07061704027c0a716c50036082800d01b2016c0278be1012e2ca450d803718a6050432b8c5d1d9606bc04b8fdb026e103410f81668283016c06c89f51559036608280d9012e27940278b17001a07941be80a702032d8c4b18a7481b300340278101141604141be814114ae05a44fc817f068a24740f4857d014e03ec09c8a550b8203620bfca4905760d1448e4169809e003408081410662295a0a0c04f001a0404505810506fa3afc1df85eb05c1040608281e502d2040460d81bb1d96151c5bf8c07055e3042080c2d706fa37643708225061a04045758141195505a60f2816905ae0df40958dd90dc2044411287251982419c654416993ea2a72006c097056a016c02782cb18b2294c0828169178e0df4124800d00ea26c41998cdc82d304142a087851c32175c2e882690bd62272027c1bf02fe05a402781b5020a016c04b8b29070607948a08fb5014e2d643818b631d76170470c85d70b4906d6082816902fe013c02d85c7036a081455641b585aa07941c182150dc105a60b481b4809f05fc0b4805b012e07145948c5d17223b2c17f8137009d071608281b5038a081457541c5837606fe1028ae683770e0c0f281c4836b0814544417f840a27320b4c16905d205fc1988aea82d30ba40b4817f9a360c920b4c09714ea041457389cd1d96151c56a8fd315bd04e6083810d147d016e194805b06822bac1a0805b19560d0402d8bcb14ae025c5b28141020a186c09c414181f604440048cc282730d0404b805b16ca2f2c16a88f7022a306c1c4813904d217442eb8e0b05f104e61c4829516c9016e0a08105012e04e441d8b03013a04547968b170ed20b741c486f11d7e016c1a64139828202740b4814106e2041409c85b7058e0fac00141398c1e434408a817f044a04e20bfcf990ed21bc436f858d022a14dc134817f0d120a020bfc9f9018e2eca0b4c141026e35940b341378b6e04da0b3c0f9044a025c5a18cf3175105060a08167000616dc1968a89139a05a456a416782ce0b1c1f58ac882cf059c1964141812e06d4001817f02822a220dac5b7065a013c5444141809e29d209bc17f00050326290871481770e2418840a98dba1b7c75d8705076e192a020c39f1c1a46c42ee86cc806705940908698802332745a48a391faa300a001c09700220d040a081bb006630d4001837707060df45d08bf304562afa001c033186a00440018ba1066602a45168033036a00340648bf2800700cc61a8137190206d40018011145a04444628f5d0dc6010439780bb0f5e323209bc1bb036a00440018651006604dc302860d0c4e159c5d080fb07063c3c36e86df1d761c1432683ad0a4e07543ed4137802204dc00141bb8022000c32885db0066325a0dac033167a050600881490005032601981bf157d000e01981410192025c0018b3c828303240a08010819300441a080c91866284c5c48c39041a00443118725036a2f6401b837b008230c425a8fb70436025c17980f50d0230aa0dac0c9112a2a940e68c2a8193025c0da8b41192a08345188ba505aa23041d3801103ca2b0c63c8725022a089406486e0836b08340e58011036a06ec54041cb841a00440e58725044a092c04b8a6c84973c4c2f58faa841b00cc00889f5157d069628f81a4806700cc0e5c9f5002106fe868836d039500ce0df8ac30bb22b0c00880970b8e29b401982151e2506fe0088341154904ae8d685410f09030686782b4809f11bc679401180220c140198011012e29b41258b41009e0ca4590404f961e06fc03a87671d76040c8d685d70b4e2cf2008c1bf012e013c0da861506860c3431a87690ece1dcc3788ebb041a0044561802d805a0302008c1bf012e013c0da82ef06860c3430a86350ed21bc43b38ebb041a) (ReplayFast.packedGroup 6 0xcec868800f04f603b412781f101f210ec0048e9b153501fe03b805b00da3e643b486df009a003c14285d722a203e411282fd02220a142eb91e10f1a270c19d90d104f604ba03bc00f00b601b47cc87690e56013424289c3001e016c0368f990ed21cac0268485049e01dc00381f1139101de29c878d13a101b62db8003223e114202dc00f009a01b41128e871f0e016a036c30d0b1a028c1ed80bd000d016e548832f1279013656e805b035e01340648ac4809b016c0d78329009e089404b860f001e019c37287730c6a01341808ac4809b183c007809700b606bc194804f044a019c37287730c6a0b1c15e865500da01fc02681f9089e0d3a02dd0d1020a089407c80770b1a0e8c19d805b03ae1eb403680031e5a1d9c39981f1000e2b647988ad2820b01dc79687690dbe003c3e482f70bfe0b4c03680030676434454c80f703ae093c569822115b101de007804f044a3a1c542406da23e2b1202dc455001e481419c82691c1e2a62027c1f500b5003e0a78097009e058411a8963081a038407c8e2f026601b41528329001e1de40f883a3000e075c0b4406d840a013e03b832900ea053c04b820114d6013c1be8a6905d201b407bc275240901b604b8a71223e000c19d90d100ea1d9c75d87690e7a053c08281d70a42093c53983d700d901de100833b21a2053c04b911f0006016c2db822d1f321da43b986f10e1629c453389c1020a03dc290807714d6001c38a814714d1053e19d8097109e05f403a876914f61cac11a8779001e03e41ed83a30d1e053a0bec09714f603860b080e082d31d9c75d87690e7a091c0768b1506fa013a0b3c40f0986001c25081ce829f2d5c7738b5e80cf3b7c7c78066829b0aac0034081a266001a024c2711ddd004e0098447030201240ca808d010104e622a84911a6e175c09c41498a1e001a0a0c203000d04fe0fb80028273454400340e381c6001a09bc20f046104ce03a805a82632a8c219800281db03b44fa8aaa81db30f40988c5501da25f444f83cc8263025c5938a1918aa3b2c0d7412f849e026a080c5bf013503b650c80ed18ae3cb43b486df035e042439584c50c020be419340ed943204dc31c876918ae1b7c5558097164e041c17e8e0d044a0f645ef40d59ece0b2a045c2e9062d01fe00185b701da01ec02d8225012e000c03f81010c721da436f8f8f046a022c09783690a260354743895e825f3a1c5bd40d58c721da436f8ff301fe042c3b887510ede1c8408784890ad20574215842900ae0f241ef870f01aa0842045c6390ed21b7c0458f9319e624a2080c2250c721da436f81010c1e04bc7c98e87174d04be1128e8712b904065d88c9f1c4e266a03fc05b046a080404b805b00f608d4538805b045a08e4001809700f603b411a8639044a4344080860f00fe0414289871505c6001c7a18f46820b183c15a81c71e96001c29382f080ff148428e807f038e001a080c05b046a025c53d40ed8c6205ba070c23500b501ee02d8235003201ec02d40d98262000a05ec227081d016e0018097017a03e4868858b056e0fbc2c683e5024e031c0038115061a0f6c31c87690ece1dc43b9872b0e7a3aec3a8870b081e2a1456e805b01ee043c06481ae818f07c4777915104ea06045c140bd861a0fbc2c683db017a18e43b486f10e56028c003840f150a031c56e40a38b16028c07c40c79396051c54c40bd81f243442c582b70b1a0f941f780bd000e000c04b830d07b618e43b486f10e56103c20686430a6e09a406381ad021e0b9417d86cb009d031e5ab8a471c56303a05ec1f11dde454413885a3004a06040c380f50d01028e2de81f081331474003408b8bfa183c30a82f7161501fe31c87690dbe29dc76f835d13f5016e5428a71100a2b7402d87a280ef183c31987671d76434483684bd097616ec0f8406d848e001a02dc52d0d8614b42d688d9078a41f41c7838d0dfe122c03680990e4e1a9c7d4905309fe12ac21e40498a92063c03f4041821a162c3a98588801b16cc001400986fa01047074007800e00341a2800915d50036004800d00b6025c0248651020a295c62e8b6511ee32ac08a8077183501260248009000a32aa024c345000f0024003804513ea24da004c08b0012028c03a8105139a013c1bb837d0456282a004c0a300ea01240048105049202f446b8c0705d20c9456a40bd9d960122051c4550092002402d8a1b018e06ba045c0490012016c0458a1b05f62e4408891610b5e1d84556408b81162a240248009020a0b541c380bc811704142d5808b07060df41028b7e8117013c0f78634809f1d9c3b98ebb0e1639a42334049820a025c02d8b2900922c0c1c18e010201012604b805b165220ec08280ed14ea0df45a18115162d00260048d65001203e41178007001a265446481a480132b2400385c3126d001e006809702aa0024001804f0116001c02480f88117028c09c808a814700240018097029d022e004804f0b56000c0fa82251aed013e0048003001a016c04580a3009e171418f8aa6809f013c00480a30116000c00685c5074a189c544404f81b2077c0048003001a022c2df8105012e3f641c1804e81b32734051c0090006022c2e2876081172bac04580098146002406c823515d50366051800901c2419c655400981b2002408380e10b5611bc6bb4009812e028c5b280e1025e)) (q (ReplayFast.packedGroup 6 0x92429086550c8e0da41159047052d08ae0d8827a8197032c37381eb1e663c2c0f7829d036208aa051c0a30be6069214ec4a906290a06140825b868219541b8825b1d86058212dc0970682004c12d82490caa0a7478782f90542471419481868543025c009832903d50a7604b801306e2092432a86dd0dc63dfc3578edb05ca04bc14e8205840a021214ec365078e3cf2029c341012e004c1a082a1053a0ca429382490caa061c0b08f0f0dba3c0c1a58edb031a04bc252900f00a610e47d1808485430d040da829d86820ca414e82e500d90a7629086551db6025c1a083290a4e09240648013051e1b74063826d00fd0a5e0a6921900fd0a3e0f582f8850b025c0094281868206d2124c3410492025c19f81b280fb01f41ad427b822a052212fced104bd0926124834101f6195419f804504bf147c26c85810af61a143e84249877a1f12123c5af0152091c31183a5046d091e1f880a912c606d211cc13302910376298838301b902a6054823787da181a118c0fb045b013409984d281530fb40544203812e2cb2054c22d068a08b41a085af09be025c12a83a50c4e19bc3be860d001a026c11b80a917aa08c44de40a981f6080c03289611e1e0e0c05442038136080c09a89f5151908de4bf8b95046304d4101cd95040633d2116c00d0389007e0d880990cce072c0a4801f0f39008e3168022845701340a440038852000a113c42b000508861fe8002843f1004001421b8826000a10bc4190005084620b8002841f106c001420d8842000a031c0630005018603080028407107400142018912000a0fcc403000507de27b855a83e313dc25f40078a22001a0e5c515000d06f628b80068363111c00341ab8892001a0d0c44b000d063e0c780068323141400341818a9e001a0bfc551000d051e2a28006827b12ec0034139897a001a099c51b000d04be28c8006822b12d4003410585720642043c29d020901d686883248093434408a4035a35a0042009c1b1037a05fc08a87a100ea012401a8013056900d6003813909ee06c40de817f00920ad401a82e50396051c1be81f30342060c0978087205a10e42e785d50bae09a403986d10266185c8e881c50b7a0baa043c37d0e861d0437b878320ea47bc13485fd0355004e290844703e2110c0438012809306f40d88115027200d43d0813d006e001c0d0851d088e01240f881811f8e2e040fb413d83f204cc01a8205027200dc0d082af027a04ba0fcc035040a0dec09c413d827200d411b837b027a0114099832b028d07de25a8fb680270124009802483eb05340f280e083df0254082838900ed07b610b81ed0b260fca0f6ce2d0b2a3a3a09fc431027d07ae16b82d500f5035606a82b483af1bc436f8f8f07323fc20e7c161016e061c1bd80848023258c0e24009801200420e6c0090605011600480448397002419141c780120a820e2c009051d06fe0048426837b002453c41bb80120dd20dbc0090d7d06d60048ace83670024480402b801200aa0d8c009109106b60048cba834b002460a41a38012334a0d0c00916b9065e0048be6831b002464e418780122eba0bfc009169105f60048ca482d300246224167801232ba0b0c0091471053e0048a5c829b00244e9414780122cba09cc009163904ce0048b08825f00245aa410580122ee2081c00915b503e60048aee81c3002455940c780122bd2062c009102902f60048bce816f002465b40b5801230a2051c00919b502760048ce8812b002466640858012300a03fc009154101ee0048b8480ef0024606407580122dca036c009151d019e0048a2080bb0024507405b80122992027c00915c500d600489ea80430024527400f948a0026004802100f6002400c80f904be025c0278a6f00ea1da436f80f9044a0bf407d8009045a200c11c80b5006a025422a800f24120cbc12d833d016e07fc0d1403580ea1da436f804f0012025c01a80f9100629bc112822d04720bf41e085571261013e01a809c809b12bc003403580320022011c2e90c1500861118008801f0ca4004822300f5002600480e1065200240118161006a08d409987730e161dc434e876f0e921da436f80e1060a0c344b1800f035e0134003802121e60be42ff82db009e303c5038c0b1de2077c839878d0612057c1c2853b0379013e10280088043008c01a800901c2258c11a8021001e025c06f848d020e040c1ec8a06809b002411a850901f100d60048161046a04cc18680e112c6008400786310046269c4d189190bb2081419480c5049200d2011c00902c208d409987690e5603e40108097010a1de2010c009065e0382004c009060a0082004c00908aa008a004c0090046013403a87690e56434402d80f90b1a0e8c1ed804e80b70894011804d00ea1da439586df001e45d41ed8578809f02f40a68166809b2b74004810f158a43441948139223e0cec554837d00060414112858d0b160e8c0d68a99018e001a011ca85001e3b2c4e14009801e013402d80090652013c112802300da3e643b486df05fa04444e1402380120ca4010c04f044a3a1c007400980b6003c0368f990ed21b7c00483051dbe0894027400980da01340048007036602f41ed9174801301dc02d806d1f321da436f833b21a2003c04b851900fe149c0108009009e089421d8e9b00cd0086011802100b9002628c805b00da) (ReplayFast.packedGroup 6 0x36c0c381e300aa442405d4011a1a2163411e8075010a089411d80131f1e1b7475d80b70bd20c840c391d100a200260d0916480030f6c007801f21a2000411e823b00ea0022000c011001e00d40be8115003e000401280b707b2021401b82132106441c3ae8291030e05a40158f50806f021408a80b7037a05ec362807309ea061a008c00f003e02dc2ec8010806b003c05b818d0042128c298803507b6130c1b0872b0bd2416201ac01f031a1634112823b0026036c03c4025801e02dc0c6801f00421574012817d006a173c0e885d7006d00d60be80b70aba06ac2ac80ab006a3e9c33880378a1a0d848ea81b6806b02dc1398085006e0582012c527001e007c010855d21a200040c0817f004a06440d086470cae0a0c01a826904e6021414280b70073036c17a8009052a0f6c1c4858d047e061a01ac0b71f4a089411e823b00a201d400991d1010a3e3c0c3826d0db9009600f896303a1003e00f80210aba43443d08035001e02640d885cf0baa03240738025027203d40a4860b090202fc3149186801f007c04b801300920084022800f00ee09ec23180b4801f025c0098021009e017c37986f50e8208ac296800f03320252007c72d1dee007c04b80130092003c01c840e80bf0084022804f2176007c01a809700261e84024805f0106018400781ad06ca47440f7406180420114027809700261294714805b03520ac202fc021008a013c04b80130baa09a481c8185001e1294714805a809f011400f80970026012401084390baa09a402786f50dc640e40c284fb001e456401cc3db0b1a089401c404f808a007c010872f0ea2158429684f90ef20f6c2618094808b008488f820080733e3c13d82fc806b01143218004803f0a14010855d036a447c030801f038a031c1f083d5009e008e293852d0101007e00f832900da0b5417a81031b4e0f6c0e38f6a803f040c01080230bee025c00980e1036a053400f83ff009d008e14280e10206008401a807f004607d40dd804f0f560eca01ac0e1004207d40dd82ce805705a437b878500690086868802100560dc404b8013007201242898067021d00e6010802b04b6059a015c021036a03e408182870a42092438a8013003e01fc0098103029a013c2518dbd2435008601081b5050a06ec081801f009e00ac7ae824f00d9007e0a6802300fe017c08a801e8057008407c8285029a03840e2802b004601fc09580c6805707140da8039009e031c30e85d9230e10e40d88e5f0a723852010c28521a2022c01580c50042019e0a7805d8596032c02f80988057022c05b808502c202cc0b44021a1a2022c04680c50a421e8417a807b00ba019c015805b05ae011411a91270b1a024401283db0b9e17541ab85d704d206cc8de85270a72050c010409186fa1ecc2c6908303ae0a4c38282be808b165c1178271008901ee25287a10116434406580b5032e02e434185d10baa3e9c21c844101d6009402885970f660f6c8418091079e0a3403d81f124563b32075c11101ee36dc07540b9a1a2032c08884a50f4209c405c8439010603dc112858d07b6132404880f10e5103de17e824b0dba03c603d8f0323a2397c0d240b984e2434406587a10b9e175c0738025017203ae08884a509920244394873100f63aec37291d105f206942fe903681cf0f9413f9126811b14843d081b103ba173c2ea8271019202340c9813d004902362908139031e05240ca808d01f9032e3d0921b00be1b740d88f7f0baa09a4138903902f6032606581cb02720092062c08b012a06bc0078077016704ac008407580ea02cc7d140c3822a3eda059c1a1024d022e14282f50092022c0598049016d02ce009836d04e601242e8825302d2175c1128f13030d008e00b82850376031405982e9036a336401184a101860bf4112858d01ee0ea2061d1d1002e040c06286e30e5e13241ed843b0b1902ce142801701660534081806d018e038446283830dba1b7c75d87051cd23862059c0c3002e031c06480b3036a02040d8809902fe06047e485d503a218a415940c9820606d4064911f01f2018423140db831a04440b040c3850a005c0dd40b3825e051c2b64061840203e2022c29108a6175200bc0170b1601148aa82350501005e0229069008a005c2c384d4802f03c40229155036a0114418915501e2059c09982af002e073a022cfdb01e206d411a8fdb008a039c13c404581e2011403081830369018607880e7008a0abc0b7828f20220f9c08b811b0cae025c87582af21a2009432384f3048207440fb824d04ea062c0bf810506cd01160788061067e0112030c15500a6039c0aa8335095a0a3c049811f01d6036c145849501e206dc7088d9d0b163aac1da83c3067a09640e284f311ce07447388d0d1d160a7c72b8e330536018411085cd01660c2c06140e7a0ce039c000828081cf0a5c1f883f701ce0f9c14480f1052e0fc40da4297a0220a3e147852305010a3e267877885170c6400c8281836a03c61a28625055e03c213dc05d022201da129c58d05220a2c16690268457403c2808185001d07ae0f5857a83ef009413a85d10baa11fc12941eb808e07da065c13d0342072a051c33f00a7025c1a0801305020ca429086550c8e0da412d834100a60114124828f03d61b74373806d0456028c0e2804f1e663c2c28381ee81473aec06580a28457))) (q (q (ReplayFast.packedGroup 6 0x11ca060c05312b102f61d280008177137c00040b980a6469a05bc5bf000102d6852800081671b5400040af80a6209a056c63f000102ae31e80008153194400040a58c4e0002051c625000102763118000812b014c076409180a606ba047c05313b50236029839c8117014c596408780a62cc2042c05315f1020e00084df020100c60188228805300a44fb407f80020cc403cc07f012e020c0428079010e136c045874d0e56023c1c1803700ca36746b880e5223a02340ac86951c6634347a9824304ba3842047c00100a62be46ce8d71061638cc1a2808d80ca056412b8d0c81170004043862500ce020c2b085270a5a038a043c0530002019c04b808500f245fc0438af901da14c428684a30ac2175c3a7870d0fc2139c18387370b32361459640878002025c8bf8067010a01e41c18b010a62143425185610bae1d343a7872b0e1a130c3f0808703f23614583408780020f6c2e5813e810b021c73840838002014c033855d02da0d14029809700ba01fc0338065010a276c4eb83830105021e01b8053012e01741bb807f00ce157403290ad0106276c042c1e10212355a041c09700ce157427e805880ff025c03f8155024502062318aff00f2186c8ff407f8002025c1a2806480f7014c0ff407780a64052033c097056a00041a28067066201da03cc053035e0e0c57f407780a60194091805d1ae2042410383830559019e0008053068a0194198806709be09940918e711a1a35c48d38fb102ba37da033c001068a017419881231ce235c40528d9d00c7019408480d3040d017601489e080ab014c00089f51259012605680a1015e11e402a40278b5e091c06c4011812e0ad452f80110052240c5788cb100920172008c05314be319401b805303fe014c0008011002e1c640318067020e009c66a80790dc61a740af813500ed01e600090ed00ef0cc45e840278402041c2b480e907a21b6c3a6874f053606e435586df0d36364487682fd11da3e540b2802707261b1c37d4067937a258c49e406380a61c6400880171bde164402b84c703f2087c0838cd5040215a407483d10db61d3416082c303721b7c0fd90ed1f2a1bf2008c0190021007629882010a1a15842eb874d0b9e1cf421c8ea903610046029800104d6088c00b80630ca2147c01b806500ce1ed400e80f304be19f4008804d1dfe134405485c70cc9019e02980010a3e194439c816b019e171c06c40638002088c1a28053056a01940f081ff092a03046fb402980ce0184014806300a6043c0d781e52282425c3658ba7043a2a12031c001068a01845dd8029021e019c4d3831b043100a603080670052000404b8b5717760d1402981af03b2269a014c001068a014c000809700c206bc01485bf00c62bfc03284cd16a5018e00080530052172c2df81af00c63f6419e8061094e2e9a037c0010b96124c037406380f2268a014c053012e019c30c81af00c200a457f8065070604d40ef807d2206029c29e853f0e0e1c0c34d86eb1d76058c189830f1c32018c16f82a703a500a6000865100ee00e403c8029134501e602980010ca206bc095826f126647144c9407780a6018404b812300ce06bc7ec810700ee021c0fc8d6a80ef025c0918075176e07e40068d6c80eb0004328802880e7193c2f4856480cf0004033833113ea2a12033c06700e600dc4d34073800201cc087808f00020d144ce407380a600040d7838303ca3ed405387031d7638642eb80731b0a026a039c001068a171c2d289a280cf014c0d78067012e2d347ec8cbc80cf014c00081af03be019c1c18fd92206029c38182771d7616e470c84df0bae043c2b9806d840203a2033c00113ea2b72030c331000100ce10680328047008c24a405f8b96000202dc33705690156151800e80a70d040004033821a00ca028ce611cce0844682404380020d04021404f808a167c8b384d2808b148c28f8025000200e419e820b01b100e62e38000806f0d1400040358b820002015c26502610096000820b0929008631d8000803f0b2c15a8a4b05da3352009c9f50001004600086510e721ed40f54001812e007c4b180110002008400981c5005600943c5878502d215040b0402b803e0084102402580420004008837d02d1000600f80011aca02da00fc021036900460518001002e0094015801f002207340d14011806e004400f8035013a0804862818500b500d601b8011003e009401a80bd071207cc0a740378022000400b801f00560b2c0d280b5006b080428683912175004600890810001007e000801f2102004200fc02b004a0044000801f036e059c0428001002e05f405b84e5030d007e0e0801e8057000400c802b002240f42eb8001002e059c840817d016e06dc286402b8022000428381b4804b093c008402180320002008c0010446004200fc523002e01340d880bf003d004600080190021007e0d8800e80230cfc0e28001002e014c24a81b71d1607e40be400f809a08e2004c3f91de5000600f8021001e063405b80010a5a00241ed840f0e523aec4b181be801302dc296858d044a08ec0098009010a3e8c0b084392011002679d8f8f02261b743718f030e5e1d440d3840e8003003c05b818d003e0084868803502fa00042c68225047a08ec03a8013010a0b5c7c786dd0dc61b9c3a880110ac215a42998535001201448e881610072) (ReplayFast.packedGroup 6 0x29ba000c00514f60004241858b04ba0362000c00f000a002400b80a90aba019c0078589000205148f84017801e0ad4100904f0e9a1cac5388407099500260078061000a02bc0438009056a080403f8081092a01a400e8095002203f40454011827202640618da701ea113c0e54009801e0014043809100c202140aa80a90176025409a8009025e006400580010115002e0fc8d94800b003c002804101210016009801700220014030800a803302a40a8400b950e08540054017800a018400ac00f0051004605d8011000a01840098a8a80230014007806100221c1409080288023003c030802902420442003c115018e19040034005801e001404882d5080e3daa002cf0f0dbe1c1436e8ebb0b6a003c00280111e1e1b7c38286e30ea232f405d8105021d00460078f0f0dba1b9c09a91e7063a291a002cf0f0dc61cbc36f87050ea21b7475d912900220054054800480233c3c36e8ebb0dc61d4436f870505aa3dac1ed80bb217a0042003c0a301de001a008c0170b6a004200bc1e90066413a002c5b5194e00145724015820a16d466a400f815600e407582230156003c28f802f008e04ec00b849901ae005200bc02f001e04ec015908f0a3e02ac023844f230d005601c802f001e02f40528017019219bc09d802b211e091c01b86850446025c28f80150156011c24c82e701720944339400f8056003c00c81750201006600c8223001e007c130801a803f00ac3be80d10d0a138c24b401b801e088c12e803b003e02ac00d804307d2411200dc00f0446097401d802f003600946e78de11bda348412b8020804b088c01782170bf2377a00dc00f0446097401d8019005e00e46fc8df31bca374c692821b1bd601c412b809f1bb6006c2f28dfe8043375414c82090062091200cc223001e00e40508037007e01c42c7400f806e005c04b800f0056011404984d30afe39340228223001e00ac01c84d101b2009c0128266801f00ac01c801f026600d40a0800f004200640928437086a03b2010c021007900962278024804300e4010403d8072036201ac039006a012413e80d8806b005c1f18019044600e424b80d8805f00ac02284d10096134a015c039015602d2010d20d0049007e0308037003e00842ae807a8043088c00f855d0156005c0228021015a181404e84d30cde00ac06c817504ae00f404f80a107c61794035402b81560084056809d008a1814268808d002e091c73a80e71d1d0086010801f0aba00ac0468017005e15fc11b855e805f011400f855d011a005c026822d04ca03c405f8141001e052c094402b802e00ac116866f04ca00d2015c265003e005c06985290aba15fc6fd802b1ae6343c0ae80c102f23dcc6e5819d005d00ae00b866f04ca367c687815b00550086022801f0aba023400b84d1009a09942bf805101a614a46878e8304223a3200fc017003e036c010813b009e0354337877d00be00d60698037006a098c12c80c1018a039c16281231bde365422c8e2c80bf007c06d80210276013c00b851f01ee02ac0568605013a423c04980e7048e37cc066802f011235040cf8dc4809f007c06d8021027602ac00b805f015a0324302866f211e091c21786650055008600f80db0a3e02ac010811909a2181402f80ac8043007c06d80ab007202b406486050042423a015c0370181007e046802b009e007c28f80cb0ade03cc11684d90ace02c407d8e6f1ce613ec6dd40fb8386066a079c02101e5013e015808d009e007c06a812b01e5035628f80c902361362027c13b003f005c0278095012e0ad416580d5003e049a06accd5177e025404d91ad006e047c4d5402b802e013c00c80d5005604ec650402b808a02ac08c84d10c0a00ac05640d5811a017c02280ab015a181426882471ce9013e04680ab002e035407d804f008a04b433784d909a610b405a412d8032005c35d81c8809f013c06a40bf88f244340a580be809f005c07d808d006e013c76781c881f7023407d812b848e00e473a411b8a3e03dc11680b1006a074207dc08d015648b48478605015a017c079c77d00a1035604680d501e6032e08d80c9027e032c01040f381aa023400b80f301f604640e480f107c605dc03840fb808a005c268804d0afe072206ac13b025a04ec04682f50262035409585391ce5035609d8141045a05ec07d80d4827702ac9114131802e15fc29382f502561864326877f0dbe08c409d412b84460042055c223015503562af80d4815704ac12e80ab0b1504ae05580a901b2483424a4127802e00dc4b18934823b07a408e904e824707e4684411f85aa1dfc3c087850dbe1bac38582f90702479a08dc05f04ca03c208cc03700f6032e71a804b844600861f88171012e05cc065874701b200840254117806a00dc04e80ad022702a403d41118e9a041689785f7209d040e5db810d160d033e06f82070706033c02982330121040602284d281fb028c1ea85270a5a045427540f98a4e14e409780f7815215ea079c045002e054a03bc0b900ed01ae046806a81e339c4682820f1ccd01ae03580c501a607b471c40ed84ea19c2075c09d0159014e02982ac81d3014c10140e780a60622072c0531f6100062ed800081c7014c2e440e180a613b206dc0530231034e02981fc819f014c20f40cb80a60b22064c255000100be029802e818f45dc00040c580a6)) (q (ReplayFast.packedGroup 4 0x43404880b7002a047c2468e188013003c0aa80cf0001001600780050002055403080ce800b0554005801100de0024072800b002205540048019060a003416881d51b1604d40028b5f014e020a008c15500120064182800d022e000415a807701c2004473a80171ced00360048155022602ca004c00b001a02ec15a80190002003c0aa830501be002430d90930a4e14b4003400d801e00640008155001a0ad400880df00ba037467d4011801e0244043801b012900360058019060a000405b800f02aa037c02e8063091a04244f180f923c9002e00781550002037c00c8011026a003400580f900f90046007800d0176000467d8b4c8017055400680bb00320c14168811700222dc40058b5e8023003c00c800d0176045c0aa8001091a045c0ea8011233203a2008c155060a0b440ea800b014e0252005c135001500360aa807b056a0064000800d002207a46fe4011801e0ad41828091010e006c100861b012a01e40119136801b003c15a815500320c1400090d1003a07a4048808700360804006861b012a01e407191ff092a0044034401d8002003c15a815500ba0424100805900a5006e45a8157212d0066007800102aa018410340178bde17b408e400983d20784047400180260002002c09700c2021409a80948003025c0008005223e) (ReplayFast.packedGroup 3 0x39006e000400180131279000e0018001012e0194009806112520854125400380aa000604b8061001e00040aa80df001e00240028001021a024407f810b020e001c00580bb001a055c0ae81db03ce005416a811f1c32186c8f38f21072a00b42ee84750dd61c8c38383ab0bde17c400182270022015c26e83c9026e180a008c00f147900360078001000a04340488009000e002c05d80a7075a1c1c3758075001e04340488103093e026a005c00f00da016a003c00f001205540028001021a0244005805b1e3e07a43818709014e3aec3a88f9100e6149c29680070136258c569400b801e00240aa80050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28408 : (runProg 6 (evenMask 217) (s28408,get4 s28408 0) p28408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4211 u22 22) u38 38),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z808 u78 78),(R Z4966 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1771,(R Z5537 u38 38),Z1771,Z1771⟩,⟨(R u57 Z2947 57),(R Z7494 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4391,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1110,(R Z5210 u22 22),Z1110,Z1110⟩,⟨(R u71 Z2023 71),Z5667,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3384,(R (R Z7808 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨Z446,(R Z4670 u127 127),Z446,Z446⟩,⟨(R u92 Z1326 92),Z5318,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6825 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z605,Z4836,Z605,Z605⟩,⟨Z1559,Z5424,Z1559,Z1559⟩,⟨(R Z2506 u108 108),(R Z7220 u99 99),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4260,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4989 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,Z5570,Z1831,Z1831⟩,⟨(R u57 Z3034 57),Z7603,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4441,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5233 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5718 u38 38),Z2083,Z2083⟩,⟨Z3441,(R (R Z7849 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z488 u78 78),(R Z4746 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1393,Z5340,Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z6941,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3656⟩,⟨⟨Z657,Z4861,Z657,Z657⟩,⟨(R Z1603 u127 127),Z5449,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2634,(R (R Z7288 u44 44) u108 108),Z2634,Z2634⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4288,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z935,(R Z5014 u78 78),Z935,Z935⟩,⟨(R u117 Z1900 117),(R Z5601 u38 38),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z3202 126),(R (R Z7656 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4512 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1191 56),(R Z5256 u22 22),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2136,Z5763,Z2136,Z2136⟩,Z3500⟩,⟨⟨Z522,Z4785,Z522,Z522⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5362 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2423,(R Z7020 u99 99),Z2423,Z2423⟩,Z3739⟩,⟨⟨(R u7 Z725 7),(R (R Z4921 u22 22) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1649 92),Z5476,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u84 Z2701 84),(R Z7378 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R (R Z4054 u22 22) u78 78)⟩⟩,⟨⟨⟨Z156,Z4331,Z156,Z156⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z5049 u78 78),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1975 u118 118),Z5633,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3323,(R (R Z7772 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),Z4583,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5280 u22 22),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z5830,Z2207,Z2207⟩,Z3566⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4808,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1496 u125 125),Z5390,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7114 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3837⟩,⟨⟨Z771,(R Z4942 u78 78),Z771,Z771⟩,⟨(R u114 Z1741 114),Z5513,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u117 Z2863 117),Z7439,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4094 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4215 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4970 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5544,Z1787,Z1787⟩,⟨(R u121 Z2963 121),(R (R Z7542 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4415,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1119,(R Z5214 u22 22),Z1119,Z1119⟩,⟨(R u56 Z2047 56),Z5678,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3390,(R Z7821 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z453,(R Z4730 u127 127),Z453,Z453⟩,⟨Z1355,Z5325,Z1355,Z1355⟩,⟨Z2332,(R (R (R Z6865 u44 44) u99 99) u108 108),Z2332,Z2332⟩,Z3618⟩,⟨⟨Z620,Z4840,Z620,Z620⟩,⟨Z1566,Z5431,Z1566,Z1566⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R Z7258 u99 99),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4266,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z4993 u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨(R Z1843 u44 44),(R Z5586 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u121 Z3058 121),(R Z7612 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4463,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R Z5237 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5727 u38 38),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3451⟩,⟨⟨(R Z492 u78 78),(R Z4769 u22 22),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5344,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2402,(R Z6964 u99 99),Z2402,Z2402⟩,Z3707⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4868,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,(R Z5456 u38 38),Z1614,Z1614⟩,⟨(R (R Z2662 u99 99) u113 113),(R (R Z7303 u44 44) u108 108),(R (R Z2662 u99 99) u113 113),(R (R Z2662 u99 99) u113 113)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4308,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,(R Z5021 u78 78),Z943,Z943⟩,⟨(R u117 Z1911 117),Z5609,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7698 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4524 u38 38),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R (R Z5260 u22 22) u38 38),Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5773 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3517⟩,⟨⟨Z538,Z4789,Z538,Z538⟩,⟨Z1447,(R Z5371 u38 38),Z1447,Z1447⟩,⟨Z2431,(R (R Z7032 u44 44) u108 108),Z2431,Z2431⟩,Z3757⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4926 u22 22) u38 38) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5483,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 (R u84 Z2708 84) 114),(R (R Z7388 u44 44) u108 108),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩,(R Z4060 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4350,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R Z5194 u22 22),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z5646 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3337,(R Z7779 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),Z4602,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),(R Z5287 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2213 u44 44),(R Z5852 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3574⟩,⟨⟨(R u92 Z575 92),(R Z4815 u38 38),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u126 Z1530 126),Z5398,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7148 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3859⟩,⟨⟨Z777,(R Z4947 u78 78),Z777,Z777⟩,⟨Z1749,(R Z5520 u127 127),Z1749,Z1749⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z7464 u44 44) u108 108),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩,(R Z4116 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4246 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R (R Z4978 u78 78) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5551,Z1818,Z1818⟩,⟨(R u57 Z3020 57),(R (R Z7557 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4420 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1127 u118 118),(R (R Z5221 u22 22) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2071,(R Z5686 u127 127),Z2071,Z2071⟩,⟨Z3425,(R (R (R Z7829 u44 44) u99 99) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z459,(R Z4736 u78 78),Z459,Z459⟩,⟨(R Z1363 u28 28),(R Z5329 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2344 u125 125),(R (R Z6879 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3633⟩,⟨⟨Z644,(R Z4848 u127 127),Z644,Z644⟩,⟨Z1574,Z5435,Z1574,Z1574⟩,⟨Z2613,(R Z7272 u99 99),Z2613,Z2613⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4276,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),(R (R Z5001 u78 78) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5590,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z3071,(R Z7616 u99 99),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),Z4474,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5242 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R (R Z5737 u38 38) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3458⟩,⟨⟨Z499,(R (R Z4773 u22 22) u38 38),Z499,Z499⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5351 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2407,(R Z6985 u99 99),Z2407,Z2407⟩,Z3715⟩,⟨⟨(R u7 Z710 7),Z4876,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5463 u38 38) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u56 Z2671 56),(R (R Z7328 u44 44) u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4315,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R (R Z5028 u78 78) u127 127),Z969,Z969⟩,⟨Z1954,(R Z5616 u127 127),Z1954,Z1954⟩,⟨(R u126 Z3302 126),(R Z7713 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4548 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5267 u22 22) u38 38) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5795 u127 127),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3524⟩,⟨⟨Z544,Z4794,Z544,Z544⟩,⟨(R (R Z1471 u30 30) u61 61),Z5375,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2440,(R Z7061 u99 99),Z2440,Z2440⟩,Z3762⟩,⟨⟨(R u71 Z748 71),(R (R Z4932 u22 22) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),(R Z5493 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R Z7407 u44 44) u108 108),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,(R Z4070 u78 78)⟩⟩,⟨⟨⟨Z189,(R Z4367 u127 127),Z189,Z189⟩,⟨(R u117 Z1056 117),(R Z5198 u22 22),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1995 7),(R Z5655 u38 38),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3352,(R (R Z7787 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R Z4618 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5297 u22 22) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6755,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3591⟩,⟨⟨Z583,Z4821,Z583,Z583⟩,⟨(R u126 Z1541 126),(R Z5411 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,(R (R Z7163 u44 44) u108 108),Z2490,Z2490⟩,Z3863⟩,⟨⟨Z781,(R Z4953 u78 78),Z781,Z781⟩,⟨(R u114 Z1755 114),Z5525,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u56 Z2888 56),(R Z7471 u99 99),(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4194 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4254,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),(R Z4982 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1824,Z5559,Z1824,Z1824⟩,⟨(R u57 Z3030 57),(R Z7581 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4427 u38 38),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5225 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u120 120),(R Z5707 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3433,(R (R Z7838 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z476,(R Z4741 u78 78),Z476,Z476⟩,⟨(R u92 Z1370 92),Z5333,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u126 Z2377 126),(R (R Z6913 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩,⟨⟨(R Z650 u78 78),(R Z4857 u38 38),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1582,(R Z5443 u38 38),Z1582,Z1582⟩,⟨Z2625,(R Z7276 u99 99),Z2625,Z2625⟩,(R Z3982 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4283,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5010 u38 38) u78 78),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1871,(R Z5597 u127 127),Z1871,Z1871⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7630,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4506,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z5248 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3472⟩,⟨⟨Z514,(R Z4777 u22 22),Z514,Z514⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5355,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2413,(R (R Z7005 u44 44) u108 108),Z2413,Z2413⟩,Z3722⟩,⟨⟨(R u7 Z719 7),Z4887,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u92 Z1639 92),Z5471,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u114 Z2694 114),(R (R Z7349 u44 44) u108 108),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4324,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5035 u78 78) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1965,Z5625,Z1965,Z1965⟩,⟨Z3317,(R (R Z7727 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z386,Z4562,Z386,Z386⟩,⟨(R u57 Z1244 57),(R Z5272 u22 22),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5810 u127 127),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,Z3548⟩,⟨⟨Z548,Z4800,Z548,Z548⟩,⟨Z1481,Z5382,Z1481,Z1481⟩,⟨(R Z2452 u127 127),(R (R Z7078 u44 44) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3823⟩,⟨⟨Z761,(R Z4938 u78 78),Z761,Z761⟩,⟨(R (R Z1706 u99 99) u113 113),Z5509,(R (R Z1706 u99 99) u113 113),(R (R Z1706 u99 99) u113 113)⟩,⟨(R u56 Z2830 56),Z7420,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4379 u38 38),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1104,(R Z5206 u22 22),Z1104,Z1104⟩,⟨(R u71 Z2012 71),(R (R Z5662 u38 38) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3372,Z7796,Z3372,Z3372⟩⟩,⟨⟨Z436,(R Z4646 u127 127),Z436,Z436⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5314,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2306,(R (R Z6789 u44 44) u108 108),Z2306,Z2306⟩,Z3608⟩,⟨⟨(R Z594 u108 108),(R Z4827 u38 38),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1554,(R Z5420 u38 38),Z1554,Z1554⟩,⟨(R Z2502 u108 108),(R (R Z7184 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3875⟩,⟨⟨Z803,(R Z4958 u78 78),Z803,Z803⟩,⟨Z1760,(R Z5532 u38 38),Z1760,Z1760⟩,⟨(R u56 Z2897 56),Z7481,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R Z4205 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4212 u22 22) u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z809,(R Z4967 u78 78),Z809,Z809⟩,⟨Z1773,(R Z5540 u38 38),Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7497 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4394,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,(R (R Z5211 u22 22) u38 38),Z1113,Z1113⟩,⟨Z2030,Z5670,Z2030,Z2030⟩,⟨Z3385,(R (R Z7812 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z447,(R Z4672 u127 127),Z447,Z447⟩,⟨(R Z1339 u122 122),Z5319,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6835 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3614⟩,⟨⟨Z606,(R Z4837 u127 127),Z606,Z606⟩,⟨Z1560,Z5426,Z1560,Z1560⟩,⟨(R u57 Z2521 57),(R (R Z7223 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4262,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z859 u113 113),(R (R Z4990 u78 78) u127 127),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1834,(R Z5571 u127 127),Z1834,Z1834⟩,⟨(R u121 Z3046 121),Z7604,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4442,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R (R Z5234 u22 22) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5720 u38 38),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3443,Z7852,Z3443,Z3443⟩⟩,⟨⟨(R Z489 u78 78),(R Z4749 u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5341 u38 38),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u126 Z2391 126),(R (R Z6942 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3660⟩,⟨⟨Z663,Z4863,Z663,Z663⟩,⟨(R Z1604 u127 127),Z5452,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2644,(R (R Z7289 u44 44) u108 108),Z2644,Z2644⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4294,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R Z5016 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,(R Z5603 u38 38),Z1902,Z1902⟩,⟨(R u126 Z3203 126),(R Z7667 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4515 u38 38),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1202 56),(R (R Z5257 u22 22) u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5766,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z523,Z4786,Z523,Z523⟩,⟨(R u92 Z1439 92),(R Z5365 u38 38),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2426,(R (R Z7023 u44 44) u108 108),Z2426,Z2426⟩,Z3741⟩,⟨⟨(R u71 Z733 71),(R (R Z4922 u22 22) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u92 Z1650 92),Z5479,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u84 Z2702 84),(R (R (R Z7379 u44 44) u99 99) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R (R Z4055 u22 22) u78 78)⟩⟩,⟨⟨⟨Z159,Z4334,Z159,Z159⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5050 u78 78) u127 127),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R Z1976 u118 118),Z5636,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3325,(R Z7776 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z401 1),(R Z4586 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1268 121),(R Z5283 u22 22),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2209,(R Z5831 u127 127),Z2209,Z2209⟩,Z3569⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4812 u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1497 u125 125),Z5392,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7124 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3841⟩,⟨⟨Z773,(R Z4943 u78 78),Z773,Z773⟩,⟨Z1743,Z5514,Z1743,Z1743⟩,⟨(R u117 Z2864 117),(R (R Z7440 u44 44) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4102 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4218 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),(R Z4971 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5546,Z1788,Z1788⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7547 u99 99),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4417 u127 127),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1124 u118 118),(R Z5215 u22 22),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2048,(R Z5679 u127 127),Z2048,Z2048⟩,⟨Z3413,(R (R (R Z7823 u44 44) u99 99) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z454,(R Z4731 u127 127),Z454,Z454⟩,⟨Z1358,(R Z5326 u127 127),Z1358,Z1358⟩,⟨Z2334,(R (R Z6870 u44 44) u108 108),Z2334,Z2334⟩,Z3619⟩,⟨⟨Z621,Z4842,Z621,Z621⟩,⟨Z1568,(R Z5432 u38 38),Z1568,Z1568⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z7261 u44 44) u108 108),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,Z3923⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4271 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R Z4995 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1844 u44 44),(R Z5587 u38 38),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u121 Z3059 121),(R Z7613 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4466 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5238 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z5730 u38 38),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3452⟩,⟨⟨Z493,(R Z4770 u22 22),Z493,Z493⟩,⟨(R u92 Z1426 92),Z5345,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2403,(R (R Z6967 u44 44) u108 108),Z2403,Z2403⟩,Z3708⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4869,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5457 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2663 u99 99) u113 113),(R Z7313 u99 99),(R (R Z2663 u99 99) u113 113),(R (R Z2663 u99 99) u113 113)⟩,(R Z4006 u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4310 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),(R Z5022 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u117 Z1914 117),Z5610,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7701 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4536 u38 38),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1219 84),(R (R Z5261 u22 22) u38 38),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5781,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3519⟩,⟨⟨Z540,Z4790,Z540,Z540⟩,⟨Z1461,(R (R Z5372 u38 38) u127 127),Z1461,Z1461⟩,⟨Z2432,(R (R Z7033 u44 44) u108 108),Z2432,Z2432⟩,Z3758⟩,⟨⟨(R u71 Z742 71),(R (R Z4927 u22 22) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5486,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2712 84),(R (R Z7392 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R Z4062 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4362,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1044 u22 22),(R Z5195 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1987 7),(R Z5652 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3339,(R Z7780 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),Z4604,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5290 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5868 u127 127),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3575⟩,⟨⟨Z577,Z4816,Z577,Z577⟩,⟨(R u126 Z1533 126),Z5401,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2482,(R (R (R Z7154 u44 44) u99 99) u108 108),Z2482,Z2482⟩,Z3860⟩,⟨⟨Z778,(R Z4950 u78 78),Z778,Z778⟩,⟨(R u114 Z1750 114),(R Z5521 u38 38),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7466,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R (R Z4118 u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4247 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R Z4979 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1819,Z5554,Z1819,Z1819⟩,⟨(R u57 Z3021 57),(R (R Z7561 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,Z4422,Z296,Z296⟩,⟨(R Z1128 u118 118),(R Z5222 u22 22),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2074,Z5691,Z2074,Z2074⟩,⟨Z3427,(R Z7830 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z460,(R Z4737 u78 78),Z460,Z460⟩,⟨(R Z1364 u28 28),Z5330,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u125 125),(R Z6894 u99 99),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3635⟩,⟨⟨(R Z646 u78 78),(R Z4849 u38 38),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1579,Z5436,Z1579,Z1579⟩,⟨Z2619,(R Z7273 u99 99),Z2619,Z2619⟩,(R Z3971 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4278,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),(R (R Z5002 u38 38) u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5591,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7623 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z334,Z4478,Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5245 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z5745 u38 38),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3469⟩,⟨⟨Z500,(R Z4774 u22 22),Z500,Z500⟩,⟨(R u92 Z1430 92),(R Z5352 u38 38),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2409,Z6987,Z2409,Z2409⟩,Z3716⟩,⟨⟨(R u7 Z713 7),Z4881,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R Z7336 u99 99),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z4018⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4318,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5029 u78 78),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1957,Z5617,Z1957,Z1957⟩,⟨(R u126 Z3303 126),(R (R (R Z7714 u44 44) u99 99) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4550 u38 38) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5268 u22 22),Z1235,Z1235⟩,⟨(R (R Z2185 u108 108) u122 122),Z5800,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,Z3545⟩,⟨⟨Z545,Z4797,Z545,Z545⟩,⟨(R (R Z1472 u30 30) u61 61),Z5377,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),(R (R Z7064 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3763⟩,⟨⟨(R u71 Z749 71),(R (R Z4935 u22 22) u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),Z5501,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7409,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z4074 u78 78)⟩⟩,⟨⟨⟨Z194,Z4370,Z194,Z194⟩,⟨(R u117 Z1058 117),(R Z5199 u22 22),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1996 7),(R Z5656 u38 38),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3353,(R (R Z7791 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),Z4642,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1282,(R Z5305 u22 22),Z1282,Z1282⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6757 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3593⟩,⟨⟨(R u92 Z584 92),Z4824,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u126 Z1544 126),(R Z5417 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2495,(R (R Z7167 u44 44) u108 108),Z2495,Z2495⟩,Z3864⟩,⟨⟨Z783,(R Z4954 u78 78),Z783,Z783⟩,⟨Z1756,Z5527,Z1756,Z1756⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7472 u99 99),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩,(R Z4195 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4255,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4983 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1825,Z5564,Z1825,Z1825⟩,⟨(R u57 Z3031 57),(R (R Z7584 u44 44) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4432,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5226 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2080 u120 120),(R Z5712 u38 38),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3434,(R (R Z7843 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z481,(R Z4742 u78 78),Z481,Z481⟩,⟨(R u92 Z1373 92),Z5335,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2380 126),(R Z6925 u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩,⟨⟨Z651,(R (R Z4858 u38 38) u127 127),Z651,Z651⟩,⟨Z1600,Z5444,Z1600,Z1600⟩,⟨Z2629,(R (R Z7279 u44 44) u108 108),Z2629,Z2629⟩,(R Z3983 u22 22)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4284,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z908 114),(R (R (R Z5011 u38 38) u78 78) u127 127),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1882,(R Z5598 u38 38),Z1882,Z1882⟩,⟨(R u92 Z3106 92),Z7631,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u7 Z339 7),Z4508,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5249 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z5759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨Z515,(R Z4782 u22 22),Z515,Z515⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5356,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2415,(R (R Z7012 u44 44) u108 108),Z2415,Z2415⟩,Z3733⟩,⟨⟨(R u7 Z720 7),(R Z4888 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u92 Z1643 92),(R Z5472 u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u114 Z2695 114),(R (R Z7366 u44 44) u108 108),(R u114 Z2695 114),(R u114 Z2695 114)⟩,Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4326 u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5037 u78 78),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1968,Z5627,Z1968,Z1968⟩,⟨Z3318,(R (R Z7728 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z387,Z4564,Z387,Z387⟩,⟨(R u57 Z1245 57),(R Z5275 u22 22),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2189,(R Z5816 u127 127),Z2189,Z2189⟩,Z3550⟩,⟨⟨Z551,Z4801,Z551,Z551⟩,⟨Z1487,Z5385,Z1487,Z1487⟩,⟨(R Z2453 u127 127),(R (R Z7091 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3830⟩,⟨⟨Z764,(R Z4939 u78 78),Z764,Z764⟩,⟨Z1712,(R Z5510 u38 38),Z1712,Z1712⟩,⟨(R u56 Z2833 56),Z7421,(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4382,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5207 u22 22) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2013 71),Z5663,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3373,(R (R (R Z7799 u44 44) u99 99) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z440,Z4654,Z440,Z440⟩,⟨(R (R Z1312 u28 28) u58 58),Z5315,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2310,Z6790,Z2310,Z2310⟩,Z3609⟩,⟨⟨Z599,Z4828,Z599,Z599⟩,⟨Z1556,Z5421,Z1556,Z1556⟩,⟨(R Z2503 u108 108),Z7193,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3880⟩,⟨⟨(R Z805 u78 78),(R Z4959 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1767,(R Z5533 u38 38),Z1767,Z1767⟩,⟨(R u57 Z2940 57),(R (R Z7483 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4206 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4213 u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z810 u78 78),(R (R Z4968 u38 38) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1779,(R (R Z5541 u38 38) u127 127),Z1779,Z1779⟩,⟨(R u121 Z2956 121),(R (R Z7518 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,Z4413,Z247,Z247⟩,⟨Z1114,(R Z5212 u22 22),Z1114,Z1114⟩,⟨(R u56 Z2036 56),(R Z5671 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3386,(R (R Z7813 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨Z450,Z4702,Z450,Z450⟩,⟨Z1341,Z5320,Z1341,Z1341⟩,⟨Z2323,(R (R Z6852 u44 44) u108 108),Z2323,Z2323⟩,Z3615⟩,⟨⟨Z609,(R Z4838 u38 38),Z609,Z609⟩,⟨Z1562,Z5429,Z1562,Z1562⟩,⟨(R u57 Z2522 57),(R Z7241 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4263,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R Z4991 u38 38) u78 78),Z864,Z864⟩,⟨Z1837,Z5579,Z1837,Z1837⟩,⟨(R u121 Z3047 121),(R Z7605 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4444,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5235 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z5723 u38 38),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3445⟩,⟨⟨Z490,(R (R Z4750 u78 78) u127 127),Z490,Z490⟩,⟨(R u92 Z1423 92),Z5342,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2396 u78 78),Z6944,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3665⟩,⟨⟨(R Z673 u30 30),Z4866,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1605 u127 127),(R Z5453 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2660 u99 99) u113 113),Z7290,(R (R Z2660 u99 99) u113 113),(R (R Z2660 u99 99) u113 113)⟩,Z3996⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4306,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R Z5019 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1903 117),(R Z5606 u38 38),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z3209 126),(R Z7668 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4518 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5258 u22 22) u38 38),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5767 u127 127),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z529,Z4787,Z529,Z529⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5366 u38 38),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2428,(R (R Z7027 u44 44) u108 108),Z2428,Z2428⟩,Z3750⟩,⟨⟨(R u71 Z736 71),(R (R Z4924 u22 22) u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u92 Z1651 92),(R Z5480 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u114 Z2706 114),(R Z7381 u99 99),(R u114 Z2706 114),(R u114 Z2706 114)⟩,(R Z4058 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4338,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5056 u78 78) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u7 Z1981 7),(R Z5637 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3326,(R Z7777 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),Z4590,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R (R Z5284 u22 22) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2210 u44 44),(R Z5837 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3570⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4813,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1498 u125 125),Z5395,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7138 u99 99),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3854⟩,⟨⟨Z774,(R Z4944 u78 78),Z774,Z774⟩,⟨(R u114 Z1744 114),Z5516,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7442,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4114 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4223 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z819 1),(R Z4972 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,Z5549,Z1790,Z1790⟩,⟨Z3018,(R (R (R Z7548 u44 44) u99 99) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z289,(R Z4418 u127 127),Z289,Z289⟩,⟨(R Z1125 u118 118),(R Z5217 u22 22),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2058,Z5682,Z2058,Z2058⟩,⟨Z3422,(R (R (R Z7827 u44 44) u99 99) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z456,(R (R Z4734 u22 22) u78 78),Z456,Z456⟩,⟨Z1361,Z5327,Z1361,Z1361⟩,⟨Z2336,(R (R Z6874 u44 44) u108 108),Z2336,Z2336⟩,Z3620⟩,⟨⟨Z625,Z4844,Z625,Z625⟩,⟨Z1571,Z5433,Z1571,Z1571⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R Z7265 u99 99),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4274,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4997 u78 78),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1856,Z5588,Z1856,Z1856⟩,⟨(R u121 Z3060 121),(R (R (R Z7614 u44 44) u99 99) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4467 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5239 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R (R Z5731 u38 38) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3454⟩,⟨⟨Z496,(R Z4771 u22 22),Z496,Z496⟩,⟨(R u92 Z1427 92),Z5347,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2404,(R Z6975 u99 99),Z2404,Z2404⟩,Z3710⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4874,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5459 u38 38),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2665 u99 99) u113 113),(R (R Z7316 u44 44) u108 108),(R (R Z2665 u99 99) u113 113),(R (R Z2665 u99 99) u113 113)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4311 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),(R Z5024 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z5612,Z1919,Z1919⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7705 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4546 u38 38),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1220 84),(R (R Z5263 u22 22) u38 38),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2171,(R Z5788 u127 127),Z2171,Z2171⟩,Z3521⟩,⟨⟨Z541,Z4791,Z541,Z541⟩,⟨(R (R Z1469 u30 30) u61 61),Z5373,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2434,(R (R Z7049 u44 44) u108 108),Z2434,Z2434⟩,Z3759⟩,⟨⟨(R u71 Z745 71),(R (R Z4929 u22 22) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1669 1),(R Z5487 u127 127),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u117 Z2761 117),(R (R Z7393 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4065 u78 78)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4363,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5196 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R u7 Z1990 7),(R Z5653 u38 38),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3341,(R Z7781 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),Z4614,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z5291 u22 22) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z6727 u44 44) u108 108),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3579⟩,⟨⟨(R u92 Z578 92),Z4817,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u126 Z1535 126),(R Z5402 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2488,(R Z7156 u99 99),Z2488,Z2488⟩,Z3861⟩,⟨⟨Z779,(R (R Z4951 u78 78) u127 127),Z779,Z779⟩,⟨(R u114 Z1752 114),Z5522,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u56 Z2884 56),(R Z7469 u99 99),(R u56 Z2884 56),(R u56 Z2884 56)⟩,(R Z4190 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4248 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R (R Z4980 u38 38) u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1821,Z5557,Z1821,Z1821⟩,⟨(R u57 Z3022 57),(R (R Z7562 u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4424,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1129,(R Z5223 u22 22),Z1129,Z1129⟩,⟨(R Z2077 u120 120),(R Z5692 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3428,(R Z7831 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z464,(R Z4738 u78 78),Z464,Z464⟩,⟨(R Z1365 u28 28),Z5331,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2346 u125 125),(R (R Z6897 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3642⟩,⟨⟨(R Z647 u78 78),(R Z4851 u38 38),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1580,Z5438,Z1580,Z1580⟩,⟨Z2620,(R (R (R Z7274 u44 44) u99 99) u108 108),Z2620,Z2620⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4279,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z5004 u38 38) u78 78),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5593,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7627 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4486,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5246 u22 22) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R (R Z5746 u38 38) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3470⟩,⟨⟨Z503,(R Z4775 u22 22),Z503,Z503⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5353,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2411,(R (R Z6988 u44 44) u108 108),Z2411,Z2411⟩,Z3718⟩,⟨⟨(R u7 Z714 7),(R Z4882 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 Z1633 92),Z5466,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2674,(R (R Z7339 u44 44) u108 108),Z2674,Z2674⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4319,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5031 u78 78),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1961,Z5623,Z1961,Z1961⟩,⟨(R u126 Z3306 126),(R (R Z7719 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4554,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z5269 u22 22),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5801 u127 127),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3546⟩,⟨⟨Z546,(R Z4798 u127 127),Z546,Z546⟩,⟨(R Z1473 u61 61),Z5380,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2450 u127 127),(R Z7075 u99 99),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3764⟩,⟨⟨Z758,(R (R (R Z4936 u22 22) u78 78) u127 127),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5502 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7418,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,(R (R Z4079 u38 38) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4371,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1067 117),(R Z5200 u22 22),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1997 7),(R Z5658 u38 38),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3355,(R (R Z7792 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),Z4643,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R Z5312 u22 22) u127 127),Z1288,Z1288⟩,⟨(R Z2241 u99 99),(R (R Z6760 u44 44) u108 108),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3595⟩,⟨⟨(R u92 Z586 92),(R Z4825 u127 127),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R Z1547 u78 78),Z5418,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2500,(R (R Z7168 u44 44) u108 108),Z2500,Z2500⟩,Z3866⟩,⟨⟨Z791,(R (R Z4955 u38 38) u78 78),Z791,Z791⟩,⟨(R u114 Z1757 114),Z5530,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z7475 u44 44) u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩,(R Z4199 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R Z4984 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,(R Z5565 u127 127),Z1828,Z1828⟩,⟨(R u57 Z3032 57),(R Z7598 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4434,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5227 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2081 u120 120),(R Z5715 u38 38),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3437,(R (R Z7844 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z482,(R Z4743 u78 78),Z482,Z482⟩,⟨(R u92 Z1374 92),Z5338,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u126 Z2382 126),(R (R Z6928 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3651⟩,⟨⟨Z653,Z4859,Z653,Z653⟩,⟨(R Z1601 u127 127),Z5445,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2632,(R (R Z7283 u44 44) u108 108),Z2632,Z2632⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4285,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 Z909 114),(R Z5012 u78 78),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5599 u38 38),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u92 Z3115 92),(R Z7636 u99 99),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4510 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R Z5250 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z5760 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3491⟩,⟨⟨Z518,(R (R Z4783 u22 22) u127 127),Z518,Z518⟩,⟨(R u92 Z1436 92),Z5358,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2418,(R Z7017 u99 99),Z2418,Z2418⟩,Z3735⟩,⟨⟨(R u7 Z722 7),(R Z4897 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 Z1644 92),Z5473,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u114 (R u84 Z2696 84) 114),(R Z7370 u99 99),(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩,Z4044⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4327 u38 38),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5040 u78 78),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1971 u118 118),Z5630,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3319,(R (R Z7729 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),Z4570,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5276 u22 22) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z5821,Z2200,Z2200⟩,Z3563⟩,⟨⟨Z557,(R Z4802 u38 38),Z557,Z557⟩,⟨Z1490,Z5388,Z1490,Z1490⟩,⟨Z2454,Z7098,Z2454,Z2454⟩,Z3833⟩,⟨⟨Z768,(R Z4940 u78 78),Z768,Z768⟩,⟨(R (R Z1735 u38 38) u50 50),Z5511,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u56 Z2834 56),(R (R Z7430 u44 44) u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4383,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R Z5208 u22 22),Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z5664,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3375,(R Z7800 u99 99),Z3375,Z3375⟩⟩,⟨⟨Z441,Z4666,Z441,Z441⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5316 u38 38),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6802 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3610⟩,⟨⟨Z602,Z4829,Z602,Z602⟩,⟨Z1557,Z5422,Z1557,Z1557⟩,⟨Z2504,(R (R Z7198 u44 44) u108 108),Z2504,Z2504⟩,Z3881⟩,⟨⟨(R Z806 u78 78),(R Z4964 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1768,(R Z5534 u38 38),Z1768,Z1768⟩,⟨(R u57 Z2941 57),(R (R Z7484 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4207 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4214 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R Z4969 u78 78),Z811,Z811⟩,⟨Z1782,Z5543,Z1782,Z1782⟩,⟨(R u121 Z2957 121),(R (R Z7535 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z268 u22 22),Z4414,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1116,(R Z5213 u22 22),Z1116,Z1116⟩,⟨(R u56 Z2038 56),Z5675,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3388,(R (R (R Z7819 u44 44) u99 99) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z452,Z4704,Z452,Z452⟩,⟨Z1353,Z5322,Z1353,Z1353⟩,⟨Z2325,(R (R Z6859 u44 44) u108 108),Z2325,Z2325⟩,Z3616⟩,⟨⟨Z615,Z4839,Z615,Z615⟩,⟨Z1564,(R Z5430 u127 127),Z1564,Z1564⟩,⟨(R u114 Z2602 114),(R (R Z7244 u44 44) u108 108),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3895⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4264,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z885 u20 20) u22 22),(R Z4992 u78 78),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1839 u44 44),(R Z5580 u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z3048 121),(R (R Z7608 u44 44) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4462,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5236 u22 22) u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),(R (R Z5724 u38 38) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3446⟩,⟨⟨(R Z491 u78 78),(R Z4768 u22 22),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 Z1424 92),Z5343,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2401,(R (R Z6955 u44 44) u108 108),Z2401,Z2401⟩,Z3670⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4867 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,(R Z5454 u38 38),Z1606,Z1606⟩,⟨(R Z2661 u113 113),(R Z7300 u99 99),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4307,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R (R Z5020 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1905 117),(R (R Z5607 u38 38) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7671 u99 99),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4523 u38 38),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R (R Z5259 u22 22) u38 38),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5772,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3505⟩,⟨⟨Z531,(R Z4788 u38 38),Z531,Z531⟩,⟨(R u92 Z1443 92),(R Z5368 u38 38),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2429,(R (R Z7031 u44 44) u108 108),Z2429,Z2429⟩,Z3756⟩,⟨⟨(R u71 Z739 71),(R (R Z4925 u22 22) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,Z5481,Z1656,Z1656⟩,⟨(R u114 (R u84 Z2707 84) 114),(R (R Z7384 u44 44) u108 108),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩,(R Z4059 u78 78)⟩⟩,⟨⟨⟨Z163,Z4342,Z163,Z163⟩,⟨(R u84 Z1019 84),(R Z5193 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1984 7),Z5645,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3333,(R (R (R Z7778 u44 44) u99 99) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),Z4594,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5285 u22 22),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2212 u44 44),Z5845,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3572⟩,⟨⟨Z573,Z4814,Z573,Z573⟩,⟨(R Z1499 u125 125),(R Z5396 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7141 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3858⟩,⟨⟨Z775,(R Z4945 u78 78),Z775,Z775⟩,⟨(R u114 Z1746 114),Z5519,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R Z7457 u44 44) u108 108),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R Z4115 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4227 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z821 1),(R Z4977 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1791,(R Z5550 u127 127),Z1791,Z1791⟩,⟨(R u57 Z3019 57),(R Z7550 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4419 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1126 u118 118),(R Z5220 u22 22),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2067,Z5685,Z2067,Z2067⟩,⟨Z3424,(R (R (R Z7828 u44 44) u99 99) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z458,(R Z4735 u78 78),Z458,Z458⟩,⟨(R Z1362 u28 28),Z5328,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z6878 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3632⟩,⟨⟨Z638,Z4847,Z638,Z638⟩,⟨Z1572,Z5434,Z1572,Z1572⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z7268 u44 44) u108 108),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4275,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z897 114),(R Z5000 u78 78),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1857,Z5589,Z1857,Z1857⟩,⟨(R Z3069 u127 127),(R Z7615 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4470 u38 38),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5240 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5736 u38 38),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3456⟩,⟨⟨Z497,(R Z4772 u22 22),Z497,Z497⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5350,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2405,(R (R Z6978 u44 44) u108 108),Z2405,Z2405⟩,Z3713⟩,⟨⟨(R u7 Z707 7),(R Z4875 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5462 u38 38),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2666,(R Z7325 u99 99),Z2666,Z2666⟩,Z4012⟩⟩,⟨⟨⟨Z88,(R Z4312 u127 127),Z88,Z88⟩,⟨(R u84 Z952 84),(R Z5027 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7708 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4547 u38 38),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R (R Z5266 u22 22) u38 38),Z1222,Z1222⟩,⟨Z2180,Z5791,Z2180,Z2180⟩,Z3522⟩,⟨⟨Z543,Z4792,Z543,Z543⟩,⟨(R (R Z1470 u30 30) u61 61),Z5374,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2438,Z7053,Z2438,Z2438⟩,Z3760⟩,⟨⟨(R u71 Z746 71),(R (R Z4930 u22 22) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7406,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,(R Z4067 u78 78)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4366 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u117 Z1053 117),(R (R Z5197 u22 22) u38 38),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1992 7),(R Z5654 u38 38),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3351,(R (R Z7783 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),Z4615,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5296 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2238 u108 108),(R (R Z6744 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3589⟩,⟨⟨(R u92 Z580 92),Z4818,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u126 Z1539 126),Z5410,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2489,(R (R Z7159 u44 44) u108 108),Z2489,Z2489⟩,Z3862⟩,⟨⟨Z780,(R Z4952 u78 78),Z780,Z780⟩,⟨(R u114 Z1754 114),Z5523,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u56 Z2885 56),(R (R (R Z7470 u44 44) u99 99) u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4191 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4251 u22 22) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z830 1),(R Z4981 u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1822,(R Z5558 u127 127),Z1822,Z1822⟩,⟨(R u57 Z3029 57),(R (R Z7574 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4426 u38 38),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R (R Z5224 u22 22) u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2078,(R Z5701 u127 127),Z2078,Z2078⟩,⟨Z3430,(R (R Z7837 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨Z470,(R Z4739 u78 78),Z470,Z470⟩,⟨(R Z1366 u28 28),Z5332,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6910 u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3645⟩,⟨⟨(R Z649 u78 78),(R Z4854 u38 38),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1581,Z5441,Z1581,Z1581⟩,⟨Z2623,(R Z7275 u99 99),Z2623,Z2623⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4282,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5007 u38 38) u78 78),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5596,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7628 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4494,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5247 u22 22) u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R (R Z5752 u38 38) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3471⟩,⟨⟨Z512,(R Z4776 u22 22),Z512,Z512⟩,⟨(R u92 Z1432 92),Z5354,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2412,(R Z7002 u99 99),Z2412,Z2412⟩,Z3719⟩,⟨⟨(R u7 Z716 7),Z4884,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u92 Z1638 92),Z5468,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u56 Z2683 56),(R Z7346 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5034 u78 78),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1963,(R Z5624 u127 127),Z1963,Z1963⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7723 u44 44) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),Z4560,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5270 u22 22),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2187 u122 122),Z5809,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3547⟩,⟨⟨Z547,Z4799,Z547,Z547⟩,⟨Z1476,(R Z5381 u127 127),Z1476,Z1476⟩,⟨(R Z2451 u127 127),Z7077,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3789⟩,⟨⟨Z759,(R Z4937 u78 78),Z759,Z759⟩,⟨(R u65 Z1694 65),(R Z5508 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R (R Z7419 u44 44) u108 108),Z2825,Z2825⟩,(R Z4081 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4372,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R Z5201 u22 22),Z1070,Z1070⟩,⟨(R u71 Z2007 71),(R Z5661 u38 38),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3357,(R (R Z7793 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5313,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2295,(R (R Z6775 u44 44) u108 108),Z2295,Z2295⟩,Z3596⟩,⟨⟨(R u92 Z589 92),Z4826,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R Z2501 u108 108),(R Z7181 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3868⟩,⟨⟨Z802,(R Z4956 u78 78),Z802,Z802⟩,⟨(R u114 Z1758 114),(R Z5531 u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u56 (R u54 Z2894 54) 56),(R (R Z7479 u44 44) u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩,(R Z4203 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4259,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4986 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,Z5567,Z1830,Z1830⟩,⟨(R u57 Z3033 57),(R (R Z7601 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4436,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5228 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2082 u120 120),(R (R Z5716 u38 38) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3439,(R (R Z7845 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R Z487 u78 78),(R Z4744 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1377 92),(R Z5339 u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u126 Z2386 126),(R Z6939 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3653⟩,⟨⟨Z654,Z4860,Z654,Z654⟩,⟨(R Z1602 u127 127),Z5446,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2633,(R (R Z7287 u44 44) u108 108),Z2633,Z2633⟩,Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4286,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R Z5013 u78 78),Z932,Z932⟩,⟨Z1899,(R Z5600 u38 38),Z1899,Z1899⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7639 u44 44) u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4511 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5253 u22 22),Z1182,Z1182⟩,⟨Z2131,Z5761,Z2131,Z2131⟩,Z3498⟩,⟨⟨Z519,Z4784,Z519,Z519⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5361,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2420,(R (R (R Z7018 u44 44) u99 99) u108 108),Z2420,Z2420⟩,Z3737⟩,⟨⟨(R u7 Z723 7),(R Z4903 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1646,Z5474,Z1646,Z1646⟩,⟨Z2700,(R Z7377 u99 99),Z2700,Z2700⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨Z141,Z4330,Z141,Z141⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5041 u78 78) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1974 u118 118),(R Z5631 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3321,(R Z7769 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),Z4582,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),(R Z5277 u22 22),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,(R Z5822 u127 127),Z2204,Z2204⟩,Z3564⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4803,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1495 u125 125),(R Z5389 u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R (R Z7103 u44 44) u108 108),Z2463,Z2463⟩,Z3835⟩,⟨⟨Z770,(R (R Z4941 u38 38) u78 78),Z770,Z770⟩,⟨(R (R Z1737 u38 38) u50 50),Z5512,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,⟨Z2842,(R Z7437 u99 99),Z2842,Z2842⟩,(R Z4089 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4386,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z5209 u22 22),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z5665,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3382,(R Z7801 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z443,Z4667,Z443,Z443⟩,⟨(R u92 Z1317 92),Z5317,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6814 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3611⟩,⟨⟨Z603,Z4833,Z603,Z603⟩,⟨Z1558,Z5423,Z1558,Z1558⟩,⟨(R Z2505 u108 108),(R (R Z7211 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3882⟩,⟨⟨(R Z807 u78 78),(R (R Z4965 u78 78) u127 127),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1770,(R Z5535 u38 38),Z1770,Z1770⟩,⟨(R u57 Z2946 57),Z7488,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4210 u22 22) u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28408 ok28408)
