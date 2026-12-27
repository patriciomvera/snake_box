import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s34782 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 8781695091172493295628) (lf 90117)) (node (lf 14966579355) (lf 112160655491100) (lf 114362363199556) (lf 14966579355)) (node (lf 9445602263833815416992) (lf 116561118134336) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099005867797004484) (lf 1130534359360454692) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 106507) (lf 105564659515403) (lf 7231844335302459260950) (lf 106507)) (node (lf 125905692565637) (lf 105564659515450) (lf 125905692565637) (lf 125905692565637)) (node (lf 128107132035209) (lf 1026940576035717204) (lf 128107132035209) (lf 128107132035209)) (node (lf 2023635) (lf 138002669486142) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 117653516009483) (lf 738678304516898848) (lf 1204243)) (node (lf 16040583343) (lf 13691682868) (lf 16040583343) (lf 16040583343)) (node (lf 14698569923) (lf 1103469878763061256) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 936831194992132104) (lf 3227907) (lf 3227907))) (node (node (lf 1319061) (lf 1117010364392734806) (lf 111055641034790) (lf 1319061)) (node (lf 136902151184567) (lf 1026943872557383734) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853197) (lf 1130496975025029142) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 1071971069651173384) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138823) (lf 3408249) (lf 720657308937617428) (lf 1138823)) (node (lf 10805829789) (lf 9150449837458353291292) (lf 10805829789) (lf 10805829789)) (node (lf 11953868501719538221060) (lf 15302393920) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365787996386) (lf 138003608223782) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 95118293049477) (lf 900818890580885556) (lf 882806692101259286) (lf 95118293049477)) (node (lf 12416589961) (lf 116559776301140) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082885) (lf 8265123247394833252438) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121147479) (lf 138004279394374) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 963875882702389312) (lf 909828290536620064) (lf 46732801122323)) (node (lf 3959857203) (lf 9150593965840568942644) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 1130514566271811592) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 8560009900915381501960) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 1117015860944044043) (lf 1071950177185087530) (lf 85232590831888008332066826)) (node (lf 1414164371814563866) (lf 981890277923356730) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701855) (lf 1130493676758532122) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359035) (lf 936830095748923404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 100064618266635) (lf 882806691967041556) (lf 2483134469)) (node (lf 2617548835) (lf 8043744272225569259548) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1008916276150272072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241481) (lf 138001058758704) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187979) (lf 1035926879670681652) (lf 1044949472826425366) (lf 1187979)) (node (lf 95669055742090) (lf 1409150) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 15302606938) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161192) (lf 5460866824533992112136) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12147925125) (lf 954873081225707592) (lf 1071971071261786144) (lf 12147925125)) (node (lf 1387137825643986964) (lf 125356539854902) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843415) (lf 138001058463756) (lf 1843415) (lf 1843415)) (node (lf 3293461) (lf 7453250292487068925960) (lf 3293461) (lf 3293461))) (node (node (lf 1279038238836817932) (lf 16644137080) (lf 909831590682116158) (lf 1279038238836817932)) (node (lf 69823216705591) (lf 1117009263874179130) (lf 69823216705591) (lf 69823216705591)) (node (lf 1004422578034032798) (lf 134700912132128) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3162439) (lf 8781343810401557757964) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 963856091224653852) (lf 8191264177221939052564) (lf 73735)) (node (lf 160531180961796) (lf 1117018062383415324) (lf 160531180961796) (lf 160531180961796)) (node (lf 98531217821735768159698950) (lf 1035947774753685594) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944113) (lf 134703329247300) (lf 7449944113) (lf 7449944113))) (node (node (lf 1140957193) (lf 125356540485686) (lf 855785094605422618) (lf 1140957193)) (node (lf 1433647) (lf 1116991671687921716) (lf 1433647) (lf 1433647)) (node (lf 941365585509941392) (lf 1117019166726881382) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007229) (lf 6493920521460625080328) (lf 2007229) (lf 2007229))) (node (node (lf 14429905047) (lf 136353133158520) (lf 101166881308710) (lf 14429905047)) (node (lf 11437512784544503578662) (lf 981896881167351862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1130500273425743892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 7231979435594699227144) (lf 3178785) (lf 3178785))) (node (node (lf 2214846491) (lf 8043591149838238384156) (lf 1071967774337515594) (lf 2214846491)) (node (lf 106115691421881) (lf 15301853242) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101206689) (lf 1130534359092019232) (lf 15101206689) (lf 15101206689)) (node (lf 3424597) (lf 1044912086343532556) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 6493929535256949604372) (lf 155659)) (node (lf 8191210140627843104918) (lf 10469457948) (lf 1044949475913433156) (lf 8191210140627843104918)) (node (lf 6644342851) (lf 117660629778496) (lf 6644342851) (lf 6644342851)) (node (lf 1099005867796758692) (lf 16443179046) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1155211) (lf 117659288002646) (lf 8560009908611962896406) (lf 1155211)) (node (lf 56628540203047) (lf 981890283426496576) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 981901275455766612) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056371) (lf 1130534361105285182) (lf 2056371) (lf 2056371))) (node (node (lf 5570224147) (lf 126452897726522) (lf 882793492458553376) (lf 5570224147)) (node (lf 4362477585) (lf 116560312827956) (lf 4362477585) (lf 4362477585)) (node (lf 46734814781461) (lf 137997836402696) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 7453178234893030866952) (lf 3293443) (lf 3293443))) (node (node (lf 1319049) (lf 1035947770391609434) (lf 1044946171204288550) (lf 1319049)) (node (lf 12953526453) (lf 1035953270835429430) (lf 12953526453) (lf 12953526453)) (node (lf 15101304989) (lf 138001058545686) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 5534689831825006821388) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3506553) (lf 936838892378947604) (lf 1204363)) (node (lf 15100813471) (lf 109961632350236) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 136352327729216) (lf 117111747289283) (lf 117111747289283)) (node (lf 135255904018658) (lf 138004682096678) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 6346382602072256233604) (lf 954862082686615563) (lf 999900282413105174) (lf 6346382602072256233604)) (node (lf 101166882259080) (lf 1008926174841929818) (lf 101166882259080) (lf 101166882259080)) (node (lf 112713566560397) (lf 1026943874704867414) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 1130525565817438282) (lf 8523800631) (lf 8523800631))) (node (node (lf 10182836931262867980292) (lf 1035933476472012864) (lf 1071957877122252832) (lf 10182836931262867980292)) (node (lf 3691405347) (lf 1117018063994028084) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 1130525561388253192) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 7453223270889304653832) (lf 3244301) (lf 3244301))) (node (node (lf 711654513434574986) (lf 1867787) (lf 114361558761520) (lf 711654513434574986)) (node (lf 12953559197) (lf 1116998268757737530) (lf 12953559197) (lf 12953559197)) (node (lf 105785658228184424395685918) (lf 138001058578458) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522875) (lf 5903633720499123699724) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 117656804573195) (lf 1071957876316946452) (lf 4630814725)) (node (lf 2886000675) (lf 9150548916650155622428) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167501956) (lf 126457259802696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8523735143) (lf 138000521019440) (lf 8523735143) (lf 8523735143))) (node (node (lf 1695889) (lf 12080734260) (lf 7010483408616565243930) (lf 1695889)) (node (lf 103915728511147) (lf 8043600170231632674868) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1035947769519194202) (lf 14027448523) (lf 14027448523)) (node (lf 16712130793) (lf 630578717172793352) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525670533) (lf 1008916276754251848) (lf 101166076182564) (lf 117108525670533)) (node (lf 101716973625493) (lf 100064014319670) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101239497) (lf 1130514566540247052) (lf 15101239497) (lf 15101239497)) (node (lf 3277079) (lf 7231916385199915925512) (lf 3277079) (lf 3277079))) (node (node (lf 121506572230797) (lf 94568469446684) (lf 1071961177267748926) (lf 121506572230797)) (node (lf 106115691372703) (lf 1117010363385823290) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818464) (lf 1130500274231050272) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293511) (lf 7010483400919983849484) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122439) (lf 125354795655196) (lf 1071971070456479764) (lf 1122439)) (node (lf 12148056227) (lf 136349911810076) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 1117015866581385312) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 138002266783818) (lf 974899) (lf 974899))) (node (node (lf 3288473609) (lf 12214951990) (lf 114361558581274) (lf 3288473609)) (node (lf 7449485359) (lf 8043645206227906461748) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 136354743697528) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 7453151213295266594824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805764245) (lf 1008922873824018516) (lf 12348604454) (lf 10805764245)) (node (lf 135802505339063) (lf 116560447045686) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350171) (lf 138002669142036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178789) (lf 8560145008904202862600) (lf 3178789) (lf 3178789))) (node (node (lf 2080595991) (lf 9150395794262824747036) (lf 1071978769453793374) (lf 2080595991)) (node (lf 106115691323553) (lf 1032250) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 1130500274499485732) (lf 1859683) (lf 1859683)) (node (lf 3359063) (lf 882806691430170636) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 8559964871516177481748) (lf 548883)) (node (lf 53330676293661) (lf 918839887569354780) (lf 122059750096966) (lf 53330676293661)) (node (lf 13624713411) (lf 119859653066816) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 134703328296998) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1155085) (lf 1409035) (lf 101165136396310) (lf 1155085)) (node (lf 10847144912193109417990) (lf 119860459044954) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416455883) (lf 1035953272848695380) (lf 120410416455883) (lf 120410416455883)) (node (lf 9224480056518695862450) (lf 1130525565414785092) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 136348502523962) (lf 828759099197227040) (lf 14161191059)) (node (lf 12953460911) (lf 9150548929844295155764) (lf 12953460911) (lf 12953460911)) (node (lf 186922681532436) (lf 134702523547656) (lf 186922681532436) (lf 186922681532436)) (node (lf 3482023) (lf 6493974564656153624584) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 119855223881739) (lf 1044957166320730150) (lf 1269787)) (node (lf 16711622837) (lf 126456051843126) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 134700241305622) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 666609713215078412) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597603) (lf 3416479) (lf 81368558387220) (lf 1597603)) (node (lf 15100813469) (lf 112160656048156) (lf 15100813469) (lf 15100813469)) (node (lf 125907840344261) (lf 116561655005256) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500755017) (lf 1130511270018580522) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 253969) (lf 963869285632622644) (lf 8191210135125922136086) (lf 253969)) (node (lf 127555698294920) (lf 1035951071141085280) (lf 127555698294920) (lf 127555698294920)) (node (lf 121509793800333) (lf 125358687895638) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 138003609157726) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925139) (lf 12886040640) (lf 8191237162221244547104) (lf 12147925139)) (node (lf 12148170899) (lf 12080627764) (lf 12148170899) (lf 12148170899)) (node (lf 16577716439) (lf 1130491476795719692) (lf 16577716439) (lf 16577716439)) (node (lf 3162383) (lf 882780298319020040) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 15435874315) (lf 114361021022256) (lf 981871590588432522)) (node (lf 1564735) (lf 116561923440698) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1130514567479771162) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375425) (lf 7231799293808627335180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 810733704162213916) (lf 882786895523250196) (lf 10000375941)) (node (lf 11476967587) (lf 8486484144393913319452) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 14228750420) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523735087) (lf 1103503966308384816) (lf 8523735087) (lf 8523735087))) (node (node (lf 1302663) (lf 864791193073483830) (lf 738675005982015514) (lf 1302663)) (node (lf 97318390243469) (lf 9150404814656219037748) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 15302656096) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 7453115184498247565320) (lf 2056411) (lf 2056411))) (node (node (lf 1237015) (lf 13422878792) (lf 936853187104063524) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8265006136212335362102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745097) (lf 1103509461450686476) (lf 1745097) (lf 1745097)) (node (lf 3195163) (lf 855785093397463048) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 1035922482765021212) (lf 999906881764573252) (lf 103914386137229)) (node (lf 105565935485086) (lf 14630469690) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321425) (lf 134700912394272) (lf 15101321425) (lf 15101321425)) (node (lf 3162443) (lf 8560009903114404757516) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 10469212171) (lf 7010456384819777716246) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 981883686356729908) (lf 12148121765) (lf 12148121765)) (node (lf 1477237857281671176) (lf 16644669560) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1666396739890462770) (lf 138003608961118) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879456909) (lf 100064887291958) (lf 936856484967907354) (lf 11879456909)) (node (lf 4228243495) (lf 105565196386356) (lf 4228243495) (lf 4228243495)) (node (lf 5839151123) (lf 16644030584) (lf 5839151123) (lf 5839151123)) (node (lf 17249018081) (lf 8781316786604770230280) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805764233) (lf 1117009264881107028) (lf 127555697704998) (lf 10805764233)) (node (lf 9076653869361651925142) (lf 1026938374999162934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1103512760522489876) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 8191237149027105013768) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 999903577189695550) (lf 6375596055)) (node (lf 106115288670369) (lf 900825487046672448) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1130507971080994852) (lf 15504023779) (lf 15504023779)) (node (lf 3359067) (lf 999900281742016524) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 8191048004439824875540) (lf 1138821)) (node (lf 10625756967207516225564) (lf 8265006121918684200988) (lf 1044949476316086346) (lf 10625756967207516225564)) (node (lf 15235375299) (lf 8486511185782886891584) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 138002265882662) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1206980094371930122) (lf 819754097288069172) (lf 7231916392896497319958) (lf 1206980094371930122)) (node (lf 15637815461) (lf 981901278542774356) (lf 15637815461) (lf 15637815461)) (node (lf 927853687049044106) (lf 126458065109076) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007221) (lf 16443375686) (lf 2007221) (lf 2007221))) (node (node (lf 7748434236364146507923) (lf 900825487650652224) (lf 8560081971703559094304) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 9150566944242804670516) (lf 12953460881) (lf 12953460881)) (node (lf 14832803989) (lf 1103489669972656136) (lf 14832803989) (lf 14832803989)) (node (lf 3178761) (lf 720650711867850760) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 1035951068658057312) (lf 101166478835754) (lf 50031738724379)) (node (lf 2039993) (lf 1116992771602710582) (lf 2039993) (lf 2039993)) (node (lf 53332690034719) (lf 1130525562327777302) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359031) (lf 7010429357724455305228) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 7231916391796985692180) (lf 1409359877)) (node (lf 15100813457) (lf 8486457122796149047324) (lf 15100813457) (lf 15100813457)) (node (lf 117111747289221) (lf 117661166649416) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257893) (lf 1103503965905731626) (lf 15638257893) (lf 15638257893))) (node (node (lf 385055) (lf 125356406267956) (lf 114359276191766) (lf 385055)) (node (lf 1342097980609806346) (lf 136354744074360) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990906280989720716) (lf 136353804124246) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 1130531064717836382) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136283283) (lf 105562176995392) (lf 999887084515278880) (lf 117110136283283)) (node (lf 1482805) (lf 954863182198292534) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 137998104838156) (lf 15101255893) (lf 15101255893)) (node (lf 3293455) (lf 999873890375483400) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 126452897923174) (lf 999913478297468976) (lf 15944730714125)) (node (lf 69823350956087) (lf 981901273039798330) (lf 69823350956087) (lf 69823350956087)) (node (lf 8265145767599913156766) (lf 1130531060154433562) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522881) (lf 8559964867118130970636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 900805696709787676) (lf 114359141974036) (lf 13221666949)) (node (lf 15235113123) (lf 123155772080156) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 125358688534614) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040706222) (lf 1103512762401538096) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695903) (lf 954863185621057590) (lf 1044919782924927002) (lf 1695903)) (node (lf 792728653582860428) (lf 981883680853540916) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556937) (lf 136354475212896) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 5682263782215928414216) (lf 2105589) (lf 2105589))) (node (node (lf 10256777044239291965446) (lf 117661435486294) (lf 1044949473765949476) (lf 10256777044239291965446)) (node (lf 30239992635415) (lf 864791192469504054) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 134700106825748) (lf 2040009) (lf 2040009)) (node (lf 3391773) (lf 114361558433800) (lf 3391773) (lf 3391773))) (node (node (lf 8117414157133615939724) (lf 810733698726395932) (lf 122058139484230) (lf 8117414157133615939724)) (node (lf 35738356162593) (lf 1117015860944044090) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 1103503965234642976) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293515) (lf 882782497342275596) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122437) (lf 98967590330420) (lf 720658406301761558) (lf 1122437)) (node (lf 15369412773) (lf 963870387358842934) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 1026938377012428884) (lf 13490495625) (lf 13490495625)) (node (lf 2007251) (lf 138004682702958) (lf 2007251) (lf 2007251))) (node (node (lf 11879587985) (lf 13690683403) (lf 8781559990880253329434) (lf 11879587985)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1130484879457419272) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 828744803935240200) (lf 3162371) (lf 3162371))) (node (node (lf 1237129) (lf 1008923973335646294) (lf 1044939574134423590) (lf 1237129)) (node (lf 12416639157) (lf 1026940574022451254) (lf 12416639157) (lf 12416639157)) (node (lf 9224362949183415074970) (lf 1130491477466808342) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 1071931485487415304) (lf 3309863) (lf 3309863))) (node (node (lf 12819112095) (lf 100066027552796) (lf 1044949475510779966) (lf 12819112095)) (node (lf 9445602264933595545776) (lf 13691781184) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15504007331) (lf 1130514568150859812) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 1044912086343794700) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 5903633724897170210836) (lf 155653)) (node (lf 12819095703) (lf 954848888547131420) (lf 1071964470836248644) (lf 12819095703)) (node (lf 1597507) (lf 9150539929242110165056) (lf 1597507) (lf 1597507)) (node (lf 1099005867797004452) (lf 138000118136870) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 221195) (lf 109962706608200) (lf 720658408449245206) (lf 221195)) (node (lf 125906229436549) (lf 116559775957050) (lf 125906229436549) (lf 125906229436549)) (node (lf 15638012041) (lf 8486484175180238897236) (lf 15638012041) (lf 15638012041)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 119852807700491) (lf 936838893184253984) (lf 1543675923)) (node (lf 1071961176731410602) (lf 1117004869854494772) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 14698569875) (lf 1130491476527284232) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 8191029983444245594120) (lf 3252619) (lf 3252619))) (node (node (lf 1220745) (lf 117656804900950) (lf 13959217190) (lf 1220745)) (node (lf 1515703) (lf 8486511180285328752694) (lf 1515703) (lf 1515703)) (node (lf 14832853149) (lf 1103478675795738646) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 8560289124092278980616) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204359) (lf 3424633) (lf 936836693355659284) (lf 1204359)) (node (lf 106113677910173) (lf 864776898818342940) (lf 106113677910173) (lf 106113677910173)) (node (lf 1459205866317692932) (lf 1117018064799334464) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 130857454854370) (lf 134705744511014) (lf 130857454854370) (lf 130857454854370))) (node (node (lf 112710479093893) (lf 900818886352863243) (lf 101165136658454) (lf 112710479093893)) (node (lf 15637881009) (lf 981902378054402134) (lf 15637881009) (lf 15637881009)) (node (lf 121510062301387) (lf 1026940576169934934) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147447) (lf 134706147213382) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190509573) (lf 981890281211904064) (lf 114361558630432) (lf 46731190509573)) (node (lf 3557187619) (lf 1008905281033994292) (lf 3557187619) (lf 3557187619)) (node (lf 47834326425623) (lf 134704134160392) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326217) (lf 6493992579054663139336) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 123154363039840) (lf 1044949474168602666) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1008911876090232890) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 137999044362266) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391803) (lf 8191020978444014092300) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 9060171787) (lf 101165002440724) (lf 4630618117)) (node (lf 2885984291) (lf 8265105201110486532124) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 1035953272043389000) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016073) (lf 1103486374122078256) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187975) (lf 12080021511) (lf 1071971070590697494) (lf 1187975)) (node (lf 94569476931722) (lf 819754092120686644) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1117018066544164954) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 5534653800828964536328) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14295408773) (lf 954873081494143048) (lf 101166075920420) (lf 14295408773)) (node (lf 169328347742228) (lf 1035927976698921014) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711868617) (lf 1130507969470382092) (lf 16711868617) (lf 16711868617)) (node (lf 3162391) (lf 936842190108573704) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 1032203) (lf 114361961480254) (lf 88521223397517)) (node (lf 96111964126363120197550110) (lf 116556688949306) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1843297) (lf 137999447015456) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 720652908743622668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 963856091493089308) (lf 8560199058696801173524) (lf 188423)) (node (lf 1315079680977813508) (lf 125354795581468) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1646665) (lf 14631403610) (lf 1646665) (lf 1646665)) (node (lf 860209) (lf 16443179078) (lf 860209) (lf 860209))) (node (node (lf 2214731789) (lf 1035927978913873974) (lf 882806692369694746) (lf 2214731789)) (node (lf 3288719403) (lf 98964502691892) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 126459139047526) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1810621) (lf 828743704423596040) (lf 1810621) (lf 1810621))) (node (node (lf 118209782145171) (lf 13691314302) (lf 114361020842022) (lf 118209782145171)) (node (lf 11437512784544503578646) (lf 13691699254) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 1103486372243030036) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211553) (lf 855758700689211400) (lf 3211553) (lf 3211553))) (node (node (lf 2214846487) (lf 8264952078723155656732) (lf 122059750834270) (lf 2214846487)) (node (lf 106115691421873) (lf 15435874362) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821409) (lf 137999715450916) (lf 17248821409) (lf 17248821409)) (node (lf 3473749) (lf 828759097855049740) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286731) (lf 3309923) (lf 7231799298206673846292) (lf 286731)) (node (lf 1318945) (lf 1116978477548388380) (lf 8560289157077627813956) (lf 1318945)) (node (lf 5033746499) (lf 8265123235300205346880) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 16845832230) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 123156845821963) (lf 828752501456273430) (lf 1269899)) (node (lf 10846928735012479320070) (lf 12886310976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1486230763019452426) (lf 123159530176596) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1859795) (lf 134703328313412) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 126453166161978) (lf 87965628153888) (lf 10134659219)) (node (lf 1369129474381430800) (lf 9150539922645040398388) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 186922681647172) (lf 1130496974085505032) (lf 186922681647172) (lf 186922681647172)) (node (lf 3318163) (lf 936833394015420424) (lf 3318163) (lf 3318163))) (node (node (lf 1515681) (lf 14630871130) (lf 1071967769371164710) (lf 1515681)) (node (lf 12953526453) (lf 15302311990) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 1130507970141470742) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 5682263784414951669772) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3539321) (lf 8191093040436098662420) (lf 1597579)) (node (lf 123708011454623) (lf 900805695837372444) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311491) (lf 12885934144) (lf 125907840311491) (lf 125907840311491)) (node (lf 1908841) (lf 1130500274902138922) (lf 1908841) (lf 1908841))) (node (node (lf 7526974222789667537028) (lf 954862086377865268) (lf 1044936278686892054) (lf 7526974222789667537028)) (node (lf 127555698294948) (lf 1035947772606201946) (lf 127555698294948) (lf 127555698294948)) (node (lf 121510062301381) (lf 1008923972731666518) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986798679) (lf 1103509465611436106) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981046450943836164) (lf 1035933476740448320) (lf 936853186835628064) (lf 10182981046450943836164)) (node (lf 3959840787) (lf 125356406194228) (lf 3959840787) (lf 3959840787)) (node (lf 12618104419007622332438) (lf 1103509461182251016) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 792708304429432840) (lf 3260685) (lf 3260685))) (node (node (lf 8043492070650799079562) (lf 1867915) (lf 8781505959779352690736) (lf 8043492070650799079562)) (node (lf 12685058221) (lf 105561572507706) (lf 12685058221) (lf 12685058221)) (node (lf 105785658223678075989245982) (lf 1130507970409906202) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244351) (lf 675616912469835788) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9463472261) (lf 136348502523915) (lf 855765297758978068) (lf 9463472261)) (node (lf 3422871587) (lf 963856090620674076) (lf 3422871587) (lf 3422871587)) (node (lf 47833655337027) (lf 136352864600136) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449927759) (lf 1130514568956166192) (lf 7449927759) (lf 7449927759))) (node (node (lf 1302667) (lf 1116991672695062580) (lf 720660607472500762) (lf 1302667)) (node (lf 97318390292621) (lf 8264961099116549947444) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966989007) (lf 136354072559706) (lf 14966989007) (lf 14966989007)) (node (lf 17249018089) (lf 6272523563778688778248) (lf 17249018089) (lf 17249018089))) (node (node (lf 117110136348821) (lf 1008916277022687304) (lf 114361558663204) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 7379562420672666271798) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 138002669076492) (lf 16711950549) (lf 16711950549)) (node (lf 3293463) (lf 7453277314084833198088) (lf 3293463) (lf 3293463))) (node (node (lf 88521223348365) (lf 963864888726962204) (lf 107764488126532) (lf 88521223348365)) (node (lf 864796144030826654) (lf 117656200593466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 23623114784) (lf 134702523744288) (lf 23623114784) (lf 23623114784)) (node (lf 3342663) (lf 720652910891106316) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1237127) (lf 125354795687964) (lf 8560289130689348747284) (lf 1237127)) (node (lf 15369281699) (lf 10470015004) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1867980) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 16443375800) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 1116992772206690358) (lf 999900282681540634) (lf 3288604689)) (node (lf 3154468903) (lf 8265006135112823734324) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 136354877866086) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 936830095480487944) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659209) (lf 125358553751636) (lf 111063023042598) (lf 10134659209)) (node (lf 105015642841239) (lf 954863185017077814) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510733373595) (lf 1103503964429336596) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195173) (lf 8781505937789120135176) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 810733703289798684) (lf 1071984267011932264) (lf 4228112411)) (node (lf 141300197744817) (lf 136347898544186) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913024067) (lf 134702523777060) (lf 6913024067) (lf 6913024067)) (node (lf 3408215) (lf 101164465569804) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 828747003763834900) (lf 548899)) (node (lf 53330676293649) (lf 7822284264148849655836) (lf 127557308317766) (lf 53330676293649)) (node (lf 14161584323) (lf 9150566950839874437184) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 138001863180326) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887580933094851559428) (lf 1409163) (lf 882787994900414486) (lf 9887580933094851559428)) (node (lf 88859811120685952352403462) (lf 15302492332) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 15302557780) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040053) (lf 1103509465208782916) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 136348770959418) (lf 7231916398394055458848) (lf 10403111059)) (node (lf 12953460909) (lf 1026940573888233524) (lf 12953460909) (lf 12953460909)) (node (lf 14295916741) (lf 138001058430984) (lf 14295916741) (lf 14295916741)) (node (lf 3514795) (lf 828750301493461000) (lf 3514795) (lf 3514795))) (node (node (lf 32437673631771) (lf 119856096591962) (lf 1071978764487606310) (lf 32437673631771)) (node (lf 1581241) (lf 1035927978309894198) (lf 1581241) (lf 1581241)) (node (lf 53332690034775) (lf 137998776188950) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 6272559594774731063308) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 114359141711892) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 7896161312436369653788) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 954873080621727816) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032777) (lf 138000118366250) (lf 8121032777) (lf 8121032777))) (node (node (lf 385041) (lf 981883680853491723) (lf 936856484699471894) (lf 385041)) (node (lf 1400875) (lf 15033794656) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 126458199326806) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130775) (lf 134705745363048) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295408787) (lf 1116998268757737479) (lf 8560172043696106668064) (lf 14295408787)) (node (lf 12282388643) (lf 1116991672091082804) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 1103472078054785036) (lf 14967038103) (lf 14967038103)) (node (lf 3211535) (lf 74771488620552) (lf 3211535) (lf 3211535))) (node (node (lf 1286173) (lf 15436177510) (lf 1044931877553094704) (lf 1286173)) (node (lf 35738356244535) (lf 15302492218) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099727) (lf 138002669191194) (lf 122610245099727) (lf 122610245099727)) (node (lf 3408193) (lf 7453160222693544607756) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 819740903148535836) (lf 936856484565254164) (lf 11074117765)) (node (lf 12013838499) (lf 119857237147676) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1117009269511618644) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040902862) (lf 1130525564072607792) (lf 16040902862) (lf 16040902862))) (node (node (lf 1433735) (lf 864791193341919286) (lf 101165404831770) (lf 1433735)) (node (lf 103915728511117) (lf 819754096684089396) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1117018066946818144) (lf 16040845519) (lf 16040845519)) (node (lf 2105595) (lf 936825697433911304) (lf 2105595) (lf 2105595))) (node (node (lf 10256632915856606773254) (lf 1117002667811340360) (lf 8781505953182282924068) (lf 10256632915856606773254)) (node (lf 9002857885867424645268) (lf 1026926280371077174) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2040021) (lf 1130534357749841932) (lf 2040021) (lf 2040021)) (node (lf 3244315) (lf 882806691161735176) (lf 3244315) (lf 3244315))) (node (node (lf 6936696433977169445004) (lf 11544002588) (lf 1044942878038360132) (lf 6936696433977169445004)) (node (lf 864796144030826654) (lf 1117012562409111610) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17248821471) (lf 137999447277600) (lf 17248821471) (lf 17248821471)) (node (lf 3195211) (lf 738667307253137420) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740205138888510980100) (lf 10470121500) (lf 7231817313704694988822) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 12081004596) (lf 11611185285) (lf 11611185285)) (node (lf 14027399365) (lf 1671294) (lf 14027399365) (lf 14027399365)) (node (lf 2023669) (lf 134705745166440) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 105562444922938) (lf 909811792090808346) (lf 14026940557)) (node (lf 7449468967) (lf 9150449850652492824628) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 1103458883646619656) (lf 14430150867) (lf 14430150867)) (node (lf 17249018049) (lf 5682272789415183171592) (lf 17249018049) (lf 17249018049))) (node (node (lf 12416458903) (lf 116557293273172) (lf 130854232637478) (lf 12416458903)) (node (lf 1107986675685277846) (lf 117659958689846) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956933029675210) (lf 1130534358286712852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 114358336667656) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 8264961085922410414108) (lf 1044939574134489150) (lf 6375858207)) (node (lf 141300197695665) (lf 954875284074168384) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789635) (lf 1103489671851704356) (lf 15369789635) (lf 15369789635)) (node (lf 3391835) (lf 1044936278015803404) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3473779) (lf 8559982885914686996500) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 1026926278626246684) (lf 8781695125257353756746) (lf 87046201075363972919820304)) (node (lf 1017928978064244931) (lf 123158187999296) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 108203214782563847118798886) (lf 16443375654) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 95118293082253) (lf 819754097556504628) (lf 936845489583030294) (lf 95118293082253)) (node (lf 12416491657) (lf 1035944474071318612) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300426) (lf 136353669906516) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2023543) (lf 16846028870) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 900825487919087680) (lf 855785095008075808) (lf 1220629)) (node (lf 864788446912544912) (lf 981883683269722164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295802005) (lf 134699301781512) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 7453205256490795139080) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 15033491552) (lf 114361558712362) (lf 50031738740763)) (node (lf 34638576050203) (lf 900825483422728250) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690001999) (lf 1103509462121775126) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408183) (lf 7231790286609372577804) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 792714902975676436) (lf 2483101701)) (node (lf 15101075617) (lf 116558702215196) (lf 15101075617) (lf 15101075617)) (node (lf 125907840311429) (lf 963880279876485192) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016103) (lf 1130525563669954602) (lf 16712016103) (lf 16712016103))) (node (node (lf 647199) (lf 125356405587979) (lf 999881586957139990) (lf 647199)) (node (lf 1342104577880973322) (lf 15302230142) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1695823) (lf 1026943874973302874) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 1130534363252768862) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312389) (lf 105561572507659) (lf 1044923081460072480) (lf 10537312389)) (node (lf 29140480991253) (lf 963870381587251254) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150857) (lf 1130496974353940492) (lf 14430150857) (lf 14430150857)) (node (lf 3326223) (lf 1044909887320277000) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 126453166358630) (lf 1044949474571255856) (lf 18143888187405)) (node (lf 69823350956079) (lf 1008922871206674490) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708973726) (lf 1130534358689366042) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3547567) (lf 828747003226963980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 112160656121884) (lf 999880487445512212) (lf 13221798021)) (node (lf 1017911383730454691) (lf 1008892086894460956) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 98531217785703672605851654) (lf 14362968150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407076245678) (lf 1130534360165761072) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695919) (lf 963870384875814966) (lf 828755800259641370) (lf 1695919)) (node (lf 846773498580123788) (lf 1008905279020417076) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 123709085556881) (lf 15033417824) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105565) (lf 5903624711100845686792) (lf 2105565) (lf 2105565))) (node (node (lf 84023517546408279781031942) (lf 15302492167) (lf 101166478606374) (lf 84023517546408279781031942)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867253227720) (lf 137998641709076) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3440925) (lf 999900281473581064) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 127555697705030) (lf 8117414155484147122316)) (node (lf 175926223028272) (lf 126459138850874) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305041) (lf 1130525562998865952) (lf 15101305041) (lf 15101305041)) (node (lf 3342667) (lf 909804095509151756) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1187977) (lf 100067101958198) (lf 6493974572352735019030) (lf 1187977)) (node (lf 15369281669) (lf 981884785868357686) (lf 15369281669) (lf 15369281669)) (node (lf 128106595131529) (lf 117661971955796) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007219) (lf 1130511271360757822) (lf 2007219) (lf 2007219))) (node (node (lf 14027071633) (lf 116557292929082) (lf 8781650062872800903194) (lf 14027071633)) (node (lf 16040468655) (lf 900818889976905780) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1103464381204840456) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 7231799291609604079624) (lf 3187075) (lf 3187075))) (node (node (lf 1515671) (lf 1008923970718318603) (lf 1071961172301299750) (lf 1515671)) (node (lf 12416639157) (lf 8486484158687564480566) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 1103472078725873686) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 936859782294880264) (lf 3326247) (lf 3326247))) (node (node (lf 14966595743) (lf 9150404801462079504412) (lf 1071971073275052094) (lf 14966595743)) (node (lf 9445602264933595545760) (lf 1117004870659801152) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1035953273856082082) (lf 134704134389796) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3318163) (lf 999913475881549836) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 6051207677487115059220) (lf 286725)) (node (lf 14966579351) (lf 981870486714007580) (lf 936859786321412164) (lf 14966579351)) (node (lf 4765294659) (lf 954868682575216704) (lf 4765294659) (lf 4765294659)) (node (lf 9003056068993060733092) (lf 134701985955878) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 352267) (lf 13691617419) (lf 936836693489877014) (lf 352267)) (node (lf 8412526040113556504708) (lf 119858310889530) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249731208) (lf 119860995244116) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2056419) (lf 1103509464806129726) (lf 2056419) (lf 2056419))) (node (node (lf 1812111379) (lf 123154362794042) (lf 8560027928508030550048) (lf 1812111379)) (node (lf 1450033) (lf 112162266660916) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1103472077786349576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3260675) (lf 5903651732698609958920) (lf 3260675) (lf 3260675))) (node (node (lf 1515669) (lf 1008926169741606923) (lf 122052099489830) (lf 1515669)) (node (lf 16711622839) (lf 123157516910646) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1130500273559961622) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 8781650052977196253192) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3449251) (lf 8191075026037589147668) (lf 1335431)) (node (lf 123705863954589) (lf 7822320292945868685340) (lf 123705863954589) (lf 123705863954589)) (node (lf 112713432342723) (lf 125357211500608) (lf 112713432342723) (lf 112713432342723)) (node (lf 135255501365474) (lf 138004279394342) (lf 135255501365474) (lf 135255501365474))) (node (node (lf 112711552835717) (lf 900818890849321012) (lf 909828289865531414) (lf 112711552835717)) (node (lf 15637815433) (lf 125358688272470) (lf 15637815433) (lf 15637815433)) (node (lf 114912724082829) (lf 119861129461846) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800679) (lf 138004682096710) (lf 8523800679) (lf 8523800679))) (node (node (lf 46732801187861) (lf 1008911876090232839) (lf 999900283084193824) (lf 46732801187861)) (node (lf 3557187603) (lf 1035953270701211700) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 138002669043720) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 828752500516749320) (lf 3178765) (lf 3178765))) (node (node (lf 120407194837147) (lf 126459139121254) (lf 882806693846089776) (lf 120407194837147)) (node (lf 12953559221) (lf 125357210992698) (lf 12953559221) (lf 12953559221)) (node (lf 69825364418639) (lf 1130496975293464602) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440955) (lf 8559955859918876213260) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 105562176487435) (lf 114361558532116) (lf 2483200005)) (node (lf 3422855203) (lf 1026938373254332444) (lf 3422855203) (lf 3422855203)) (node (lf 8412670170696942895236) (lf 15302459464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117020816129425608) (lf 1130507971886301232) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302673) (lf 12080701492) (lf 8560289131788860375062) (lf 1302673)) (node (lf 95668988559498) (lf 7084369478396991160372) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 125358956331098) (lf 7449731143) (lf 7449731143)) (node (lf 25233924214) (lf 5682227753418909384712) (lf 25233924214) (lf 25233924214))) (node (node (lf 14295670933) (lf 963880280480464968) (lf 936845490522554404) (lf 14295670933)) (node (lf 99517816152213) (lf 12214288438) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761481) (lf 134699570216972) (lf 1761481) (lf 1761481)) (node (lf 3211543) (lf 828759097586614280) (lf 3211543) (lf 3211543))) (node (node (lf 103914386186389) (lf 1138814) (lf 999903583229689918) (lf 103914386186389)) (node (lf 96114251527134608588390430) (lf 981902372551442490) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 23623114846) (lf 1130496975696117792) (lf 23623114846) (lf 23623114846)) (node (lf 3227975) (lf 6493974566855176880140) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 981870486713761799) (lf 999913476418420756) (lf 319495)) (node (lf 160532187619332) (lf 126454307012636) (lf 160532187619332) (lf 160532187619332)) (node (lf 57729259987013) (lf 1117012568046501978) (lf 57729259987013) (lf 57729259987013)) (node (lf 202317522337840) (lf 16845832262) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 3288473613) (lf 1035927979182309430) (lf 101165405093914) (lf 3288473613)) (node (lf 3288719399) (lf 7379562419573154644020) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 16644866168) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058959936684220) (lf 7231790284410349322248) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 118209782210711) (lf 963886877550231636) (lf 104465953177638) (lf 118209782210711)) (node (lf 11437512780695877238806) (lf 8265096208204882935862) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275482) (lf 1130507970007253012) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244321) (lf 7453340364479616499720) (lf 3244321) (lf 3244321))) (node (node (lf 4228128799) (lf 1026919681556381724) (lf 127557308973160) (lf 4228128799)) (node (lf 106115691389105) (lf 126452293746746) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 1130496975964553252) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490133) (lf 8191147079233580695564) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 675621312663830548) (lf 548875)) (node (lf 53330676293663) (lf 85770363158556) (lf 1044946171204288582) (lf 53330676293663)) (node (lf 5570617411) (lf 1026940574693539904) (lf 5570617411) (lf 5570617411)) (node (lf 57731273482279) (lf 134702925594662) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1400971) (lf 15302230151) (lf 936838892513165334) (lf 1400971)) (node (lf 10847144907794593103878) (lf 125357748748360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175256455500754599946) (lf 9150593983432754987092) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1859763) (lf 138001863196740) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 475147) (lf 114359947018272) (lf 10403094675)) (node (lf 11879702701) (lf 1026938374864945204) (lf 11879702701) (lf 11879702701)) (node (lf 186922681647124) (lf 1103478674856214536) (lf 186922681647124) (lf 186922681647124)) (node (lf 3326211) (lf 6051252706886319079432) (lf 3326211) (lf 3326211))) (node (node (lf 1515657) (lf 1117012563415990362) (lf 122059750096934) (lf 1515657)) (node (lf 1515701) (lf 1117018064128245814) (lf 1515701) (lf 1515701)) (node (lf 14832803997) (lf 1103489670912180246) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 5903624713299868942348) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3187075) (lf 101165002178580) (lf 1335443)) (node (lf 10805813393) (lf 13691486236) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182403) (lf 1116998269160849472) (lf 125908377182403) (lf 125908377182403)) (node (lf 8121032807) (lf 138001058709546) (lf 8121032807) (lf 8121032807))) (node (node (lf 7527046280383705464964) (lf 963869285364187188) (lf 1071957876451164182) (lf 7527046280383705464964)) (node (lf 127555161325704) (lf 14631141466) (lf 127555161325704) (lf 127555161325704)) (node (lf 114912724033677) (lf 1035953272982913110) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 1130531063375659082) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981059645083369476) (lf 12886007872) (lf 882793492593016864) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 126455917625396) (lf 12282405043) (lf 12282405043)) (node (lf 14967038163) (lf 1130534357481406472) (lf 14967038163) (lf 14967038163)) (node (lf 3293453) (lf 101164196872200) (lf 3293453) (lf 3293453))) (node (node (lf 981871590655615114) (lf 136354743771256) (lf 936856486444302384) (lf 981871590655615114)) (node (lf 12685058205) (lf 13422362682) (lf 12685058205) (lf 12685058205)) (node (lf 123710025195735) (lf 134700509741082) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277119) (lf 6493929530858903093260) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 94568469200907) (lf 936853186030321684) (lf 11074084997)) (node (lf 6644097059) (lf 8265123215508996046876) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 13422805064) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449927727) (lf 134704134488112) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433739) (lf 98965107228724) (lf 936836693758312474) (lf 1433739)) (node (lf 95119232770189) (lf 1026920782678638644) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 14630764634) (lf 16040730831) (lf 16040730831)) (node (lf 16712016057) (lf 6493884492663606050824) (lf 16712016057) (lf 16712016057))) (node (node (lf 117110136283269) (lf 125357748445256) (lf 1044936279626416164) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 7822284278442500816950) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843413) (lf 1103503963892465676) (lf 1843413) (lf 1843413)) (node (lf 3326231) (lf 936845488643506184) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638221) (lf 981879287236476956) (lf 909834889216999492) (lf 103914654638221)) (node (lf 105565935550638) (lf 1008926169741606970) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321437) (lf 138001058627616) (lf 15101321437) (lf 15101321437)) (node (lf 3408201) (lf 936836692818788364) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1122313) (lf 1035913685531148316) (lf 5903651740395191353366) (lf 1122313)) (node (lf 125905692565667) (lf 1116978477951549468) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477237857281687620) (lf 15302492286) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 811059) (lf 16846028984) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 8781505947684724785178) (lf 9731940489)) (node (lf 4228243499) (lf 1026926280236859444) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 15436071014) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 8191020976244990836744) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12416376981) (lf 14228185172) (lf 13960151078) (lf 12416376981)) (node (lf 855785096552530070) (lf 8043744286519220420662) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610245066907) (lf 1103509461987557396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 7453367386077380771848) (lf 3227941) (lf 3227941))) (node (node (lf 6375596059) (lf 819740897981153308) (lf 936856487383826494) (lf 6375596059)) (node (lf 106115557171377) (lf 8265042170506912530496) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 138001058660388) (lf 6913024035) (lf 6913024035)) (node (lf 3424599) (lf 909828289194442764) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 7010456383720266088468) (lf 77978150488493595035746308)) (node (lf 10625612834976808796176) (lf 7896071240443822080028) (lf 1044957166320730182) (lf 10625612834976808796176)) (node (lf 15235326147) (lf 981890280339488832) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 16442245158) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 9887580933094851559428) (lf 136350985674872) (lf 114359275929622) (lf 9887580933094851559428)) (node (lf 12416589989) (lf 1671340) (lf 12416589989) (lf 12416589989)) (node (lf 120410416439491) (lf 1117018066141511764) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007269) (lf 1130534361507938372) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 9060728890) (lf 792721500045443104) (lf 12013756563)) (node (lf 11879686289) (lf 8486484157588052852788) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 1103486371437723656) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 7010483398720960593928) (lf 3547567) (lf 3547567))) (node (node (lf 32437539397651) (lf 125359358738439) (lf 792726997603581994) (lf 32437539397651)) (node (lf 16711688377) (lf 136351656640566) (lf 16711688377) (lf 16711688377)) (node (lf 53332690034767) (lf 1130514567211335702) (lf 53332690034767) (lf 53332690034767)) (node (lf 3506485) (lf 6493920523659648335884) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1089541) (lf 3383707) (lf 999880487445250068) (lf 1089541)) (node (lf 123708011454621) (lf 8043735265026314502172) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 8043744296414825070664) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835916005) (lf 1130514568553513002) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 647185) (lf 981883684142137396) (lf 8191237156723686408214) (lf 647185)) (node (lf 32438747488291) (lf 126459139424358) (lf 32438747488291) (lf 32438747488291)) (node (lf 990906280989769868) (lf 9150621006130030886998) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 138004682899566) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626131) (lf 1116998269764829248) (lf 909815090625691680) (lf 99516339626131)) (node (lf 12282388627) (lf 864791188308705334) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 1130493675819008012) (lf 16577650839) (lf 16577650839)) (node (lf 3244303) (lf 909801896485896200) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236565) (lf 1117019160485757030) (lf 1071953475719970864) (lf 18143888236565)) (node (lf 35738356244527) (lf 1671226) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610245099679) (lf 1103503964831989786) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440961) (lf 936831195260567564) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221601413) (lf 864776899690758172) (lf 8191237155624174780436) (lf 13221601413)) (node (lf 15235063971) (lf 981870489130188828) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 116561923784788) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040902830) (lf 1103509463866605616) (lf 16040902830) (lf 16040902830))) (node (node (lf 1695879) (lf 900819990092513334) (lf 84667093270554) (lf 1695879)) (node (lf 103915460010125) (lf 864790088797077556) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065200842) (lf 125359358984288) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2056413) (lf 8190984947447971807240) (lf 2056413) (lf 2056413))) (node (node (lf 10256777031044682629126) (lf 109960223506504) (lf 936856485638996004) (lf 10256777031044682629126)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 1103464382010146836) (lf 1843401) (lf 1843401)) (node (lf 3277083) (lf 101164197134344) (lf 3277083) (lf 3277083))) (node (node (lf 8117288054694580748428) (lf 1116987276057837596) (lf 111063023042630) (lf 8117288054694580748428)) (node (lf 105015575691422) (lf 119855223881786) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321377) (lf 1130514567882424352) (lf 15101321377) (lf 15101321377)) (node (lf 3244363) (lf 936838891842076684) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989884648439812) (lf 1116978478555529244) (lf 693636810684973078) (lf 1188989884648439812)) (node (lf 15369347237) (lf 1116991675178090548) (lf 15369347237) (lf 15369347237)) (node (lf 128107132035269) (lf 136353133084792) (lf 128107132035269) (lf 128107132035269)) (node (lf 2056437) (lf 138004280049768) (lf 2056437) (lf 2056437))) (node (node (lf 11879456905) (lf 109960223064122) (lf 114359544627226) (lf 11879456905)) (node (lf 7449600047) (lf 864790092957876276) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 1130480481410842632) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 5903633718300100444168) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319063) (lf 981902375571374166) (lf 104458302767142) (lf 1319063)) (node (lf 1107989974287310998) (lf 963870384271835190) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 9224371956933029675162) (lf 1130488178931875862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 999873890375745544) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 1026920781068025884) (lf 1071961172301365310) (lf 10805829787)) (node (lf 141300197630113) (lf 1008918479602712640) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 134701180829732) (lf 15369789603) (lf 15369789603)) (node (lf 3440987) (lf 1071957875780075532) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 828750302298767380) (lf 1335429)) (node (lf 10625756967207516225552) (lf 8486367050803601473564) (lf 8781695136252470034526) (lf 10625756967207516225552)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 16846028838) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112710479126669) (lf 98965375107124) (lf 8560081966206000955414) (lf 112710479126669)) (node (lf 15637880997) (lf 14228488276) (lf 15637880997) (lf 15637880997)) (node (lf 981896882577490058) (lf 14228111444) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523817079) (lf 138003608223814) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004465171) (lf 954868683179196480) (lf 882806692772347936) (lf 29139004465171)) (node (lf 1466419) (lf 1026943872423166004) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 137997836664840) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227913) (lf 936836692550352904) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 15033171979) (lf 1071957877793341482) (lf 50031738707987)) (node (lf 1414164371814629418) (lf 954868679756480570) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 1130534358420930582) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 666609715362562060) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 936845489448812564) (lf 4630585349)) (node (lf 8265006124671624773776) (lf 9150539909450900865052) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377182341) (lf 8265123239698251857992) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638257865) (lf 1130534359763107882) (lf 15638257865) (lf 15638257865))) (node (node (lf 647215) (lf 125356406300724) (lf 936859783234404374) (lf 647215)) (node (lf 10994520702000933650442) (lf 15436447846) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 123159932829786) (lf 5302214727) (lf 5302214727)) (node (lf 1117028512710705334) (lf 1103512766159634536) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12147990677) (lf 105562445430848) (lf 936859783905493024) (lf 12147990677)) (node (lf 169328347856932) (lf 981884780365168694) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711868629) (lf 1130500272888872972) (lf 16711868629) (lf 16711868629)) (node (lf 3195157) (lf 1071931485487153160) (lf 3195157) (lf 3195157))) (node (node (lf 1279039888305635348) (lf 16643981319) (lf 882809992917844030) (lf 1279039888305635348)) (node (lf 69823350956063) (lf 125358553333818) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926708908190) (lf 1103472079396962336) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178821) (lf 7010456379322219577356) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 112160655245323) (lf 1044916484390305812) (lf 7231862348606289805445)) (node (lf 1351717) (lf 1035953269090598940) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 1008926176989413466) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407076245678) (lf 134702926594110) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 981884783653765174) (lf 765696603746287642) (lf 7600842271574581133446)) (node (lf 846771849111306380) (lf 125356405637172) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1008921229322191048) (lf 1117015861346893920) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105533) (lf 6051198663690790535176) (lf 2105533) (lf 2105533))) (node (node (lf 12282159251) (lf 15302492295) (lf 93463186325542) (lf 12282159251)) (node (lf 65425170161687) (lf 9150485880549023481910) (lf 65425170161687) (lf 65425170161687)) (node (lf 1794139) (lf 1130496974890811412) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 1044936277747367944) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 7379508363183486566428) (lf 130854232637510) (lf 8117414157133615890572)) (node (lf 175926223028256) (lf 1867834) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890896033) (lf 1103509462792863776) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375445) (lf 114358604840972) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646729) (lf 100067101990966) (lf 828750302432985110) (lf 1646729)) (node (lf 99517413499013) (lf 12215222326) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077641) (lf 9150548947436481200212) (lf 15638077641) (lf 15638077641)) (node (lf 2056439) (lf 138001460543550) (lf 2056439) (lf 2056439))) (node (node (lf 14027202705) (lf 116553870163979) (lf 6493992592248802672672) (lf 14027202705)) (node (lf 12819226795) (lf 981896881033134132) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1130485978969063432) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 675614715594063880) (lf 3195139) (lf 3195139))) (node (node (lf 10805747849) (lf 125358687969366) (lf 114362363183142) (lf 10805747849)) (node (lf 12953526455) (lf 119858981978166) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 134700241043478) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 999913475613114376) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 819740902544556060) (lf 8781650082664010203198) (lf 10671579287)) (node (lf 9445602264933595480224) (lf 8043735284817523802176) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108474425541) (lf 1103503965503078436) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342687) (lf 1044949472155336716) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 675621310516346900) (lf 548869)) (node (lf 14966841503) (lf 125354795024412) (lf 999913479639646276) (lf 14966841503)) (node (lf 5033730115) (lf 8043744292016778559552) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 138000520839206) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 614411) (lf 116559776374868) (lf 8191075027137100775446) (lf 614411)) (node (lf 30239724199971) (lf 1409082) (lf 30239724199971) (lf 30239724199971)) (node (lf 1663051) (lf 9150566961834990714964) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 1130531062570352702) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 15301296139) (lf 101165807484960) (lf 1812127763)) (node (lf 4362477615) (lf 8043735278220454035508) (lf 4362477615) (lf 4362477615)) (node (lf 1744981) (lf 134699301519368) (lf 1744981) (lf 1744981)) (node (lf 3285391) (lf 828747002958528520) (lf 3285391) (lf 3285391))) (node (node (lf 12416458889) (lf 1035947770123173978) (lf 114362765885478) (lf 12416458889)) (node (lf 16711622839) (lf 9150593966940080570422) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 134702523662358) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 8781695088973470040072) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3473785) (lf 8560009907512451268628) (lf 1597575)) (node (lf 12953329823) (lf 8265042150715703230492) (lf 12953329823) (lf 12953329823)) (node (lf 125907571876035) (lf 126456722931776) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255904026855) (lf 134706147213350) (lf 135255904026855) (lf 135255904026855))) (node (node (lf 112711552966797) (lf 954862086109429812) (lf 114361558548502) (lf 112711552966797)) (node (lf 15637880969) (lf 14362706006) (lf 15637880969) (lf 15637880969)) (node (lf 121509793849541) (lf 9150566962934502342742) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523800663) (lf 138002669584458) (lf 8523800663) (lf 8523800663))) (node (node (lf 46732801122309) (lf 1008911878976176192) (lf 1044936279357980704) (lf 46732801122309)) (node (lf 3959873587) (lf 15302295604) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672326) (lf 1103503963624030216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 7010501413119470108680) (lf 3195149) (lf 3195149))) (node (node (lf 120407060603027) (lf 1867783) (lf 101166881488944) (lf 120407060603027)) (node (lf 12953559213) (lf 12885426234) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 1130500273828397082) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506491) (lf 8781316788803793485836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 13691314187) (lf 1044936278552674324) (lf 4630683653)) (node (lf 6644080675) (lf 117658213859356) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172895966150788) (lf 1117018065336205384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 1130511270421233712) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 12080021515) (lf 828750302701420570) (lf 1433745)) (node (lf 97318390292645) (lf 7822239241346715402292) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 126458467762266) (lf 7449862223) (lf 7449862223)) (node (lf 25233924200) (lf 5903588682303826657288) (lf 25233924200) (lf 25233924200))) (node (node (lf 99516339626117) (lf 981894678989979720) (lf 855785095276511268) (lf 99516339626117)) (node (lf 103916265447573) (lf 1116992771199549494) (lf 103916265447573) (lf 103916265447573)) (node (lf 2040023) (lf 137998105100300) (lf 2040023) (lf 2040023)) (node (lf 3227927) (lf 7010555456314998652936) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 136348502573176) (lf 1044939579503476798) (lf 103914386186381)) (node (lf 106115691372719) (lf 125358687567930) (lf 106115691372719) (lf 106115691372719)) (node (lf 193520556818464) (lf 1103478676466827296) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260743) (lf 828750301761896460) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 981870490002604060) (lf 1044949472692207636) (lf 581639)) (node (lf 11611185315) (lf 1035913684658733084) (lf 11611185315) (lf 11611185315)) (node (lf 40136939708425) (lf 15034056800) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 134703731900490) (lf 974931) (lf 974931))) (node (node (lf 2214731785) (lf 12214919222) (lf 909828290133966874) (lf 2214731785)) (node (lf 4228259887) (lf 918839889179967540) (lf 4228259887) (lf 4228259887)) (node (lf 1008921229187940496) (lf 1867902) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 69826975227999) (lf 666607516339306504) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7896026205551422750854) (lf 963886874261880843) (lf 107764488110118) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 1026937275487518774) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 134700107087892) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277089) (lf 936853185225015304) (lf 3277089) (lf 3277089))) (node (node (lf 6375612447) (lf 98966515908636) (lf 130855843856494) (lf 6375612447)) (node (lf 106115691389089) (lf 16643981370) (lf 106115691389089) (lf 106115691389089)) (node (lf 9445746397716005126304) (lf 1103478676735262756) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3539285) (lf 855785093665898508) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 936831195797438484) (lf 286739)) (node (lf 53328528777233) (lf 7379562406379015110684) (lf 1071967769371164742) (lf 53328528777233)) (node (lf 6644359235) (lf 8486484164185122619456) (lf 6644359235) (lf 6644359235)) (node (lf 61029942616135) (lf 138001460477990) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1663115) (lf 15302230155) (lf 8191093041535610290198) (lf 1663115)) (node (lf 10847144912192639614982) (lf 13423181896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455107) (lf 1008922873220038740) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 138002669535300) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 1138746) (lf 999887084515016736) (lf 12013707411)) (node (lf 106114751783085) (lf 117659824472116) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 1130500272620437512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 720650709720367112) (lf 3449251) (lf 3449251))) (node (node (lf 828750302433935496) (lf 119855828156506) (lf 127557308317734) (lf 828750302433935496)) (node (lf 16711622837) (lf 125356540411958) (lf 16711622837) (lf 16711622837)) (node (lf 14832738461) (lf 1130511268676403222) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 6051198665889813790732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597587) (lf 3219847) (lf 882786895388786708) (lf 1597587)) (node (lf 12953329821) (lf 1117004868243882012) (lf 12953329821) (lf 12953329821)) (node (lf 117111747322053) (lf 13691846728) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274569) (lf 1130507971483648042) (lf 7047274569) (lf 7047274569))) (node (node (lf 139275) (lf 963869282075574283) (lf 855766397270605846) (lf 139275)) (node (lf 127555698196616) (lf 1117012565899018330) (lf 127555698196616) (lf 127555698196616)) (node (lf 121510062301325) (lf 15302574166) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986667575) (lf 1130534361910591562) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 12885426187) (lf 936856485370560544) (lf 10537312403)) (node (lf 12148170915) (lf 136351522422836) (lf 12148170915) (lf 12148170915)) (node (lf 14430134423) (lf 1130485979237498892) (lf 14430134423) (lf 14430134423)) (node (lf 3326221) (lf 855758700152143880) (lf 3326221) (lf 3326221))) (node (node (lf 981870491076804746) (lf 15301927038) (lf 8191237171017337569328) (lf 981870491076804746)) (node (lf 12684992669) (lf 109959619084346) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195727) (lf 137999044624410) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 94568470110236) (lf 8781505944386189901844) (lf 13221568645)) (node (lf 6644129827) (lf 1026940572277620764) (lf 6644129827) (lf 6644129827)) (node (lf 47834058006599) (lf 125358554316884) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523735119) (lf 138002669371440) (lf 8523735119) (lf 8523735119))) (node (node (lf 1695883) (lf 100064886734902) (lf 828752501724708890) (lf 1695883)) (node (lf 103915460059277) (lf 100067638165556) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1035953273654001760) (lf 14966972619) (lf 14966972619)) (node (lf 9445854497302812360888) (lf 828739306377019400) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7822230220957683957892) (lf 1035937874518523976) (lf 1071957877390688292) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 8043645207327418089526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852233) (lf 1130525561656688652) (lf 16711852233) (lf 16711852233)) (node (lf 3162395) (lf 8560081958509419560968) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682637) (lf 125355869569052) (lf 114362364133444) (lf 121506840682637)) (node (lf 105565935550622) (lf 1035947767908483130) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025212113) (lf 1130507970812559392) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457353) (lf 8191075021639542636556) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1188959098322862084) (lf 10470088732) (lf 828747003898052630) (lf 1188959098322862084)) (node (lf 125906229436579) (lf 900818893063913524) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477237857281687560) (lf 15436709990) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 679987) (lf 134705074077790) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 100064618856502) (lf 882790194058133530) (lf 10805715085)) (node (lf 7449468971) (lf 8486367063997741006900) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 1117019159881777254) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 8559955857719852957704) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237141) (lf 14227767307) (lf 122058139484198) (lf 1237141)) (node (lf 1107989974287311026) (lf 8265105215404137693238) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122610245001371) (lf 1130531059751780372) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 936856483759947784) (lf 3309861) (lf 3309861))) (node (node (lf 4228112407) (lf 7084369465202851627036) (lf 114361960546366) (lf 4228112407)) (node (lf 106115557105825) (lf 109964048269376) (lf 106115557105825) (lf 106115557105825)) (node (lf 1594330349826490402) (lf 1103486373316771876) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3490135) (lf 114361558466572) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 693635711173345300) (lf 1106053)) (node (lf 10625756950164884652048) (lf 8043645193033766928412) (lf 1071978764487606342) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 1026943873228472384) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 16844898342) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1206973497100812292) (lf 136350985707640) (lf 999881586956877846) (lf 1206973497100812292)) (node (lf 11879620745) (lf 963886880033259604) (lf 11879620745) (lf 11879620745)) (node (lf 8043708269824413548682) (lf 125358553677908) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007253) (lf 138002265882694) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 9329164346) (lf 936845490254118944) (lf 14161240211)) (node (lf 106114751766673) (lf 119858847760436) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 1130507969201946632) (lf 14832804037) (lf 14832804037)) (node (lf 3383707) (lf 7231844327605877866504) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 125359359058016) (lf 855785095679164458) (lf 50029725442067)) (node (lf 16711688377) (lf 12214845494) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 138002669158422) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 828743704692031500) (lf 3522869) (lf 3522869)))) (node (node (node (lf 872488965) (lf 3408255) (lf 1044916484390043668) (lf 872488965)) (node (lf 12953329809) (lf 8265096193911231774748) (lf 12953329809) (lf 12953329809)) (node (lf 125908377247941) (lf 8265105225299742343240) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608659657) (lf 138002669322282) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385031) (lf 1008905281906409524) (lf 8560172038198548529174) (lf 385031)) (node (lf 10994520702000933650442) (lf 1867948) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990904631520952460) (lf 1035945570495938646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 1103509466953613406) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 1116998270033264704) (lf 114359947280416) (lf 117108525670547)) (node (lf 819754100241744018) (lf 900819985864540214) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1108007568553951382) (lf 134699569954828) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260687) (lf 114358336405512) (lf 3260687) (lf 3260687))) (node (node (lf 18143888236557) (lf 1117019160754192486) (lf 936859784979234864) (lf 18143888236557)) (node (lf 69823350956091) (lf 136353133035578) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708973774) (lf 1130525562596212762) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3506497) (lf 8191029985643268849676) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 900805696441352220) (lf 8560172037099036901396) (lf 11074183301)) (node (lf 12013887651) (lf 1026943870812553244) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 981902380201885782) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407076245678) (lf 1130531061630828592) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433759) (lf 112162400952374) (lf 114359544365082) (lf 1433759)) (node (lf 846773498580123812) (lf 112162266103860) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 123709085573325) (lf 1035951068054077536) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056381) (lf 5534689829625983565832) (lf 2056381) (lf 2056381))) (node (node (lf 10256777044238822162438) (lf 109960491941960) (lf 1071946878650204196) (lf 10256777044238822162438)) (node (lf 34638307680279) (lf 9150449851752004452406) (lf 34638307680279) (lf 34638307680279)) (node (lf 2040033) (lf 1130485979774369812) (lf 2040033) (lf 2040033)) (node (lf 3375389) (lf 909828288926007304) (lf 3375389) (lf 3375389))) (node (node (lf 8117414157133615939732) (lf 6715425576528734748700) (lf 13960151110) (lf 8117414157133615939732)) (node (lf 1581121) (lf 15033172026) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 138002669240352) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260747) (lf 101164465307660) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1188989885118226438) (lf 85770967695388) (lf 6051252714582900473878) (lf 1188989885118226438)) (node (lf 12148056197) (lf 112162401255478) (lf 12148056197) (lf 12148056197)) (node (lf 15638012101) (lf 8043744303011894837332) (lf 15638012101) (lf 15638012101)) (node (lf 2007267) (lf 134706147819630) (lf 2007267) (lf 2007267))) (node (node (lf 14026940553) (lf 109955995090955) (lf 1071941381092065306) (lf 14026940553)) (node (lf 11879702699) (lf 8043681235024925491252) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 1103463281693196296) (lf 14295916739) (lf 14295916739)) (node (lf 141303889002688) (lf 675614713446580232) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12416376969) (lf 981902372551442443) (lf 999903577189629990) (lf 12416376969)) (node (lf 1107989974220161174) (lf 8265123229802647207990) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029609626) (lf 1103469879702585366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 1044909887320539144) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 8486322014807327686684) (lf 999913479236993086) (lf 10805829783)) (node (lf 7121298999747529801888) (lf 125358017347648) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15504007363) (lf 1103492970386636836) (lf 15504007363) (lf 15504007363)) (node (lf 3539291) (lf 8781505939988143390732) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 7010483405318030360596) (lf 1597573)) (node (lf 10625756967207516209168) (lf 105563585773596) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734143692867) (lf 1035953271506518080) (lf 46734143692867) (lf 46734143692867)) (node (lf 1108016365787996386) (lf 134705073340454) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 112711552868493) (lf 864790088797028363) (lf 855785094336987158) (lf 112711552868493)) (node (lf 15637717129) (lf 1117009267364134996) (lf 15637717129) (lf 15637717129)) (node (lf 981897982089117834) (lf 1117009264277127252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147495) (lf 134705744511046) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190509587) (lf 963875882433953856) (lf 101165807747104) (lf 46731190509587)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 9003002017000365523092) (lf 1103492968507588616) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260681) (lf 8191075019440519381000) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 1117015861950873696) (lf 8781505956480817807402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 963875879145439290) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701903) (lf 1130491477735243802) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522871) (lf 7453151215494289850380) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 8560081965106489327636) (lf 1409392645)) (node (lf 1335331) (lf 954848891365916700) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 981894678385999944) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712016101) (lf 134702523875376) (lf 16712016101) (lf 16712016101))) (node (node (lf 81605370723245044590002182) (lf 1035926879402246196) (lf 999913476552638486) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 16644407416) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 2039929) (lf 1130534363923857512) (lf 2039929) (lf 2039929))) (node (node (lf 14295474325) (lf 112163608911944) (lf 1044949473497514016) (lf 14295474325)) (node (lf 169328347856916) (lf 1008906378532044854) (lf 169328347856916) (lf 169328347856916)) (node (lf 1761493) (lf 134702523580428) (lf 1761493) (lf 1761493)) (node (lf 3227925) (lf 828755799051681800) (lf 3227925) (lf 3227925))) (node (node (lf 1279039888305635340) (lf 16643981323) (lf 104465953243198) (lf 1279039888305635340)) (node (lf 34638576148527) (lf 14227767354) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926440472734) (lf 1130493677161185312) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195205) (lf 693631313126834188) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 954848891969896476) (lf 936859783100186644) (lf 1105927)) (node (lf 1315079680977813508) (lf 15302098972) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 98531217821735768226848774) (lf 125358956970074) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909361) (lf 138001461477438) (lf 909361) (lf 909361))) (node (node (lf 1187857) (lf 1008906381149601846) (lf 8781415875692177211418) (lf 1187857)) (node (lf 846773498580074636) (lf 12080070708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8265082710607389065360) (lf 15436906598) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007261) (lf 666607514191822856) (lf 2007261) (lf 2007261))) (node (node (lf 12282224791) (lf 1671179) (lf 1071950177184858150) (lf 12282224791)) (node (lf 65424633159703) (lf 900819989488533558) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 1103478675661520916) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522845) (lf 1071957875511640072) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 7822230220953321111580) (lf 114362766786634) (lf 1302559)) (node (lf 175926222913568) (lf 136354743648314) (lf 175926222913568) (lf 175926222913568)) (node (lf 17248821457) (lf 1130531060557086752) (lf 17248821457) (lf 17248821457)) (node (lf 3391829) (lf 999876089398738956) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 11543199755) (lf 7010483406417541988374) (lf 1138699)) (node (lf 125906229502117) (lf 100067101884470) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399305) (lf 8265123246295321624660) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 117656804573242) (lf 828752502127362080) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 125358017249332) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 1130488177992351752) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 7453160220494521352200) (lf 3219847) (lf 3219847))) (node (node (lf 12416458901) (lf 1035945571099918422) (lf 999906875724562470) (lf 12416458901)) (node (lf 12953526455) (lf 981884782781349942) (lf 12953526455) (lf 12953526455)) (node (lf 14832853205) (lf 137998775926806) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 1044949471886901256) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 864776894657544220) (lf 8781695118660283990078) (lf 12819095707)) (node (lf 9445602264933327044768) (lf 8265096213702441074752) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474179749) (lf 1103509463061299236) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375457) (lf 8560289126291302236172) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p34782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224162802525c612ec95680dd040e3aea0cac2e500ca02fc958873507ae1c0c1e6877506aa0a2a0c9d2eb009a0b341688e3d1cb60214171819303be081c10181f91d7636746f092ad00c603ac05f87350e061dd471492b1079e0f5c1aa83cc832739e40c9818b1bc1064e975804d05a2396c9788d2d01d20b3471e8e29049201946b981b325b236ec02992e3011202ac171808503260f341eb830b0f0a3ad437d84ad094a1be43be8e951d5e0adc01e8407032a0052960d2c30ee14ad636892b11d6a4ab495a4d73a5d64b041aa92f11a5a018402682d11cb60b3471e82e31ae61bec3b883cf1c514b2e0f481529ae74b04975804d05a2396c9788d2d01d201849658de10d1219f438c806f259a00e46b9817f06e5070e0e192d8a5834b2c6f092c107994b36030816900de00e46b952cba5964bc469652cba5d601341668e3d1c5209241688e5b05c602140c983cd07ae4b320c9d2eb009a0b4472d82cd1c7a092417183552596064a978c29b1cf14946185925105154bbe4168770a5d74bac06592eea5d7354c02692e925ba3784071808125d638f49778207040607fc75d8d9d1b7606dc03192ad10264b4405f82eb1c514bbe02692e905f24afc1e852ed905e1d42975cd53009a4ba496e8de101c6204c17c80810da20b1c1628e01005a00c402092cf1b7606dc04987250df61d3c97583d101b2081c101849f1d76367475781070ac20682975c04d257e4ba636b92e785b60b7c04682fd25c94b8e02686d70182031406383d1062e4b8c16d82df25cb094416252e381e63ad2970c4a51d691f0641687c0a5bf20bc39952dd83f20be41f483d08faf1d5440887d6a5b71d8410b52d1820e018c96852d98da24b5e04581aca5ab0f5417c8400a5571a2433e806b06e64aaa969c1f907ce0f42968c7310e661cd437d86ff0e061d843a88747042e06842c98154a59f07fc95152cd81d6204c03282150ec21d9437d87030e621dc438e80bf051a01dc2288ea4a597019414587710df61c6407488132596000c03752cb80ca054c14592c98e9220443bb52c782a601bc962c743258720b438c473d905e1cf2960c3e71cf14afe1f28e78a56f023495b52bd894a126a924c08f24914aee3858778809b013455b52b98ef202fc385873884371b4410d52b785fa0b0295ad2351d754ace1b383e70799204e0ef86d103c2078c6dd8d9d0c03022c10d43cf84920a2a0c9c3cf1b3901363688813079a0f5c9538601019a035c06d82e105f20bf47148e5b1c7a01941248085009a02c418587850df61df415b92b31d7616f495a8dbb033607840c98de1046a273295ac6d1035a06c411a81131bc2078c6ce52b38da207c40f68d9d1b76086e08981b0809b0f5c368821b1bc23ad491a8ebb255a4ac407280e91aa634b4026822f01514ac618580bf0f0a1c1e416873084371b44075830b0f0a1e2c37d87070e621d9c05f92ad1d7616f42e1821b03664ac40d68dba8c03204c95383cd0dae1b4c36886850cea0f5406580d903be081c10181ff03f23aec6ce8dbb020e4acc757849f08221804303829d05321002959cdbb1bc24ac495680830dae1b543688561139a06840ec81d70eaa014405687070fae12242038e95095a3ad2958c1b3036a06dc6b98d53255f014405452ad89863a92955c0d101a60f52953c0c5254b031c1ea4813a54a1b4c33e86750c7e0e1436747118e22204a952d2a5254e2afa954c40107a101363428675009a013c30352a78c560ec49168ac0a45348a436052a5957e3afc342867d0c5a187c55e525384f2494a951c6d12543022c0d8522d8d3a48b21e7c3671cf10f361e780d70799497e06c83d08f3f18cc92f47158e2a1e7a936c33f24da1e8204ec3a90b1e027294fc50d253b1f9436287138e2620a294dc69d25264a2e9458832a53305841b95297833206f294ac7e506421c4c3ca833ea5271a743775291867e4a3e410879190621e42946c8210d891c3e411870f0f6a0f6a945c717103e1b12944c4eb0a194a1e35584530a4d4a1610383d101b616fa941c8330e2e1e3c19f52818cde0cfa93fc69d0d8949f610885c68f631c5c3d8527b8fc2143293cc7b70e2620142e3527789da159293ac6a90ddd49ce1ee83630f621e6641a8798a4e31f7c41888008f271e4c1ee870f0f6949be419926d906a1e3a935c31f067d1f8641287e08fe320d43f852698e1e1e741b147e9906a1fa2933c75b24cb20943c9409d846602740ec526387521b92930c58b086e12ca92fc6c124bb1714273c823104a200a26ec4dd0192139a92dc6950c01496635483b906c1495e275850aa4ab006c0178440a4a71a641c483a5069549463b8882d0f09493e1d386e4a49b1f1c925c8110e91095606780d50065094e12982550d214926267849ea48f134c06e524582221412921c58709694906265923f83f616e291ec587097148ee06180d1047948e62ec85e5899613922eec2fb0cb5175e2f285dd0dc9173e2eb85cf0dc948de26584e5018a16f22ddcd210ac234a2141c08f08220a0a2dbc5bb01b216da91ac1fb0bb2132c2de42838942132424b426f850609bc01952338b1e0ebc37252318b1e1b92917c5870dc948b6361922b8dda48a640f9227906a20ca912c6a10d89488e35186c4a44313dc27c8032a43f0c9c1d9839ca3e347f48f8861722ed158e2c984ef0ac5) (ReplayFast.packedGroup 6 0xc043ec83cd07aa07e420047d9a56e4d9418280af06024aac344867d06aa0dcc10183d107ae4c549789371257a4c2406f80b501ca4dd432c84d1099a134c70e8db31d623a9c74d83cf081615843bc87fb0fb212229bacd3b1c6e02249b9c4cd01b94dc617182e51c054c2698a830b0f1220743ba92bd25e24c24148936f8c161952984d2bd1b46196425d84d3256207b4710481380c638ec719930903e2204a9b6c4c31c2d0d9e101836707a94c76076931ca6d7043496752af818a032c9575365a6ca4da6180934d26cf036432c5365860a02ba9b1c2b9017e4b7c3bf5361806e01ba9afd34726bb00dc04a535b8492185c1495359903a1dd29abc76526ab207438e533d80ca4cf2988c07f010602146d18e0303fe4c429a9c063017e4bf40ad534b8202041c9a553519c8e38729a7c8350f413a8630886171d414d361e8837d07a94d2e9678da2a69303641ea53478da2023c24d8d47094a3a6a9a2c4c51c2d4d0e07580e91a054d063248c2aa6770e4c99d533fa51e1b0a6efc2a70cc2377a99ec03900dd4a4694886c2a6770e0c1e653398d1219f40fc92d3266f0dcc1ea53359c32185c74b47878f0e025a999c82f0e4d4cc670e8e471a7102be026865f015d1c5e38b88330ddd4cbe02980a8a65b4c6c98e46ff810a019437f532b905e1dfa97dd2fb0ee94ca611a8400a64f019410d46ff84921bfc10d532583c206dc991c0bf012a4c7e398882d0e494c76044804b01514c6e36b86d502e205ac0eb4e478992391a385c4c1098a3a5a37dc7710ef21bec38587190f924bca381c70326331cd405f530f817e1cc439a86fb0e061c643e292f3a5e601ca986c81d0f894b663bc87fb0f914af603280671c2d4ace1468e57847e0b121f3cddb256639c210dc249051902be02692d9043602bc1f346ff8ee61bfc72b40af9c0e080c98f8e2b049202bc17980651cae1bfc3b9931c9caf1dfc15c4e4781121b4495e43e7843602c496c804d1c0e0bcc0328d851c8e4c7c71582491cae343c0738dc903860f9c6d3828b25ef041c97b87769caf01347208e070d0a19f433a82a70536188472b86030c22337a723cd850436037c05880af25b2013498d8e0705e6035c06c820703fe07e47298da71b92041c0738e4f1a1e4c3c986829b1cae1844723530f8dae1b4c344867d06e610041e64e478096022403286d71bd2090414687730ef21bfc38586fd0f924c3c0188403058a005416b8049015a12b4723530f8da2127c7258e4925c7102c292846084374b64044804d2636381c17980650436035c0ef820303fe07e46d38083017e1cd438187751c824c3472b8611051a08fc12482c51c55086e96c80891c0e013498c931f1c564c8c06d821b25c64c3a10dc24905e6019410d931ca6271924666421ba62a369c98d82f300ca1dd43818735017e086c0f68dc92626394a991ce07009a4b6498f8e2b0492022498c931b05e6019436886890d0a19f41e883d506fa0d541b9828b262a1dd46d387030e6a02fc3148e490c2e2f8c0cd8cc6a63f022436b86d30d1219f417e82c1059a0f441ea837d06e610040b882a8a633020c0428da71c564c4695182fd005a0b12987d31b05e6019405f87350e061dd4987835507ce0f5472082fd1c56092414686111cae4c3614e82a726194c3e032828b079e08fc71582fd05890f9e1aa83e707994b8e044821b25c6070c6e452d9809a4c6c70382f300ca1b449748d3d256e0204715930f079a4c6498f9311017e0f5406680db043637249918d8525c607c496c8e53046a16f2991c6d1262a369c0f68e53264348d4727421b83c2078c6d3821b1b094c7e12482f300ca1cd43818775263b0a3430b8e48a6334c3c1e68d3d01c637241f3c3e71c814c3e70392e9256e38ac1248d3d009a4c6c179806506aa0a2c3ba87030e6a4c3c988c08103be07e405f80e31b914c3e7278e0725d24adc715824905e601941aa828b0eea1c0c39a8d3d01024c6c344867d262202fc0718dc926324c3a98dc4c51c914c6669e80810da248d472984c7017e03840b88d0ea62f102c2b0848ca6231b4498893151b4e07b40f08e53246a372298ac08b04354c4e36885d50b794c46344867d261f0e0c1b9530d9b9237a468792c31b094c2e2628e9ca613040408392cf1b494c1e037800302a54c16049830b0f0f1c9c4178786a607023c980c4c901b94be697c80bea5ff20743a352fd8e8e4bee40e8734a5f31cdc97bd24b02a51e36385878ca5eb07a40f68d98a5e7001c22d52f1810602146d252eb81d23492971cda703d236120e5c08903964aba966c82d0e854b0e031803b01ce4afe03792a9817e1c1e3838718902714940ad419590221d520c9c6d70da6031407792a8809b064c7008e290482019402686d7032a02c405c81df1026378496e8e5b05ae0bf41ea83d106aa0f5c928419583263804714824100ca4bac04492e3009a065472d82f9059638f404282eb25864afc1ea83d106aa0f941458775103a4aac39a80dd097602fa95fc04d25d60b2c71e82eb010a01941038ebb255a02fc39a87030eea0f3c1aa92bea58701340ca8e5b25ba37840738d2d1ae6080c96192bfa57e0f32961c6890cfa0a841b94d7385f20c4c1e8419583263804714824125d6022402686d7060a0b5c17e82c5005a4b3c6dd80831ae606540758de125a639e26b9c2fd25d6)) (q (ReplayFast.packedGroup 6 0x368416393e91b494c1e07393d503be036406b806104824b1c98382f30ff636ec3bc93f2a6c3077c9fa93e701ce01849d58743105a1c649f593611a794fd607382e5258d4fae03081df27561d2440887770e8620b438c80e701b2035c9f592c700de0bcc002803b27da4fce14793f18c1619729f7c1b701254fb671e82c71c014fae0ef80e727d30bac9635351a6a21b5c36a820b27aa07649f3c06103be4f9c9d58743105a1c643a488110eee039c0ef80d901ae0184963806f05ca0bac1798005007637a414793bd0c16197471e53e781ce4f540ef80d7258e0b941758da7277a36929a8c6d70daa082c9ea81d9036605440ef80611b46020c08393ab0e8e20743a981a127ce4d4470c53e78d1219f42b08e21040e0ddc6158e0ea7cb018495f53e385da0b8c722538380c24e0a9f0c46708b54f7e17892c6a7bb035c06583cf0516395c6e252c780c24c1c3fd87790516003c00292c6a60f0184390874b260d4f6e26392aca5f74bec14853d98cb237829ebc6d116fe0edc59e47ad817e0f1439b88110f5936fe6e282c71b7d4f560c881aca7a719646ce53d1a77a34ba9e7c4c31b254f362928e7ca79712fc05f53c99c8a0d6c6c253c785f24e229e2d2ff0ea54b7e00a80bf25be1bf2972c20306dd37a66f48e2b011a4b929e0d3c11b750b1e12882c6a787036c27253c1873638f29dfc2f71c051f2e3d787caa77b022416582c0a77712ec9a28e2927730bec32c531fa63e02fa9dbc733017d4ed6715839b1c894ece9c283de9a8306cc0db82d11a810b1e04682c705854ec69ab8214a75f1a1433e8624a75b4d5439453ab820e054a9d4c4ef0b2615929d3c1ff274b0be41e8539f876e0f6a3d1c8310f454e1e03080e703c608540a992ff0ec91e0e4088782a65f1fec39642d1811203c4168932ea70b1f7c3da52e98ff61c22383c0bf0e0e01c2389c7130fc92e5e27385c690470f941e647f38d3a1b0a3f7c8310fe51f7e41288228f631ce405f47a18fde201c41e41c390621f7a0d8c321067d06b636887a10f624e1c9749315172e39146c580630386373c0f181ad01ae03641008e83036238bc162803104a2383c24f8df105ca39fc04384bf2586397c68b8659054e3a249c0c6611d0d06c60d8877d8cb23a220d8c4c7270106b698a8b971b16070c6e781e300c639149c386d70daa1b440d881ad005a00bc08681dd0efa38bc9c2939f1d124e0425d84c1093e39fa9c0c2e3010a03ac05f8733105e1dfc9c0539f8cb2133474053859c8a38bc17180db0606383c99b86fe8efb4c546c581e30da24e1416282cd014e036c17082ff1be2126c7448e7f010e13049618e5f0cc2345c1538e8683874e1c5cb93151b16018c72286d103ea06c40d681c3005a00bc08681b31a86359404080e5007e024c3938725105e20b4399877d273e0b1406d82e105fe127c7448e7f09823a0405f923503e23a0a9cfcd430102391471782e327030ae41248e0ea6fb0b147174b97a62a1b5c36993a526fa4e7c9d083f907fa0e240fa81c305be09d45ee93a716622e5c1909380a74f2f741e08b8aa74b1a2433e939b86ee30ae1eb8c2b27362fa29d1c6890cfa39029d0cc2b174d4e7e9cf8a86a5d31e843d886d70da64ba49c5c39307f14e1e36b9369811a022416d8892a5d31ec46d592e917d22e9c1dc8b45070636a2974c7b11b561a2433e8c2b1c830e0c1b747d980ca0f3c1458e571b491ec63d09379015e1ec49b383d08f631e847208da70fb24ba404480af26f21b5c36993692556064c20081f901ba13346d947a18d1219f43d09379271619d63d08675079a0f946d446758cea1e849bc87b106264adc6d28da305d61bfc30586490caa01323d8c7a126f21a2433e83d104064cec1b946758f424de4344867d15820c4c1e683d1040619d41b947a1a70e1a2433e87a11b564e841898c2b0f620edc1b786758cea1a1414a82a30c06339a3d8d3870f4236ac9d0831318561a2433e87b106dd4e863d08dab270e1a2433e8ac1076e0f045458a7d06fa0dba3d0d3870d1219f498a83770f4230ac189939f95824e5e1e08a7c98574e5c1d983c118554e5e5cb83b716a91e863428675272e0a541518603262a1a2433e83770f622e2c9c38305064e1e841cf47b18d0a19d414a82a30c064e7461047a187b61ec43d0539d86262ada9cbd315270e1a2433e8371272e0c4c560939d14f94e5e344867d06e24e1c9cb8b5518564e761e08e5ea72f1a2433e8371270e397c1db83b3172d4e1e344867d17d22a1c189830d174e4e1c9cf9315273a0dc49cb539d8cea1a149ce539f8cea1a146d4939d852a0a8c3018bdca70f0f440ff9386a7174c549c581ff269a0dca9cdc3b916894e66947833ca72f2d141dc8e5ea72b0af43c0881d0eea4e4e10d93378c16194a720d37903fe4cdc9a68e40a7231a9c2ce86eea71f0c8419e538d9cfe1304744538581164e129c5d379271307fc1ea5387a67636a29c2c2c3058200b406b92a2a70711ac01e8072a70309741ca838919e22cc419e87970f7620ac911537f8f2e1eec41586c4a6fb1a2433e8376a6f7080c1b9531583fa4c529bcc30126ef0be4057533783fe4c54344867d060a02bc180934d266d4dd619383c1073d072e07781caa6cb0c04949c4cd0cb120ce41a8833252516ee2dd8cfea613134c32c47d9a6ca0c1436b86d3015e) (ReplayFast.packedGroup 6 0xec49ea82091ce2394c1f8835d167e2cd23d6c03506ae2d3c3be835b02a21a2433e83b106ee1d0c03080e9255e1eb43a487d91d751d261ad87490e851f6604182f10fb238ec5e5c39b16891f660ef80d901ae032c36882c50062127c95884c11d511eb603082f106b603a495787430106077c6a092b50dd2131c3d6474385e24f540ef80d901ae032c3a187d90eea20743d583c50dd219646dd422581ae08a41cd8de917960fc41ae8b590332165c4f7822516a12f2e71682c71bd908a6368822916791df69ea8d5b1b5600d46e7835702a2035c9688bcb169e1df472f92f71aca4abc7444d659cbe4f546d5808326fa05440ef80610da20bcc263930727923a1c14687790ff61f246b28e7f0ac23042743c61105463a1a983c2f300c203a405f8735103a1dd49a0828ca5ef4f546d5808303be01841f893c901d20b949578e89098e4ac2957c0d901ae19626adc0d702a200d49ea93391b3e356c06c80d71b9a0f949ec8647015d2d3e01a815127aa035c5a792af1b564ce46cf52d183f6081c6e752af806a2d3c1eb8d5b1b9e36860c58e5e9acb036406586d1093e39f420185250986118240cc831103219c23bed37d020e077c030877d05161de43fd874b279a056a3bec0d901ae0bcc3be4d5b86ae00d40a880d901ae4ce41e683551a820bcc9ec4d4180c2077c97b93dc97973a0c99c8dda969f0544344867d07624e6a5a4c25105bd2cfe04182f101ae032c030839b033238ec16293bd047e353c14580e1006e024c99787788e930d6c17881fb020e077c03086d11bae17442db852102b61d24408877727b91d0e6db81fb1b3d08a65a4859704522cfa1abc03502a24f5406c80d701961b44344867d0d0e368c6e1933903f60ddc7078e2106ae0f0c2b08e19093e385c29b80310a4a0b14701839b16760ee45e543c38da24f5c1d983b917a90d5e06b80d906ae0f0a1aec6d1169e30541e08ba086af00d46e181fb1c42035c0a893391c1e4f546d186e906ae380c1cd822717550d5e01a8dc303f6388406b81512672383c37482f526da4f546d1808303be036406580610da20b14018849f1c32158460a8e0b07e2381c07492b0806b359401a835706ba1d0c1aa88231c151d0e1ae8d65006a0d5c1038e2126da4d2c98893d51b46039c0ef80d901ae01849d593870e9206dc4088d390e6e4ef405f8e0305de0f0e32c8e2886bb00d406c80d70cb202ba1abc6d31b420d541e686d704160d5c99d840086af36841aa820701ce4f540ef8061104636a4738810706ae37b41a48719105a1d0c0aa85251cc90d5e9ea8da90106039c0ef80d900c20b1c6a08e2d042a4b441758767017e204425f84c30e564d7c734434980c24eea01acd6501ce4f540ef8061006a0d249fa83571b56391408393ab270e1d0c0d981b7105a4fcc6a1871900e20b4401d8df086af077c01a834901ce4f7a1a4c03527aa359407381df01ae01846d18e0f020e4eac9ae93870e8e34e40d981b5103a356c3d592af26e2380c176839b078500d6105815127aa08242c88d6501ce035c03080351b46383c1ae835726ba34e498381b3036a356c957937126a24f546d18e0f1c060e6c1768d5b1c16020c0ef80610dae1b4c70383fd05ae0d2456a833f0f2e1eec41f8bab25624d14375537180c24ef41668e071bc60b9c01d830b00de4d543c45307a6ba34e49ea8da31aca039c0ef80d700c208549838767077e0e6c4088e030f164ef41858e06a6bb4f546d180831aca039c0ef81b7042a1d9c408872b26b94d4604181df01b2035c9de82d11c06378c176839b04860adc32c877f1c5220bc9a293b6a60f041c0419371033d00d610593d501ce077c06b80610dae1b54369835b1b56397c0418107006a06cc0ec93eb042a0ff43b28767277a20744088e2f0e3a1d1c39b82eb02aa02fc9838071089e39f2983c03b052a37c201ac35b006935961eb930706aa0f349a8835b27d600d69be8e8127e64f546d581070106082c0a8820901ce077c06c80cb00c21b4401a80710e3220b437c8743002a05542018521093e16dc73f85c31ac900d606280cb006a00dc01e8d4327ee39ea6b2d3d51b56020c07381df00c201c438c871d105a207437c8765002a085c2038d651cf54df606b80cb047e09249be53f388c63a049f98e7b08ce39f29f9d3d51b56041c041820b02a2082407381df01b2031403093f302aa1d0c41687250ec2359410b85c309be12b49ae8d429acb031406581b5036e35946a1805127ef12b405553f38da214842e885b6a7d74f541aa83cd06b636ac083820b02a2082407381df00c21b440d993eb042e1d9440e874702aa14842db93ef8ba23a029f5c6d70daa082c9ea81d906aa0f341ad8dab020e054410481df01b2031403086d10b8616dc29081550e8620b438c93e908c639f42338e7b1d0212b426f53e981ce01de0308076a6e31b443a98751103a20bc3a3876302aa085c29085c30b6d4d461eb930706aa0f3410593d50dae1b5470783b30772382c9a8818503ad4d469ea8da3141a06d40c28d5aa60f039c9ea81df00c24d446d08da301064eac3a18749105a204438c8737260e02fc9b893e79bc64eee01d806ea6e3039c06280cb00c201bc01a80371a720b440548e07059a4dc29b0c03727dd4c1e9b68e21040e383c1ec93bb1c0d368607393d503be4fd49b08da7260e))) (q (q (ReplayFast.packedGroup 6 0x9c06e4a819bca00842b08193033a066401a8d411cfe0c041ea83d106aa0f5c9c38dd525a639a2010c5610da20e6c6c480250042009c06980d5058a2a020c9c1930e4e3a0c18083671ce11c9e1cd8e3b05fe4a4c758419380d636240c98e7d060237a20c9c06b1b1215840ce81990336020c03086d10986064c6db84cd26ca1da473f80e1006e023c24f8403012a1ca4393881d105e1c043998015056a02fa6dbc56100d6362436a86d11b6e023c268849b093e104425c80911bd20c043b44de98ac236dc6f2c4d10cb136de73f83011b6d064e0c984cd1b3e38bc6dfc3010cb1064e03580350daa1b446df808f09a2126c6d5849f1c5e104418083670972037407881929b7f38d473f82fd1b6f0d9c7344d898ac20e6c6c48e331d2e36ae04682ff058a00c436884d1093d36261cd85610332066c041803500c2130c6c48dab01f613346cf8e351ab6023c070803701ba0254170931e9b57158401a86d50da23a9c04784d10936127c20884b901de037417f8e369b13130c04180611b1213346cf8dc51ab6039c01b93251b4f0b8432c4d9f899a363e17f86589b13158436a86d11d4e023c268849b093e00c420884b90122356c17f82c49aeb17842724d659d7614946ce4d5d9a9e391c75847699d063a046a185610ed1356e71d8d3b1c6e15847238e349aaf374c38581b7268d1cee39d80be9a8336642b08d9496b320743804b4f9b8a06d46ae4b3f80c2055259ac03d08ce01c2540c49f1c6924ee23487d980c24c3a385c70b1d4a12f475747ad8e6202fa3b4ce471cfd0d5e1ec839b150100d606c80d70cb200d2111c4c31cf900d601a8203044608a611482f305ea383a114ce2905e23a22111c229006a080c11193d503be035c065806106ae38a46dd8e891d764ab404180bf0e6220b43b487ad1c7a0b1411f82511c0200ec13047ada7aa36ec04181df00c24ab405f8733105e1dfc112472d9aa6391c75a4357845200d4101822327aa0d5c7108e831b6e1cb471d839b26161cb471d824927aa36dc04181df0f57018405f87498e6620bc3bf82bc8e5b4f546db808303be036406b80cb00c21b441628031047e127c75484c1078a185c74e4357845200d40fb820303be018436b86d10da6131c3a483fd06ae1eac04180bf0e6a20743e2872d0f5a370c7078e191c0e1ba43ec47ad8f5a1b4c36b820303ee0ff406b80cb0da208fc120937d058a37a43748dc51c6a1f661ec856118291eb626381df00c2020c05f8735103a1dd436986d7040607dc1fe83c50516185c1aa8e7d0dd21eb43ec8dd50ac20f0a3d6c6e90fb20f643d683c28fb3020c26386d1182a4c1c3d6c5611c951eae36986d7006a080c0fb83fd098e4f540ef80d70196368c6d58d9f1b4e369437483d9058a24ec11f930686af1b4c36b8035040607dc3a483fd098e4f540ef808506ae368c6d58d9f1b4e09241ec93068e9306b42638229006a07dc0ef8061010602fc398882d0e320d5c3a483491b7d1d26263822903be018404180bf0e6a20743e283570e5a1cc441687190e4a00d410180d70e921eb437487ab0ac238d49de93611a911eb604180d71c5e4ef49b08d428f5708a401a81f71c664f5406b86d70daa1b449de82c703b229540db83491a691d26263822903be018404180bf0e6a20743e283570e5a1ccc41787d3006a080c342867d0c521d2498b8e188efb102c2464749898e077c0308083017e1cd440e877501ae032c30b92b30e871b447178e350dd21584664472d81b2035c06580610da2127c018840308220b147188e0307e238ca1abc4c70452077c0308083017e1ccc417877f006a080c1ab45a58c2e086a1f8c61727c10d5e041822b1c1e4df415c422b8dd20e6c5f44229806a07dc101822327aa035c36880e701d203846cf8dcf1bb637246988dd7277a391c6e28dd5073615845e84035844600d49ea81df01ae01846ba8d7f1b32020c11493cf06ae36049578d9d05e608ac1e280e901c24f446c243c5a5720a321abc03501b2035c9e980351afe0bac1118d99279e08a49ea8d750106077c06b80610da20d5c6ca8561199a1ba46c593391af2039c9b1435784524f546ba808303be036406580610da2127c6c984030822185c6c7803d08ce116c3e187c5105e207437e8735002a02fc08280e71aae35e40bf8d8885a31a1433e862917c5088e01a8205040e362c344867d06ee30ac01a82051afe08a41038d8b05e2036406b806104460a34305865d1b3a08ae30b8d928453035c065823f04920b146c04223806a08141038d8b03f61a2433e83770dae1b4c11183fd2741088e102803527aa35d40418d7f040e362c17887790ff61dd440e87810e5a088c6c0822584920e6c15e4223a7aa08146ba808303f635e407380d7277a4d8469740358d1219f40a8803506ae2d3c3be83b106b60ddc3a187ad044a03843a4835b076205449ea820907e2041c1ad82f101b2035c065806104520e6c11582910516182c11f82410cba0b146f48de51c7a34ec37482d104462d62115c1df0da21de43ba87fb103a1d2c3d5815b078a16742d1835d04562dda112c35b0e86041c04182f1076205449ea81df00c21f6410483f1044a090414587790eea1fec40e87390e961eac05f815b0b4a0f123ecc1df06b60bc43a1808301b2035c03081fb27ba1de43fd8739017e4f642628dd287e3) (ReplayFast.packedGroup 6 0x1d1c01a86d11d6a132c6aec5d10b792f96398882d0e320d249f6474784361dc45f287469a9f0d6c9634be58fb2204e7198d9f1d351f6625e82248ee30b9c1788e068e8f134c0f5808300c202fc39a881d0f8a1dd43a38e330ee20bfc9f8477180c2385c719808d05fe4aca3a3c6d1006a134c2e085210b7a0184112840b08c2182c32e82ff07cf174471b42259c6a367c753421b89a64ee204cc35b26a50086010809904363a7411287710e8e3a0c3ec92f503c20f9a3eccebb1c420bbc262808300c209243d5c61707891d1e3b8808303d61d1a3b8c0e11ab91d1e3a38ebb1d3a13141778061017e1cc441687190e6a20743e28ebb1d3a13140308e210c2e4bca112c02101323aec10d8e9d098a020c71d8e2105e6185c3d582251d0607ac3b847ab813238ec10d80e91b6e0bdc72947718e8e1f6474e47478da23a742338e9105063ac210dc02101323aec342867d0436039c07480e11bb6394c6a792dd1d06088c71d839b1d3a1d1c30f8eb90ed3183c5f14747854639c21f8ce211d761a1433e8e9d060718a4115c61717c5088e17b93bc8437026475482231d06008404c80af006a0be410d83d0844b020c01a8061011a0bf471082c507aa0f44179823f06aa0f5c14587790ee21fec41687390f0a02fc18581e11ca64b746ed42238042026475d84c1010607ac03082f5017e1ccc417877f1c42088c1128e3a844702640108ebb0982020c0f5806105ea02fc111865f1ca5088e398882d0e4a026404182f7277a37b46a74197832e005204cc099045600843a38223060603a4070876905f24ad2181c021045602643a38223011e1b4406d849f0822100c17093db03da020c03080bf0e6a20743e2937700420d9c0308e7d1c1e0fc473d4223811e1b4406d849f0822100c170867d0d0a18a415993db03da020c03083b107360c0c11180bf01c24d1c39686e917ca185c99842238f561cd440e87c50cfa1a1431493db00c238a47528e950446119c2d184588e8f08ac01a87471026039c07480e10ed24ad416192dd1bad204e04c80210e8e204c6c493db010607b41b382ef00c202fc39a881d0eea16940578e0e9b1302bc73e481380424f6c04181ed01321d1c1b382ef00c202fc39a881d0eea08ac01a82c3102533b61e883e51cc9204e4098e9a95030d541ea42c3811e1b44161481385de00d40308e1d1d02092430b83d506aa0a4a3a3c021045602640f6808307361d1c3d5c6e917d11d1e3a380e10e591d1e714824905da4f6c3d542c3899203f46c4849e84472f943098ebf054639e204cc02101320d9c115808f27b607b404186d105861d1c06d82e105fa0bdc24f8e7d1c1e3914208861701d2088c73d47478586008404c8367045600d46db874704520ba417983d11c0e0f9470547478da2023c1628031093a127c26482c10cfa1a1431493db03da020c03080bf0e6220b43928ded1a9612a4053870325591c9e70e86171d351c0e3248be3033229921b3c04d1d110b0e04c822b00424f6c0f6808300c238f47018e2f05e60d9c6db870305850d9e0108e3d1c060bcc115808f0da2036c24f841115010b0e3a3803507aa0d544098d8106ce38b204cc22b011e1b4439380db093e00c41708ced05ee0b0c04c80e9256b3a1c7238e4e81330084368822b011e127c208849b27b607b40418061017e1cc44168719166a1ba49568e4717d2020c03080bf0e6220b439281990132197c69e52ad8daa12e405392ad14d52cd60308ea5166a3a52676c02119da38f2393c22b0e4e36de047803501be03a40708d5b058a009406e84c91c9e4ef46a5472780420ec411486d10456023c9ed81ed0106018405f8731105a1c9439386e919da0b041628031093e12742648db7255b06645f44ded806e025a6dbc061017e1cc441687250132352c0538a6a99db1ba4010867d0d0a18a47198e030c2e33b2393c08f01061b4471e82c50062094424e8e0125c200ec04b8d52845715841158ded0ac21c9c71a802103251c9e010822b0ac20bdc725865f1d5d08ae01085611d5e1c9c71a82ef27b607b40418061045602fc07380e91baa392c96e8db71cfd08ae01085611d5e1c9c71a82ef006a1cd440e8775032639fc1ea8355045638626dbc39b0dd2352675786850cfa36da393c0210ac23abc9ed81ed01061c9c07480e11c964ef46a44deda6f239fa6dbc629266a2f92393c061011a0b1470c823f05e64cd41e2422b80c20f3a0c9c22b1d5d00860c980210106018439384cd1bda0b8417f8e211b6e38ea0cec061033937b69498726927703a425e893a8e4f064c758421b87ca39c20c9c72703260bfc17d82e101b603342b081ed0042020c3688ded0936391c250849f08062a0474380610ca6182c10d8db71c2d086e03084c30e06086a743c0e901c234f210dc0610f8a1dd422d84670436384a540c1ed010601846ad8e331c62038401b84c3150137b617f82e101b6018471a8db71c3137a607484c30c2624ea6dbc24927291c9e0c982fb05c2036c06685610da23a9c24f8411266e1c9a540c4670e0d1c9e0f680831c9e3a6c74780e90986088e23387d8833b4cdc1e24193a52637942b08ea6804306640ce81930042088c18087271d05088e6cc80350e4e3a0c1ea83d106aa0f5c9c38ddb25a639c2010c1990336020c030802115020b8418087690446038401b93229b13)) (q (ReplayFast.packedGroup 6 0xf441f292ab00421b4467689891c3a03f44c580dc9313066c17c803507a20f947328ced03360be401a83d107ca4aac01086d10d0a19f49dc804d0c52185c736898901fa0372676d2b503360be401a8cec9b9b00d417c83d107ca4b746e652b5833600d417c83d107ca4b7495a81e11b994ad695a819b009a0be401a83d107ca382c01a819b05f20f541aa808300c20bcc30b92b2a56b00d40cd82f907a20f942668e6ca5674bec05f478785d60f3a0cdc19b00421e1c9dc8db79cfa2f961b38e0f0da21a1433e8be48f0f066c7408e0f00421b44342867d099a39f4314872d9cae0d9a0cdc021033612ec3c393b90e5a351e36884bb006a351a396c6d1097600d42de84c50e591e1e3c393db1d7613146db478789764ee20cdc19b256607ac0418061006a4ee411480bf0e6a20743e2878708061b446a347878da200d43c352b380421b44342867d0996134c1f38d4b1c3a2f963148e568337008401a86d103364ee45f28e211c3a38a437480fd17aa263c4c980dd07364efa5f2c1eb010601840cd93b904522f9405f52ad81fa3a325f2c0210da21a1433e86291b6e2f9472bc617198d066e0cd82291bf207ac0418061017e1cdc40887f900421b44342867d0c52395c7108e1d1c5239ee3748e7b1992114c3078c3f08fa389272bc1eb0106018405f8735103a1dd406d80cf00421b449568617179e33241cd83c10dd238ec72b8292a55b07ac0418061017e2f9601086d117ca3a561cd8bd08337036c0f58021010600d403084d1099a3a9c7588e1d1d36102c17880bf0e661cd4417881d0ea21f149b792e308c2365c290819a9d231f0c747c82f0fa53a3604682f701b9126e047849a80e7018405f8731105a1c6403980050789066e0ba819a9cf71ba42d54df9804236de3688e9d1d4a350e3748ccc9a7305cc1b74d319c06088c69c4b4f9a86088c717419b81aa1a2433e819b02ce05ec1b7419b83d6036c0678083005a040408582c5034606841cd8b4e832f07ac01080830022102c0d1839b0449008601a8021032e066c06f80e701d203843d58d891a620be496e83d10112375c1f284cb1c25066e0cd86d1004200d46fc8d478b7a174474d4303817e4bf40aa419b833637e40cb8021010601846a38367098a100c18187c5103a1cd405f81e1015e1eae36887aa9a8f008436880351bf216f40cb8dbf27dd1eae74092351b9d066e0cb8df927720d9c2628083006a39ec030802108061f1440e8735017e066c0f08db688071b4401a85bd1a8e100c20587ab1d131b4424fc08f093d39ee17082ef05e608a41e88e031c3a0f9404680fd1c274aac06e4d47898a1b4401a85c10a4216f403084610c2e351a6fcc1970042134c2658e81015e00d406d81970042132c74083d107ca39b26f2cbe30c922fa2181c2e905e6381a0cbc0210da2065c07383031bf1374e1ad8b449a97132c74d43038042065c07380e101d236246ab839b060636da698c6d11a9648d46984db78da21a1433e93b90c520aec91a8de10456370a15dc2bb1d69362636893211b91355e3688d53246a37141118d309aa7352c1118e36939338f41118d528607065c07080e90042132c26983e71c9e352c1118e3707360aee342867d060638720cbc1970736362415d8db70da2008426782b303221b5c36a8d5727724d1c74d8091246a0b6c6e981d9036e27226abc6d1099e064436b86d50d0a19f47528629268e3a6c04892351aae07643818a0c9b6f00846c481971ad3023c36884cf093e104420180350b7a174404180611c3a3a3c124803d08ce01cc38c882d0df2005408281071ad2365c0b68e6c9b1300840cb82bb141e0e6c25d8d8927721c2a6c4c3b10dae1b443698e9b1c9248d46e983fd174f0f645d34a0f8da200d425d85bd097a1eae2e88ea68577065c176808303d6018405f8733105e1dfc1cd82ed01060aea3c3c5bd0e5b174475a43e78996134c75a419783d6008404186d1032e023c267849f006210441f387471b560b1417b872d1d4a3924746803d268e1e1c73d472d898a3a543968b35007a4eb404b4747811e1b44267849f082200d42de849b0762064436b86d50da638cc71884c508ce38f471b8e471bca48d426c8d3b03b20bec6e283fd036e38ac1ec8a0e87cf1b4401a84cf0b821484047849f0822100c01883b100c20f9c6d582c504520bdc05f87310e6a20b440e87190f8a2cd4744806108b2118423386171c250f9e26783e6832f00843a3870b032d0f9e01a86d107ce16f20cbcd8905ea07ac0108db7032e1eac01081eb01060bd403080bf1d131cc441687851c9239ee17a86d106160f646fccdd3246a3a6a3d5c2f5010607ac03080bf0e6a20743ba8731105a1c643d58e19266a0a34002806e8f57020c03080bf006a1b443d58d3501b616f46a3c5d11c3934d60468731105a1c6403082c504a24f9a3d5c40b011a018405f8735103a1f1401a86d10c2e118429085c101b60b1411f83c4832f02340418061017e0bdc1638223058a08fc0cb8731105a1c940418ded1a8d065e0418061017e1ccc41786fd0e6220b43928d3500761eac70c8d390816065a3d5c0610f5534d6399882f0dfa1cc44168725010601846fc8d35081600dc0cbc197012536de17a808303d6018405f8735103a1f1471a8e031c6600d403086d10816185c23085211c6e132c2e04d898042) (q (ReplayFast.packedGroup 6 0x1a1c33e85370da22d645bd8b6d1d4235947524b598ac23aec7508b90966b1e145a28a0e8f57064c04682f7058a009459a87ab168b03f459ec4cb01b92cd601a8179141f19f4342862900421b446848d2d1a3a16ec6c28d28806b00d46d980351d0200d40c9878502f23a9c10d867d0d120ddc01a808d05ee0b04758856113930c4c161481396b21ca23ecd31f012d0fc62b08d4106b638820c9c02103260b463ec8d16832719f41f886850c52204c0d6868903260ddc1cd82d11c323654757933506b62d0a168c81307e206b4344867d03260ddc15d89c909960b424e4c6d1091108ae1ad8d9304563672168c39b168a38741ad8d931b3a185c1684989804234246e98cfc85770aec3bf481387e21a2433e819306ee38bc7018d8106b60ada3e2c6e916fd0ade342867d1c6618a415b8b9087e306b40c983f10d1219f41bb821b0efe1f143ecc2a11cbd1f1610d93b9006a0e6c0c486870cfa14dc36a86d30bce1f643e28ea68fb31b4459e89891c420d6c6cc47c58ac232923bfc6890cfa0ddc01086d11a1233f468b85bb25a10fc6344867d06ee38bc71a8e031b020d6c6c086d10cfa1a1c10d8e330a6e38ec292856116d9064e3bf87c5035a064c1f847d3862203721f8c7d30da21f6473f8e7d17ca15841f88e828fb319f4342862907361f6470c8e9704563aba3ecc6d105760fc629985c085770e6c15d8be90dd20fc215dc67d0d0a18a47528ebb0ac20a943ec41938cfa1f14342877f0fa6064c31484cb0576383c73e83670c2e36dc5f181992636299215dc39b05763a6a0c9c2a5102639fc0c98ea89027204c741839b07e1204e33e86850c5215846a58db70fb31b441cd8bd5179e38a43098ebe8fa70084342867d1a12345c696839b0c5208ac68e47c5806a1eae0bc8785804234923bfc0211a160a8471647439c7a1a1433e8e330c520adc3a147518ac239c23a3d3af0ca91ce69d393c707ca0dca396c7ab1d0516961ec8214891317042a085bc879f02149a9435d86b64be2010c02103590ade71e86171c05066e374835b172501ce3e08718806b13349dc4021806a01cc06f80e701d200840cd8e871b92393c04480af060213349698e128337008403980e71b990086010819b1b6e1b440108e9500e603a415b819b01ce362401092ab1c910ade03980e1169e01cc0708d3101ce355c0cd89c90042066c342867d0c5237e430b86d1198d066e0cd84cd277201cc07480211c8a1b5c369835d033613349dc807301d2039c6e486890cfa34e41bb419b80e6038407480211c9e3a046a9839b05f61b44342867d26de2f3c31282a31cd901ce0cd82b7015e0adc03984bb1b7d0f0e1ec8ba0856f0adc73e802103361b5c36993a306bb4e2c16142b786ba0adc03984bb006a1b4426183c31aba3a0a1e1c073098612f40cd802107360f0c6b48a0e87870acc36b86d11d52391c16d8a8486bb0adc74d8073097a130c7538d691d610b0e1e1835c856f01cc25d82b727b60b0c1e784c51cc9100e1ec835c879f00d43688d5d1d750b0e03993db1d6a3ac42628d46856f01cc0f68e2f1c66130c3ec87471c7507b625d8d8e80e7066c03980af00e60c040f692931c3907b66b082b705c600d4039830107aa0d540418061079e1de43fd8739017e07b46528658856f3584039830126ca00d41ea835507a20f5c0308e37011a0b1470e823f05ca49420cec003032f01840374073833a39f40ce8e17033a065c041806100e608a46b080210da208949898ea4844b02fc398882d0f0a4acc1aa83c3061506760cb808300c201cc11480bf0e6a20743ba819d044a0e6c70785a506cd089601086d117a1067633e80730d0a18a401086d1033a1cb4707419d804201cc0ce867d0d0a18a40cb808300c208a405f873710221fe439a881d0f8a1b441128e291c060adc2018e7b1c410ade06d8d34844b01cc0cb82290cfa1a1431480210da2395c010819d0106018405f8733105e1f4c398882d0e321b4459a82830efa3aba0cec67d0d0a18a43688e1d1cae3ad2039c1970336020c0398ced044a4f8c15b819d1c1d0ade0418061017e1ccc417877f0ea2008415b4225832e01cc409419783d607843d582c280e701cc0cb819b27c600840418061017e1ccc41787510efe089470782b78736068c00782b6844b1cd440e8775099a01849c9419783364f8c6b08e1d1d0209240f592b480e7008404180610da2396c2668d9f1b4e38bc0f580bf00e61ccc233882f1c621d443e98283032e12241124e5b9ac2387471b8e8105e2023417f82c503d608fc95a4d61833635840578d6103364d947274d61833639240cd8e4503d6020c0308d611cb60bd405f8735103a1f140108e5b1c9e4aac26584029ac3066c72281eb010601843b880bf0e6620bc3a8819b1c8a07ac72780210106367c9da81a3020a041c6b052d187360d6c59e52b58106018405f8735103a1dd401092b105160d541e1419d84920672955c67d0d0a18a43688e451c0e396c7298d858dd2185c66440738106380c99b80729ac336140b78d609ccb351c74e4d4b9a9638cc7328e7d1d3a2f56368839b0dd22f52732cea519db133474d4ca589a613347584bcd884a12124c5cccd197a167465249898da22f545e6859d17890b0e0f581ed1d05066e01a819b131212ec9dc82f9009a131474d82c30e1526260cd82f9006a) (ReplayFast.packedGroup 6 0x5cc0bb418785fe19720bbc6d127de48da0b9c4d3057502fe6e781e101063a0c25f8e811b3e133472280eb00ca0b9405f8735103a1dd471782e500ca4e4a049c6d10336024c91a8e6d0336024c0c386d1246a1e12049c177006a00840498d2104463abc0f68e4a8127024c0cd8177006a008411483c302e634a416882a71ce105ce344867d0ac208ac161817306ed08a60108d2d056e3aea049c177006a008436b86d307f2024c6908e4b1d5e0a9c0f6c6611d59024e36980350dae0fe40cd8177045207b404982a7051a0b463308eb881270df40b98092851b1b442b08d42845300840c38d2c83db00840c38d0e833705dc01a87710dae1a2433e86d307fa07b40cd8e191c96375403283d901d608a4754820506ee4e820cdc1ed0da61b5c01a83fd0d1219f40cd820506ee30ac9d0419b8da61b5c01a83fd0042066c3858d0e83db1b4c36b803507fa05dc3b881eb01061b440f68e191c96375403283d901d608a4754848909760a32114cdd51d5e07ac04186d127b61ba405f8c1517561cc40cc882d0ec208520f6c0350da207b40cd82290912132c6eb42298ee21b44114848909963872114c0eb07b207ac041822909820a3603292b084531b441f3848883371b4c36b803507fa05dc11482d1051a066c71042d19bc2376c2b08ddf04550a3636986d707fa0a3436986d707fa066c1ec86850cfa18a474e8617184d0a3607580650ee207ac0418ebb27b6158405f822b08061cd41aa881d0eea0a6c14582411c0108a601086d11a5a340c2dd8d2907b21ba460a41ed8da61b5c1fe80210da2343c0cd8e5303da1222112c065051907b62658e4e83371a2433e867482ef00840bb82ff03da066c3a38d2104470a9c73441ed82ee0bfc9b3419b8dae00d40bb808d05fe0b04162825105be066c07780250ee207ac04181ed01ba133426992bd0e8e088c11282a70ea208aa112c2ff004234242dd92eb26de0892111c0211a1e0b44729419b82ee00d43b881eb0106066c70c8e4b1baa01941ec80eb03da4ac20cdc03502ee0bfc9b386d7011a0bfc16082c504a20b7c11f80250ee207ac041802103da066c26980dd01da08a4687419b8ee207ac0418223045203b406e84cd257a387404181eb0ee2066c39a881d0eea4dbc14642d18ac20a9c115422980423424681934300ca0f6495842238042343c07680dd099a393a0bbd2af006a05dc11180211a42061c73442239c6a0e6c72586d70da21b4c1fe8dd507b208a411142bb8d0a19f416842238da22e845d58ea90b46165c5cf8541174505de01a822302ee0aec0c486d1246a00d4010877f0b7605cc11543c38042062468742bb8da248d401082bb1a150b4624082d082ef088c26686d11aba05da1abc737017d05de36986d7006a0ff41e1835707e20e6c38581770ac22e9c6ed41778da61b5c1fe86890cfa05da385c6890cfa394c33ac56102ef08ac0bb82c287e3024436986d707fa1a2433e8e2b1b8a356c201822b02ef05dc1bb43578dae1b5416d81d907e20e6c33a870b0ac20d5c6ed470b8da22a1233ac6d11b9234f472981b70ac228121f8c6d11c5634ec6e28e3b036e0f642b08a16878700843688d0b1a1e340c2dd839b0785088e3c281890446380c1cd80351c0e1b5c36886d307fa370c1ec8ba10ac208a471042238f0a062411142d18c4a194a15dce3b056f15840c3822b8dae1a2433e86d306de0fe41614223806a1dc436882230453134c244422380ca07ac0418e37073609243a4819b9c9e375c75880eb2795064e076932c806b00d40d6409380421b446848cfd1a5a16ec694835b0f8900d601a802105a100d633e803501b24ee434286290d12024c70c8eaf266a19d406c93b91d5e4cd433e86850c521b5c36a86d103ee081475486e91a9233241cd81991c6a299c11181d8812700d406c93b9045219f434286290e164af404181df01ae032c36b86d50d121c9c1bb819303f60aec0cd82b3058e088c16281d9047e08ac15b8e171afe370c6988de30816041c0db804101c600544098092856f0d6c6c98d791a5e185c07183c48457008415b822b1c2e342430782a51c4908ae15b822b054a3a8215bc6d116862dec0cc89f68457008468e8cf51a06185c0db89f6833719f4342862903360adc152822b1c2e380c712839b0ed10aee33e86850c52008436b86d50da234b47148d9d1d4a0a941ad8ebf0c262d0c5bd93c10332088c0ec89f683271a2433e872706ee00d406c93b901ae032c15d8a0f03260a941f882c08e4f19f401a80d927721b5c34486d303ee081450782a106de0fec3a882c28ceb0ddc4e48d9484570d6c115839b1b010ade5e582b683370084685839b1311064e3a18e3a806b19d40c982b303362d3c1638df10082383c0328035271a0d9c73f80830452023417b82c5047e39f420586170e4e362c08381e9002a1bf441787330f8602fc97180e30e591c9e01081791a2d066e01a8193011a0bdc16280250d1219f43d5837703362d1439349c986b62e42393c08d05ee0b140128b350cfa1a143148eb50e4e27241508e0a93930d6c6cb47278e4e2e420cdc6890cfa1eac1bb80350d0a18a44e48e191b2a3abc99a819b1d5127260c9808d05ee0b1401282c1006a2cd433e82a50f561a241bb83f196b20fc44e44b598cfa1a1431486d116b238a470b8e211c4a15843078b7a96b3))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc3034d8b8f4a49940d84d898d7605841b84d858b2215d26c0c23507f535fe0e1859d1af320042e24d738bea00ca6b4c4ed24f61fd26b2c2fd07a13586400880303861f7c28686670d8935762fa85f30065356e286811b03ba082c2e54d578d2a1b926a9c6a10d8a352e9c283dc9a93052c1a84d47824a07026a1c32107450fe618983f89a83020c0408d3d842206fa69dc7df0d8934e627685669a6b0bf49c44d3180ca1f2498692bb1a5f4c640058224813b163c04e83a901ba02240ec4d2d8b0215e2338c7550ce134a602a80aa8937126c24f8411247934960fd80fb1679348603185250f5249340ad4d1d807e018c0718d130336345e96687249a2706ec04a4d0f807a03a423580709a17010c3df4d098b120772681c03d08ce33fe22d8cfd80e601c267cc04b015533d617d8657899a195a676c5b309f615ca663c1fd022606a2652c0c9018e1962615c115035130560f7835b02a52fa627d857d0b5a15ca5f2c1a925ae045c2b941cd839a1b925f1c2d30dc92f562c686e4979f075c2c780ac97970be418d4bab875a0d2a5d3c4690c2601d4960822485870d6c16192c90515097e12f87490e952e7e1ad81030e6a4b240a94b91882a11021f7c3f507de1b925bfc4cb16f711fc2724b6d84820d24960828a96b319fc367482f905e0a3a5a7c32d06952d0e035820301b90fb61f686e4967f4eb404a4b3587ca0f2a542d2cd25b52076070881c94cf162c3724a0f85f2081c5a249f7840e20c23c0c24305721e0413049c9880a1162085c10b02cd262610b809526661d8a49dc415088920d601b81b700dd2046269881090630c04923482fa5b2117a416c73f0e5120969ab821690470c841ce481d806e065a40dc33d0f221ecc1ed481782aa1c16925870486eb03bc1ba481585aa1b92409c52502b52046180865a901f1744272480d82aa4f140d0480b86aa4d4a129c2530509178e2f186e4900f17fc22248058fb61ca23fec1e1036a00e403747fb81e612b405647f9a58a065a3f6c77107b9105620a84130d211f9618083d28fb74d540cb47818eda1e023ecc7690b891f1607280410f890dd62eb84e486db0db434183748fa30a443e7d2d908b51f1604093048f7f02043ec43c580ca0f123ddc06525651ee6043893a8f5f0b946f446fb80ce1bea3d6c1e325850a36176828c8efb021c3be47ab80ce4d6a3d4c4bf25c5066e0f1819a8f3b078c59f479783c64fd23c3c0811bd91bfe17586fe8b7700842dd407580c201d2038c06100e1067e041819e8517019414540978102025a15cc0850571068604181a08347020c0d1445d80ce117222dc06708b5122e043848a88b3019c22c446180ce118222fc06708bd0a3e032828e85270194149429180ca0a420adc06302b50556031815482af018c0ab415980c605620a9c06302a502560408094891b021c2464785904a20323c1c8250fd91dfe412879c8eb320c43ac4701903a1c023b6c81d0ed91cfe40e873e8ef320b43d646f9905a1be23bac82d0fa11dc63dd87b88edf1eec3d4476b8f761e5a3afc7bb0ebd1da640388048ecf201c3f2475d900e1d723aac815101d1d4640a87ce8e1b20d4386474f8f5e1ff22f7c7fb0bdd1d263fd876e8e8f20443fc474390221d9a37ec82f0df91ce641787be8e6f20bc3b54671903619c2386c8170ce117be40585ee802b1c3400a47098e120052382c70500291c0638080148dfb1bf400a46f98df20052037c0e700c201ba39ac0650f0d1cce083806325950fde0f083f68e6303ec91c4497811e125a056c0890159180e34a8602869f1a641a743518d320d4224cc08f09311276047849c858b023416242bf811a0afa160c08d058115d636885748aef1b442bb45798da215e22b9c6d10ae5059e03581668157022405540a9811202a2304c6950c11181634a86048c0f1a54303451f8d2e147a1a6c69906990d4e34c835286971a641a546cf8d261b3a0d5c08b035506a604581a8835f022c0d7457b8da215ea0c9c48703251cb60108d288e4f0084690471d80423472385c0211a1d1c0e0108d088ceb008467e4661804233e2244c02119e9100e0108cfe87ff008468b406fa76201ba1fbc083020a06d40cf43f1895a13821f3c6f70dc90f0e38e881d0f120c2a0eac0e92679074e0ea86e303a50d9e1d582d685a30b9c07583d906150a3604281eb07360a340cf42c383d601941ad93aa857b1764920428d851a0af215dc5bd0b7e13ec2bc428d8f061d52115c0fb09c1086e1ff86dd07ed064e01a86890cfa064c98a8738832700d417c819307aa036441186d10d0a19f410d8ccd02e60a9432c86210586013210dc1ad006a0be40c983d5040e208c3a84193806a0be4344867d04560dcc10183d103260c4c95b4193851a00d433e822b25ba1b5c36a8685032607640d682bb043618a402686d105a237940cc870314d50aee0d682f90da21a1433e82a50e8e188402682bb0ac20b4666682c38c92331a15dce211c763ae417586110dfd064e33e868906e6064c01a82031ae50ade3d787da851b05cc115d33b006908a6416874e84474ae414941ed802a4ba43bc419b8206054a0bbc08b04022d120b9c0211a2500d69ea8034817f057408c40938306075a01ac1ad0126368404980351cfe02fc0b98e5f00420a9c68b417386ce4e0472240bf9c1e008468b80bf1d02) (ReplayFast.packedGroup 6 0x29c25c531b80d601a40c7531784824ae298ac0d100464a821fbc4ed0a161f743f8934f0aca06d41fb8215076a0e72989c14f031d4c4697f8158a61f034c06883e107a54c2e06a80d100d21b442de872c97d32fa43634f05a6163b1c0dc8f04a61706ec0da8ec4905b0254416812aa60f190c31f894ca60b38ac0384cff8026001467f52fd8416063a97dc07108461ce438d52f789d64a1a97ac941024a215a961c0d501a216fa90ec6b50702404a144c3490e320a243bc5217863e206a681c4051a05485606a80d10d6616fa8c9c3b922ed252614992c902b524264849191230a183c8c949099212485430892169213184c30b921c91bf237c36680d501a215642a385bf2585237e1cc85470aa6156497589491212237c471490992924bac06880d50a8e16fc2ac80d323b224241e991c512524bdc356845325e94bde4aa83b9123124a649483b91371252606a80d30d621964313490981a203542a385bf23b21564809869b0d6225248e292f525ee114c4dc83c112114bde06880d50a8e16fc8e2855912aa0f0447a52f581a203542df898312f225fc2e287ff244e1bac30b860f232125261d8894925ee114c4c192f512f14bde4dc92f5133125264aa894925eb1a6c979c6ef0fb31f6441e52eb81a60344035836d0d6a404c1e852e987b64b8e3b8883e9c330ebc70c5231875a48c2970c5830dc94b6e13f92d99b920d2a968c06b065a0dca46fc8d511be236c96888d8a5a717c431252d189d64a1c965c5c50fd21ffa961d1e3257b035406184e48ad7035401384a30ad6125a95cc2e507891bee37d8224a56b0904959c2f304494aae06480c70cb515b62b692a0a52707a4083815a88331064348527b85d60a4a939c581092233b2406c1e9020e06d44064d4b9a961b1a6f1c1c51bc51ed63f087b4a4d31a7c36052518d761a42927c6f5249d491e0b086bb24792156333866910a949062c485e69c4b0dec712523d89f614da026c04d0602195291cc39520253ad62f88eb49b9f180c92d805b1b9d48de198813906a110d61d780a705b5109e2138435006548d61dc83dca03f3cb48b3846722d1405635890138de61b3a7decfbd11253f26044808d04fe0b727dec089011a0c4c13882d89d7f09c41a94ebb8112022c11781d29d731fa42944eb58c6e496a756c3a5069520d60f088349d53102c96f4e81819e030404780891d013a9606780cb011e022c34085bf0af53a6e382819a9d2308ec2004e878b1e12d2741d01d202606dc7cb4be990421e440d84993a6fe0cfa487c27505b121f61d48089011621f2474c3c12459226e4108791271d21f62c4823503b121ce276850c8f37023c045857f0f35219e3ca876725112156286833f109f1dac3f3479b89ea15e21b1c089011a0b720a8c0cb02a200a40b38547138105b61d5816c82a3243c0a888e9078227120a8c87302a20d8c189889286c71b8c9b4416986260b6a0a8c873121e05440b488d282db09c416e41698dc60224046887d05b60b74182825d07b61ecc3c8938f04e2226a0a8c8730dc63a5448781510112023419386a302d221541b1877f0f6a0f6c18282db109d05a606580cd07963a54487802902ce03040478089132605a45f4823d0f3605b4743808b21c11e6e044808b10ce3a420b4c1690f35264e351832702a23aa2439c90f132605ec0ba816f1d2a3ab443945ef8bde1c224c9c0290196059c752890f02a2237419389930e2b1a8c38a48679d06407c0dc8fc88f37243c74a886711ba1a8c1938151019a032c04483cb12460ecc74d83631d060e7c3d1879a9d5f49a441c4e919d224322756c1990112022c8638fbb0376404a38ac3630d8a1c544154ea983320e7c93487a49d03139425a416982d205b474a88dd10ce3a044914ea78b2e1592752c08f01163a8627d857893270f044c94e9d8112022c2c4823103b13a6e3518327076649ca74bc7130a193a56044808b02de05d40e94e01874e3802748d01503763ef2741c1b5036e3e62740c0891d063a04743cfe7036e446a741c08b21c23a061d98e7f8772245a73ec0550159095e12b82590d2139ee3f78e699002171a6eacdd5075e02aa732c4bd08161184748848c9cbf17542df4e5b80ca090437c44c18982102c30b84609caf185c22f4e53820e0c0a727c0e501d63b1a725c14106a539260ff81a89c8f1a943764e4583f20372419c833103d38f602d893a9c771c444134e379a96488a00ac2b7002938d607d80ef1f4138ce37886e4833f07a4083819e9c63023417e80dc9c5f040c0838f8a9c5b04549504e2b8dfa1c6a181c063060538a6262860f08b5044e0fe811302cd389619683ad069938860ff82fd0795387693287b49c33163c05381dc9c2f134c2ee439187220d32701c4eb1c05384e2ce8e0fa722171c703c7691079380e9c8850d0fc220e2700c313080137e609e834c9be309c41a54ded828a0e2c1a64de98de61b926f2c4fb0ae9378e08681a89bc3496c20e850a9bbf03cc2714ddb8da21b926ebc0a705bd112631f8602887f10fc00f84489bab03cc0564dd380aa12a46e7c411088137363b5833c9b931a343034dc58b2e171a6e1c4eb0386142a6dbc4f50a3d36ce1db83a09b4f09fc1a84da187160d4a6cfc1611b3b1aec29b43718d760dc26ccc3a504f20d4a6cbc31f07720d8a6cac32d069d364e1d2834c9b1f)) (q (ReplayFast.packedGroup 6 0x12b42f090111f12400c0f3840f05464022207c06b00d23b5c070803708d24044803805f08a20a7480243f3930e118c131806b07e6149495e900e87e7098c4c384c30512118c035840f08d2449495e900f206607c41f98fa10952417c151903d209b021c02f819c87e7118c95e904d26890fb61f983eca09b038401b903300be1144826512581aa030c9a5440f80d2103a2d4c081010e3b042548ee8881b01a476f8241081a01ac76b81f100be1cec3a785a9078a035406980690c16192432d8ef0930f261c8929058a35f40c417282a3207544960c28288a14b01ac345867f0a6d405e32483b91c8d261e144826308c64cd40c285db0bc2009c00b9021203201a4773806b201a039c0f885c30b22034425084ad1f3a00dc832901717ca06cc4c4428988c61e2406a80c3004e005c8928289235e1104256898720863fac27280691eaa03840b985e10bbe447c372932d264a43924c3c28908c6009c00b91af08821284892806902e61e24131859100d6261c7718ef91eae149495e85df0dca4cb42a08f070aee15844ba498784c60a2423191af01aa030c0358469130e42ac292932709c9261e98a84690512118c0138017235e11042508445224a01a40b9878904c6164403592bd0bbe4c9c37284530a4a4cb4852906f0aee158431c8986a64f10742a0855712ca408c4c053158512118c03480d5018601ac27285e1031d46be144846301aa030c28d91af1aea40728d7c06b00d24bf2144c2890a364112144c06904c6118c035805f23ae130c8228f59214e45b423481f10a4a479440381812296448c01d80e7032e1c643e092cd02b21e74004801105121182892c463004e005c28b8441095646bc89291d6a35f01a401380170a2e11042558f58a24b118c01380170a2e11042c09315094e163c25586e304c61644035802308d2411485391df21d247940a785250ac2201c1a5897521d71a3c34185368e271c4c285506b8422172a832c0e726494186261805f03e21494424819d81d20b943bc83030e32067282ac249078940ae1759326900b20143c3502583de353a419c8330fe5267e2c3844088a30b9412084508f7f030c00b933088a31efc04b84510e524d64112470b80d2064c38549978d4625e699f926a8f13009c00b86970d2a1112131c2630f1201a44bc89970ba206147ad419381aa01a40138e8903261c9a4cbc78926a225e6131878912f2119c20e90550ba2265a4bcc02104c61e24231806b00be009c00b89790ba217542e685d3133e039c0c2854d239e111434a86e5265a475c85390e922da11a4041810723ca201c8a5803b04820d2438c92cd0df2112c3ce4eeda6fe06c24cfc185224525e64bc8185030244924cbc18523b125e623189790bb6177c2a6899693330a8c8d74997932e06148e8499781ce00840138017088a110434a84ad0dca061499690eb264a3fc24bcc18523c525a68e785d123a1098e13188df133e3bb44cb899908a618c434f89790d8220840e1902508ce14fc4b45025a6be1e224b4c51112d1265e3c482631dda409431c8996a04b409446f899f00d206143198f5ca04b118c06a80c308d240940c284e523c940962318027002e40ac28d9024a0ab06149855023a0461b1a815c46301aa030c0c284e526153bb63c493351dd940a6410879124d53bb60c291d68f131e247769058a04720840e18510a03315342204eed8f12416c2e893348f13118c06a80c31dda11a43c49067101e41aa3c4ceed08c6406495e8789208940662318eed08ce40642e8903320a6175481180e70a9a201c9a09028a04b18e42225019a0ca41542f085db204a039c9b384a126c2418480c84bd08164c542ae8573091a144c3ea880726aa0d24815536781aa030c270536181ce12b47d19325836e4c92776c0691dda1504231840fa57a3baa206c0691dbe0b941518ee0849b0934125870c86bf185c1799319261a1184008840f081a4d4c1af83590d821c3440f4eed80d23bb49b085d11dd54d9638986c0a6c301a49618eec84c7118c06a80c300d2170c131936109ca3baa9b0c5c326c13dbe2328f6ea6c3098c9afc46301aa030c2729350a6bb17c430152318d3248c29adc875042224d29a8c069030a3d62834ce8f0ee5189e1788d4e84c7189c0c282628c4f118c06a80c320d2189c234934b89ca419a9a3c7910685189e23180d501864d1a311c6270cfe188a834c46301aa030c834934789ca4162834c26308c64af43c4c789209b0a748144789a68a40cc01d82e5209a0f5c074830b0fb61e22826d03305ca03a4120806b201e03440c5902303c61e5c1a48d4f06aa1c6482692ef0fca089430b9068a68b0a8c81e534180764cf61a482410e361cdc130533b806e4afa131c46301aa030c13184e52089098e0c0826308c6237c2ad851b265d4cde99b846b08ce476a99bd1cb08d2474a997c463257a4c2e8eb852d88ce473a131c463261601ac0138023002e0094290853f265e119c23493351cd6478c8b690a72246473c8f285310a5a039c0f18445100e17f48a582630d214cd623192bc900f009c00b8806a6630744054532fa57a475a996c0d11bc5098e01d834904821c6438d92cd0e6e0564131835506720cda992c0372197201404a482d837620b27dfcfbf219606e47e54fbf837606d47df4be389622f8a991c69d0dd54c8629085bea63f) (q (ReplayFast.packedGroup 6 0x3847df87db0e5202523edcfcb01c21f6a7dfc1b320123efa806c1ef0c4d402601180d103513b660bf85cf223e0d1c0688023201206cc76c817f068e173c88f90090366442c0ea871b0e6e00e406180170156403489d900f88d644dc256912ca01b442c806829d220140361208260a01301ac84181032216075438c871b0e7a4ccc074803908c604ac2839137201244b4235841f227602547e5829d2202396c0438847094a44d2804c027002e110425680951f954016283812a8b9f40142e7834702fe475c03590b903c6040c073803908c6065c41287190e36170c966873d0f3a04ac29085070732156a803c1e30206039c01c805f0e321c6c38f92cd0ef21cf43a1879d0256085c29085070b86166c46f855aa00b173c0bf80d1004606cc0da81a921e9400e01380170b023bbe28b84409dd7075417292a89dd30bac3d64ee7876e20ca772c0d301a20f2a770c17f02364c6a76fc0e7104936b60688023038e06a22e7c0d301a201ac6d681e303ca428c85785cf07c20f422e7cdad03c601ac0f390bb1b2201a438e85cf266936b623180d5018636b427247db80721f6a76dd3ad03a936b61a3817f01ce00e476d8dac9dbb176c7294edb8fb61d926d6c5c3068e05fc07380d10046085c0d98dad1db306a47df4dad836a06cc06880c30046005c0558587095a129476c8dad0356030c00b80ab094a161c034871d1db619e42e885729db7030c00b80ab0b0e394a6d6c0690e3a36b47294ed9818606cc00b80a9036a039c01c80d100d6017c01182cf05aa06a487990d121ba43bc86a9075080e0d240818de30e3526260dd89889daf030c00b82cd0151378e04282490df9267e01f898981c602523dfc03f037204aa2c2c027002e16144cf434780d20d1c7b9474f837626221a3c34700d23d543df85db0bbe155c0348f770c6601a4799806b1dfa346c38e83830e9d1efe1a3862b00d23d54231846f0ea2209c363838300d21b342ef80c301aa13842c3806b1dfa3ccc68d871d0e9f23ac1ad8f63261e1b921a3c46301aa030c27283468e77496c343c68b0a3d0d1e0348f7282ff118c06a80c302fe13941a344f38c260b940758d3108c2003400992b886bf162c279851e868f0d7c0348f5906be378a144c0691e39098e0348f731ede3dfa0bfc35f04c60a24034817f0bc2061476d417f80d21a1c0bf8f1c8513098c1af80691e2617847ac42638e9e0d7c144826300d2079c1a381731a223b8c7aa8f53098610147ac85db1dae1cec7678e530f7e07441d5900a8e771cbc034805f0046020407180430e760bc47a88095036606dc7248f069daf01a47aa806b1df2149426180d501a61f2c230860b0c2e196c7af434786be01a41a381851dcd394e2ef86e4868f0d7c1a385db1bc5353e03580691e010d1e144835f1a9e098c2dd874f068e1b942ef8de3830a1a1e0348eea8b77164406a80d100d601a401380230d0e19f436886751d124a8c29b85250b7625d26a7c069081b061467b434780d601a42068347030a3b5a206c06908ca378a1a3c069068e0a7472943478a4a164410586e30dba179c26181e70b86030c00b8ed91a9e0a8c6ea84a5081a0d1c0e8900a881b01a476e8ee11dd203ac043840c9db301a4729c1851ddd353e6a782a300d206147704d4f81d60b946a74de3830a3b926a7c0d100d2008c6a783af0756402c0d48ec11db202047294d4f91124294303888c8e9f0d7c0348f2d030a3b7a1afc35f0e9e45a40c290308e9f1d3c01e846b06be008413180d1200640142e185db0bc2177c80380e703ce353c8218e630dca402480583ab1bc61efc41290e5036e3faa805c023002e15340a7500981ce40226a7cd4f030a4172804c1b31049353e07385df0bb6008406980d100d606146b3900d235e1b946a78d6700420fb41f0903b1de2412a6a7c2a320761e5c6a783550796412a803d021030a447a802d33520070d7c8eb818520b13bc61ad8796904b20940cb4e3b8e32065a3a7c28906be472c0c290508b5317c492d435f88d2119c131828908c6035406185a90e9e4c2c27291670a4a07c4261805f0bc244742a0855701ce2124830898106be1b1c71d86648e9f098c231828908ce11a42d48185205e415c3a785410546418481c4987854646b23a7d2bd20a5169e2d3874f0e9916a603590a1030a402a1f9c5e122390a2623180d50186009c00b898707e6110428d82891de211a42d490669de301a42318027002e110428d80d501863bac2d4c54d09bd0a262318027002e0fcc220851b130e0a2413180d5018601a42a6853f09be3bac035900f206641849a243f3851206141f9440f80d601a40f381f11de90fce131898709860a2423187890b22034c06880c300d2017c33083f30b0e103c0f88525200616a42349067206e128425685e120c63e94813808720ca067480d903f07da0c6c70c8be48b5307c426180d501a601a402f8eeb1dbe16a477784a1095a17843098ee91d823b6c3d480e3261a4c6417986591de1400e131898705120fcc20785250b86130c20e846300d218ac36690031dd616a423884ad0bc21d447608edb104e038c3638981081a14e44038edca0070a24131898707e6103c29281f109860a8c2289003095a12a4819903d209a417a801c05f1f423e447ca84a11f3e021c0ce445181c200dc402440f80d201ac76b900f08d2) (ReplayFast.packedGroup 6 0x1c4c7b3474180d2008c0d981b51c923c2a389c3d70bc7034c0688383079517363b2876125fe1de4226c44f02a9098e0958287068e05fc22682a304c5125e0348f36889b01a4151844d0327118c151818b01aa030c27285db0ba2177c2a085570325113669584651a310d6606980c307260c6a0c9c19301a60344061806900460fb4372831b075e0b4c0d48f0510ea218429286331f05091634a924e82570a1c0c5834702fe118c2338469025609141ac83f1226611341519112889b0fc4884810301aa030c0ea8719259a4044407913086b309140bf8039050e062c1ac8fc301c220121acc245068e05fc01c828702060d64234818b00be0a8c7e880e1089a0a548824359848a04ac143818b068e05fc1ac80e101d23f121acc4630316040c06a80c306b2075438c92cd2022125c4078fce8abf03540618027002e406426f449783aa1c6c9998039012d0d6623480390206017c7e29119089a0a7487e424582560d1c234846702fe0a1c23180d50186017c122835909ca078c07380390206170c2e8855f0e9e125c8088fff05463f922afc0e707e21fe4808899924150916073812b068e11a4233817f0072040c23192bd0ba215342a08557048a125c80883f122fd125e07387f8848b17442e181e302fe040c1a382451fb245fc0dd8a85202109162e885c303c605fc081834708c6017c01380170882128424b85cd100e1d3c7ed8fdf1fa612f42058525202226043a2874d0d8e3a3c37e87cb1042123412382450f52157c34f88188b9b040c7f091911312345c80844978102021c7ed412b868e05fc01c82870316125c2e680e70256178c0cb846722fa00e4081846301aa034438c871b259a1dd439e90110f3a40148c685210896113c25485b9230e157424645e381ce119c01c805f06b2178c3898197130e1c4c02f835908c600e408187190e364b3439e879d200a112c25482a3236e45140438e5a8e27039c23484670072040c231805f241245640cb82410e321c6c3a092cd09521e7490c844b010e1bf22f1c05f06b211a414e829523750d660f180e702060754172871926aa4b34977879d08a6113c697412b88d204ac1ac829d1ff90d662348359053a463a1acc25d01ce00e423183588257039c23480390206017c2f1812b231e11348ac45e381ce03540688fd506921c6496690110f3a4c847fd412b8d9a039c2318039020606ec0cb87190e364b3439e879d02561484283855a86b3065c0dd808103c6039c01c810300be1c6438d871f200e4b3439e874305ca0bc40cd8129042a0d6440d444d810211322e6c46308ce11a401c810300be44bc886913f0b9a3f3404080e1053a440c226c241089a0d242258e2a8b9b173414e91028b9b443401c805f04821d0425482a3227a445c043840b1c560752226c241010203841a48719259a4bbc72d8155089a02e411245858d8e13b4389449788ce062c23180d501a2009c01185e30afa161c2c285890b9a06ac24b912f240e43c490285250ac220322f1c54d0b86118c23384690316178c4b48ed70546482276bc46308d2030c00b82a3231e44fc76b81b303763ff46e980a9052a48641659159010e12f477491a29daf078c0738039104925a601c9117237646b48b180e7100e4cf48a245e3872603a423480390316040c0cb8719259a178c8c7913f182a1e5c8fc83551dc9178e0c5829d01d200e40cb871925de4b3408184630bc61e244b445e388ce45f4897915505ca178a4b4c10301d200e40cb8719259a404438d933325de170c0108969221a46340f188251312174c0da8fdd0dca36b486b496981d20b9460a89691dca0d543cb8b6d220525a689591510bc71e7412084530449145e282869087e70e0c475437587be172c3b487b6850f01a41ba8fbf1eb1054e01f80810206078c4c480e30e521c9497f87010ef20a1c0a943f181aa030c1f84375868e118c06a80c308d2145c07080e706ea4cdc8f28ff3224e12b42f084de86eb145c07380e901c20d1c233806902e6118c1f991a9234a3f8c1ba911087e7145c07380e1068e119c23180d50186178c27084e512d212b41f949698bc23f1a2f1c4632616145c0708fef0f7e05fc03590a70206039c891916d1cd600e4034817301a6030c14c914b04821d041f7831b014e0b4c2f1923a8e8340143a087498e9209823dfc027002e12c4777451782fe00e40cb834708d205fc01c846301aa030c38d93330a2e4cdc8f28ee10bc2137c25680971fe5145e38d89691f7e145c0bf806b214e040c231873d266600e406880270046005c80d8441200a141c7f7812b0f7e06cc76b501b81a2008c2548fef012a06cc0dc8ed7835243a228bc17f068e01ac853810322da1c6c39e87190072118c02f8027002e477c043840b1cb6378c8a5919b100e17fc2838517088604ac0d98ed709693efe7df8ee0a02307c47e5c52502a925a638c92cd068e119c0bf806b239e4284081932f0bc225a488e85250f390d1e7e5834708c63b648eb50058186009c00b80ab088206cc80243758f120354061801706ea12b46ea500f83e2054a804c2e501d240927e5c18b068d3efe2318ed981aa030c6ba47dba40211ac90945cf88d63a2a1a3c34702fe173c88f8ed9222a1f6c7e582d31f7e3744034871d08c6035406191371dba137a7e5c0c3002e02b47dfd00f054644ea3edc0391f96)))) (q (q (ReplayFast.packedGroup 6 0x904178828a881f03b467c43e189ea15d21a3c5f900650a1e34e92290dd507561d592da82ff194c06d86548257185c95940b982560a1c05c817f08c6035406184e500d6062c842417f817201ac0958287068e05fc23183e1007211a40ea92bd212a43047da82a313123b6c84d41d5881e118c06a80c309ca039c234806b01aa034402f8497212a430425482a3217a426c04384bd08160b940ea87190eea1de424681e70aba16f485f440f88c6039c234803900d603540618027002e137c24b90952182110c2ff855e87e3163c0ee43e180d204ac03580b9266a3c0205cc12b050e0d1c0bf84630b9a103c23380b907c2176c2ef806b00d219d437243e180d61e246c640b988d217442f080d301a201ac1f880b901621c3c0f281e7218a42c484b829d07c20f2c380908e8e1f02c405c806b01a6034483c9089210e0a740f9907720fe0f841e5870186aa2db21f8c46908ce00e42e885e100d6118c02f8701210241e4844908707e20a8c2618fa920f6020407082e5257d1c0623484670ba2118c035805f01ce1c049b3870f216a424c85b8fb109860a8c6d6909920e60b940ea808325511c3e035805f07e212847dc8fab1f6e3ecc15184c3010e3bac7d6470181ce00e42e181bb1049103e2e685d10bc201ac034812b0cea0d1c0bf846319f63bd4781840f1dba1c3c3808ec28e1f130c03580690186005c1f88dd51b5a3bec2528ef3080a3bfc08281b50ac212343eb81a08e0301ac034812b0b9a17842e88f03081e3bd42e1817f0bc700fc071874e8b9b01ac09580690b9a3c022e9c7290eda09822e6c463068e04ac24b806b050e05fc01c8469218242540c5908501ce1534403855fa67a423224bc06b1a9e119c859444d8b16147a1fbc6790ce614da1f6c4ed0a150d760e188010b950a26274853684c74a2c37541938ee60a2a095c17f050e0d1c09582630512064a166c70f0d8d064e0c5806900be0b340c98f3707da3c720c9c2cd08c61e2420e818b032600fc040810300d2017c1ae8f0f1e563cd40f181bb01c6262425e840b105a1ca4392872b0e7e4bfc38082290eea1de43a1812920220c8c24682e307ed0d76048846300d2017c1f68f111e36393c17284bd089a07c41ae444d80be0fb401f80910102040c034802325f211341ad93331e2a02540d98e491e090fb601f80810206078c071855f13110b360c5810308c60354068806900be0b341f88ed11d8e3b2404384bd0816078c1f68ecd01d60b943ce844d0a4214947478ed5091a12262e8855d0b710fb6231878903250b36231818b020601a47bd8f371e3a3b4c25e840b03c60b347a683ed02aa1d343e584610c260a8c7bf43ed80d2125c29085251efa4b0c3df818b00d23c740f18f370f12034c06880250ba61b941f682d307060afc1e58f43173e3d9a166c1e300d23dec25e80871e6e040c02f80eb05ca1e742e692f90a4214941aa835b1efa3d9c96185c3043a0f5c77242898bc6118c131828902560a1c0c5817f02060d1c034805f09520b342448f371e3a078c0dd80e3133e157e394933325fe11340aa80bd0896054a244c12b00d23b4a166c06901023b4a144c4a10abd098e095828702fe0d1c1318289059a122499a456b8a6e156a244c18b091215ac08185c30ba21d0420280470e26178a3d4c6951db91c4e0f18069094a1c4c05a84c30e9e3b52389c06900be1c4c79581531d991c4e0f1810300d203ac3a78ec90e263b523a0c1e300d23cc47a48f7105ca03ac29284c30605178e06a8027093115ae0818463018601a400b8d011e1e3c44172856b257a174478f81f1098614941818e4f094a37522b5c02701aa3a24061856a86bb3c7c2e892bc859b0d1c09582890912098c143818b02fe040c034805f059a178c25e840b0e823cc478b8f491ec20b940f180eb06b91d06081806900be011c23287411e1e3c8478a8c150e8a1bf4120829d1e191d062328047020601a402f87411e8e3cac7a78c150e8a1bf4120829d1e451d060f18465008e040c08d846301aa0344061806900be03ac3a08f3b1e5e1b341ec82e70f3a17342908525043a085479c85c30376137c2ad85b91d9212bc6db474181d6078c081806900be0b9498c92f90e020d6c1208f69053a3c9a2f1c46300d2017c78d8f351e963d940f180eb05ca0f642e6821d0b864af2166c34702560a242448263050e062c0bf810301a601a402f80250bc63c6c79a8f6d1e96078c202804701d60b9422693330dfa378c1208f411e520afc1668d131da1178e14385e30e811e760f180eb0605178e1f085e28e830d1c143849702560a242448263031605fc25e810300d24cd42e88edd1a4e34046838d0d0e2707c429280eb05ca0c0a24bc0d301a24d3401a448981aa01a4013808709123a2439344898912125c043846301aa030c0348847094a347c2b5cedd09c9122624b8083010e020423180d5018601a467984891d8a3b442b58e5309c9125e0418081010a034c06880690046009424b8ec51d960afc1d781a8892f020c04380c300d2005c6d68dd5094a3c22226c745089a4eda144c347025601a41318f4d050e05fc389849705ca062c14480eb03c6040c068806900461d0460a92ff0eca08540d981b503523c2a3a0c06903160a247b3839303c6040c02f88450b9a1d0410a471380d204ac1318f4d050e062c14483d900d2) (ReplayFast.packedGroup 6 0x440627d9098a1fb0cd401950f58996137a84ed09d0a4a46ca829c69d20a5098e34e8262833b01940ce50f397520f045ab49a38b6e268c2df50f1a46e0d4419780329347069411081d6931f268c4c78593130543be21386bb09fe0cd434850dd8d764a6286bc0a71d0d43460b0836ca18304f41a950bf9b3e156a59dc3b707722cea85ec3b9076e2d1a85bc583034a15e285ac1651b3938ce2c48e32821f043c0888690a16318d43588624a15f07640c081daa14b163c25b50998b0615ca482c9050b3a23fa44dc89b0fe542561db8da2a12701ac06883d106d932de34f8cb6a11f0ebc053908d84ea0b72247c48f2485126e25a848f8936123c92450898226075a65ac6a51969421e12e82a8a1072e4c3605081a0ce0d2a83dc3b907b541ce35390730dd541de27684ef18f9135e26d84d701b91c5e2c887168bef1adc34883478bee0d1a2fcc5f90c4941d6214851ea0e71e842944d3ba72234ec41c4eb99d72207a833c26904ee00ca832c5f70c49418e1808622a0731aec81c4fc38eea1c927bdc6a31ef50fc62778fc30ac9028e05183f0a0bf06440eb4fcf872a3f3a70ece1d067d3f0e7e18528a0b3164c2e35057819216fa829d22b0d89414613c86049aff35fc92b504d8b3a396a825c3990d9d40fe31f9238a07b133c24c503b8d6e189281cc38325311ef637c87bd084540de1bf8d88a0671a8c94e83eca063497436240ef83ae076c07780aca05f007401884409d4f13b4753502984f61822813c31d1d8940962158606a04308bc10d501d8d521bb280dc58f003e028c21d8f1ca0330c7c3518360a00f046c10583f097271a74351869f172540162fa826b0c0d3ffe9d485931af13ff61fd829507f93fee0fc81d69fcb18cc57c4fe3811602240ed4fdf8bea096a78ecf1d096d3f76264849e8ccf199c2b34fa9827e3ea27edc6b91c813f6697486ec9fab046c4c94fd388663ad27e8c47d09c93f3e31d90149f93104424e4fc58b2e396a7e1c7830fe93efe3198c449e2b165c78a4fb987724e427dbc5a319513ed65cb86c49f6717d413586029f6303ac98b4fada4ba1fca7d5c3b9242d3d361828f4c994f13ac653415380ca054a7d4c22f03b93e0e02d84449ef70c7c40c928c9d8708447614f718ce619dc30f4f6f8b3a1baa356c31f0d5a1c326b9c6090c0610ec6b94f6d84220f7a7b4c7690b3a17127b2c6b906e53b262758ec924d53d862f88f4f8d721892795cf2b24453d3610583de9e970e143674419863e0cf220bc41708313d2608d8eca9e8f04947654f43860a0b5a765c8551d953b0e1dc8ec29c8f049442a8e469e8319fc92d4f3589921262798d2810a1d3b467688b308fdb1fb441f4f2f84ea0b5a795c31f27313ca620b811704aa127a793c4c909c937561d38dd49c8f391c3624f238cbe0f6a78fd28f0d8d3c7624f84c909713c6e06c83d289cf171c27386c09e2b16746514f118f4a34ee34e8d3a9e1f0e9c6f44f0d876638da785c0b912a5246605c89189e130844782c3b91c6d254605c89509dcb035c06c8ee49dff07fc1e84d798fde35e277dc1911a853bd605383af1ab61b1a779c31f06813bbe1d780a71a2d38ce3498e3289fb13f40194eeba7661b12774c6a907721bb26adc58f104220a40e187691ab509660d8928f0fe5094612c82510c053b961628031093d3b863168da59cb6369441c4edb8c5a49a276bc6330d813b562188eb49da71924316922c9da30ee45674ecd8f3e2be2765c6c5150b20843c881c315093b26427850c9d8f03ec2724ec5a7321b1a761c79324d53a9631f8d2e8b5318d42d44e5f8d9a3c4a68bc3131a2d396e35286490dd5395e3248c269ca7192464c4e4f844e0e5c1fd4e47a68e2082712c1251c4938ae1d888329c1f383c66c4e25842249ac70e83de9c1f165c6654df98b4647126ddc4eb1b7536be2758dae9bdb009406982c49bd31a4c6f44de38b3a0edc1088e0e9bab0c4c16f4dbb824a36ba6d8c6390c0536be350929e8f6b1ed49444dada052488a6d5c43b0502181a6d2c7df0fe5368e3248e46850f184c1434d9984ea181a6c6c37f06d9353e05c88a09a5f09d43044d2184ea180a68bc27505bd344e05c885699ff02e44a04cf9842206f2677c63d0c45338609282112039311e13982de98870c5416f4b9f9a0e0d6c67d4a85a50214324cfc1f11a410b0e17882c28abf02242af40978082025a4ccc4691edd26262628e56930f07ec72f477d897a1df23d5c2ef0f5525a61d68df8807f00fc4c448478b1e4c7a418c6b31d4920b61d28dec90170ee493a47e5840e1f92402c0f31ba91c9e1c48d988337018c0cd470b81c21e1a33ac083010e36c46d780851b4a368c6d58dbb0d0a19f440245bb8da206bc01792d701b2127c0ff8034804f009406982c50046034495192f100d601a433a8403020e1c7401386d101aa127c39384bd0e161c0c17285bb0e5a170429081e9006a4ce49a1880b07a915b6100856c904b0eac7e4481b827a3892407c6170df5201e04180851a85201630b862913611f5e11a92408f7f1a34312478981d21bea3b6c68f06e51d3e96280708e83101422e418789a2061a37dccff0df51ca6124927a8e27015c0a7470f8c5a337a380c6ab0d421a9c67746558c5e18cc67046538c9231222e6cc470c5a310a2b6c1170ad9157e03480ed106105669648158892f)) (q (ReplayFast.packedGroup 6 0xd7c2cd8f851336463442dc91f0b3a24e22cdc59b1f0a266c05c8975230a15144a3459b9336166c2c185810d361b14414876920d6216a2cdc69b261e1b1441087a301723e142c8835f0d0215d40c890c30b36210c47f854511e9210e1d9870c8b373e14987835f0d0216442ba81912642430c4cd859b0d361b14410879108320c7c1aa87a3108620ac3b8881f0f32034c06880690796445c80c83db0e2a0b943d68f62a22f266c2ce83b31229430e4cd869b0d8a20843d180b9218616748d988eea187430c35d91170e1a23fa861d0c311b5445e35d9117264b0edc47f53218d36266c362931f90524c563b485ca920b0edc482530f9f0a353c466899b0b3a151445645c990521da410985c889e3040c2788528923b19044704845860a0aa2194c845103e1fa441081c300d2017c2a8891d251213ac92b81210a52149c202835b06523ce28c6c545123146162a28954a22f1aec4c147cf898a09043e74f859f0a266a862c7a30e19153e068806b00d2008c1bf81a9045e04fc0c7435f86be266c2a78f858d3640c27bac06b1b193ae60cc93a892c701a47ba86171f0921de092926a9087201c42141098212040c286470d86420e7a1afc70d03e23ae44cd854f06be25d443b898301724bc448283210aba1a6c03580690d8a264c410811b0206055437c87a30e8a2184976822f0342063c9ba837f11b521de4cd859d0a9e0d7c4ba8eb90cfe1a0405c922525e220843c881c3122a4e3c0d8825d0236431443b858312c625cc92b841d0c0e26ba862c1250aa225ca386c3930e19258e28f842f12c51c36386854f1336489441081c306be02e4978859d1d7225fe2a8806b00d225cc944811b024a063c11788768e1b0d7c2a78eb90e1a236c35c897f13060dfc03590a32122184c88b470d93060c7c38a83c112091be6092855112c90ca6410881f1052070c3b492570b8e00f407380710e321be419485ed0e193e0632088b89d73153c4cd835f115a035406885bf119a167475c918500d642ec94d91d906b60dfc44c4eb993360d7c45688cd0b3a035406885bf0a9e3ae47c091911a9e11f48c64f818d7e18ac45688cd0b3a3e0275cc69b050e22fc35c88991d72148c862862b0c464c2e3238262a18b01ac862863d1a9d0a1e30b82869d734a6c1ad8eb924494be6035835b215148560358069023604940c7822f10e9263e073821526ae01c22a7c35f0a9e263c4c0897109d6266c34d80d501a216fc4e38fd50ab63e0423e87d90b8a200c3c185290a4e463434d86ef0dd60d6c30b88eb0d7226d2904c19126e93e063ec869b00d61bbc37583b10c8e188c6c686bc931f0d7c46f92150de61b242ac89750ce61a044c78f80a007119c904498f8cfe400c2c0925b12b925d64cd898f0b3a165c4ba454f86be266c05c895311be153c978c9450b3a25527c0cf810ae9254e05c855112a53f564e3859d13013e0601380d100461b941d481a8927f236c2ce88ee86bf3e041af86b30a763c2a1afc6bb1f024bc405c869b0a76235418f92f9127e3f541af493f9f0202e429d893e928f165c4a352f9817214ec49f80b9086e2532978c53b1a9d3e063598f8125b54ba60928510a5b715147854f819f0215146a74f818d7602e47c090c38a8a23527c0c6b71f0202e42a2894e9f030c7c7c0854519fd3e0635b80d501a6196c34d86c5103e489c4108791017214841eb80c300d601a419f81250a8a255442b84e50c923b4c72d822f03e6430c7c08154a59f164441952c38d720de496852b3a2d24aa6292916ea53f1a3433f8372a53b0c8438652999e5a185c7aa511780d6428c1b68617222d4a3e2bf86e49d2f3a5c360528d864e0ecc1b050b18be242c2945c6870c0d3d8e2928f62a503095c16241ed848207b424b4d17874e345a727c6f31c9d429605390a4a1830eb486047d78dea1f5a2afc2070abd025e0728096a2ab15f48aa527b80c64be23e7c6170f9e04aa933c1e302a90c5e18b830f01b937c61d58df0a4a3496c7d98426a49304940d8523987561b92915c059088148a607d9372a433499c0d84e1d9c3a4422905c2df05ba0c3c16252058112023c25b52018116023c2bc51f982c60dca8ddc15d06e546de1db8792a3670e0c3fd40ed81da02b28d7c5f3085a496a676c58319d946b630486030be611028d2c1d30226063a8d1c5f504d6096a8c7c18b03120aba8c3d2ed0e3532d634e8cb49a130ea411a8d08a133081c1e84ceda13215e4676820101b945fe2fa826d0c05094612882c4a2c707d49505159834e04bc0ed510ba21630b265bc1f903a51c063808cb6a2ab16b46f25151885a13dc28f5113811e444a89fc6d1227d45161db839ea27f424c8925135899616fa898c6810c49449627d9250a2330aec2bb5117876248b288ac02703b207740458e89021a4dac02c803522271044019449d893a17cc20886069f034bfc3b29141042a039c7c0415582060552888c2fd05893a26018802d0da24a8496780d91d1200d23c9c793067932d63808cb49b2f1aa46cb510b97d60ecc5cc5109876e0f7212ac5830a06069c12a9077a07a15e212ac583213215d424c81a704a9329e83b8ca7190d44160d28574a1e71ae48498690a17b42f48794b37876e2cda881c03900e104d609a8032a1fb0cbc1988032a1270ccc87e47fb81a6424a29ac0550ff514be29a852f0d21) (q (ReplayFast.packedGroup 6 0x251a72cc2f305ca3962810c24120330b94112407380e601d27eac4a9088d3eee2568d289f0b07bc0aa4c958d2a1a4c34b8c949ec71a5434b862d19213d2e8b890ab06b6471a7a1c39507f13ce61d9921f07b60acc7a14bd58d2e0ebc5ea4f038c7a0aba77ec0e906913bde35a8f4a9d5f01f41564e9b806e18526f0c0611bc1380e191833e9bc3018c0338efc9bbf0b8c1ab47c587b20b9c3e24dbf8d2e1b449474db18b2e4c8a59ec6e305b503b602580ec92e7134c6df45d3967a174c4b94b978b1a147a5a7c379169d2d6604682ff24512cf60dd8972936b46fc309916493470bc414847d18c260bc43e8480f898a203a4c7c0e100e1263617f82c493134b8c91a497f92ea46249068617243525d64ba91810c1e462a4bac6130c22483a4b9cfc7036a3eea2e9c1b9218d010602085d3012d1e2e3a1878a92c70ea40ec495383c6263a0d5c55d0355251e26484e0927f079483844038b76100a49cc6130df524d620584bd08b524a606280d909c1247e193839e923308040d44915a5da1d8a488c031005e0cdc20a49058be218d430148ef9a62116c006c00d00260f12474c5f11b610d96031806506c923460a28352919b016c1424875871e09e442d834b0dba2d64301485b8d1a180a425d0fd006604c41a648498b2215ca422c6490c5a23a2338c6710c3120ee3aa883a90830e5431f82aa90270dfc81047ff864e34f41d98757269e0e7a3c4c05b22251d3e36e86db027e14fc4d14707894a377a382c6170c22476a37cc2e50f111bae3548eaf24e9073e0fa808b01f64c020e6c1cf0399185603087068b9300e408281b501ce06848c380708b4303dc03482071679166e25e840b08b1153e08281e1034114a60f888128a4711fc07b85d121e913c686287b287c315fc1f0445783861f321f9c3a90d2e2f52194c86703610a1e074807084c72e5c912405f80be266c1f984f1119a088e912859d24b9017e27883f301aa03442df899b00be088c131818503160e0c49f828711dd098e4cd8383017224fc47788d511c6098c3238cee850f4c2c05c806b00d216741318287212e443c79c824d20690a1e035861712c644e485d905b049b039c0cd80390e9d088e1f984f100be266c912881f244e02e406a80d10b7e088c2ce93911f72098c32386a1072624641948cef1251088e1f984f100be489440f87991042070c3d1879101721a844aa855112e64a2409383931272106448a928d243e0bac3c0405f9336489440f92271042070c05c80d501a216fc02f822308ae0932111c05f1336489441081c30172035406885bf044609364bf89548447489440f9227017201ac2ce939104c647648b783b10c8e0a1c1b688e319de235202fc99b244a207c35080d501a216fc035805f0ff614a449f884111de2344131929b215247648b785c905ea13141de8523050e093411145299336489440f922710421e44350806b00d20c7c22b89390832264c12e811b031e082c4228eea88af167422b93908a33097431582ae89e30fcc45684f10236260c34e8eed11fd13c61f988ad09e2260c48f927f10561dc405c89451092266c035806900be15444b28ecb0242049c28c85a10b3e14a41ee905307b6084c174830326324c349aa80711dee262477e4529920a247a28cd325253513c61f988ad1306266c278925d24fd13c605c89451306035406885bf12ea1a742a889650a3214a4278927e8a5313a434586c51042070c6f0897c8a331a7403580690c561b0441087a3038614a4274850d0df221842c1822f0752063c0eb837f03221462294c69d0c561b04278c8210f4613c42ba858112b113c60c884f10a33236c9ba88fe89e30344035806900460dfc0c7822f03510fce1f9870513010fce06a80d10b7e04244cd80d300d60fcc08d81850c2a237c4e388cb09e223ac1b6837307621a3c9c88e0312220f4441b89710a9e1e8c09f85190aea1c3443a8199131913c60c2811b0b36271c2788e030a520d6c959461593363d8c7ea43f393361bac05c83f3128e237a1f9c9c71faa1a9c1c989350c2a0fca294c4eb0d4e01ac034852920e63c0c84b90bb0fd6131430b80e70386340c92b46eb81aa03442df899b00d601a40c7820b0e0a3f5446584f10b37254c4b844f1938e1a9c425806b00be13ac2e3880110061ffc0e18783244e495c94485290a4e4e44023921509e20ec449a859b06da1baa382c99b1ec6237a2cdc5230d4e16742e388010ffe070c913824d24ae4e4420287051829115e97c916e87771e8c3d9910886d34b8c8844109a032166c7c288df13361a6c08490c312e20d7e27592cb0a4d04262cd8f8511be3c2c2a890191f0a237c2cd835f10b6035429080d10b7e042437586b9136a115c1aa806b212e271c465884b133601a44b8836907620eec1de836d0316061488790350426048493d43699c26380c8bb820b02360da40c746eb938e034c06888eb07a6464a084d0191f0a237c2cd89c706be216c465899b0d36430c4b8810911d618561dc92f2821313ac425869b00be0d5435c89b508aa185c30a86eb20e620dc41e81c310321da494481090646171c0938e9aa187166c7c288df12a540662cd8f8511be40627c2c59b13363e1480c86b31ec5406696d89809f0b3e142cd899b0a423f527c2c99b0a423d8e05c89478ab24bc242dc99b126a237c359885a8b37) (ReplayFast.packedGroup 6 0x252c182818d055507ee0fa81f7927a3b020facf9d03ea3e640ff8f8b010607e47c680e7040e3e8c1018f891c5e07ec7d28f9103be130c2929011033a492c7ca871f069223ba0fac1fb1f4a0a4c0fa8f8903ee3e3407381fb1f4a077c06c80c507b21f4410e85c31fa11f460fa8f8903ee3e3407381fd1f16020c1028fa31f220bc403281df0ec23d843bc41f59f220d6c17881fb1f4a20bc0fa8f8d01ce3bc45b687d091df0a647c7482f8e964aec7c8835b03f63e940ef8627092e03a43e8cf8f05323e520fdcf911d5223bc0738f8d03ee3e240fd8fa303f23e647ce835b0c2611a429287d1002620ba477cea91f22077c7ce861308d223bc1788f991d464b1403b4ea9816a3aa47d18f6189863e72754cf9103be08141038f890c4e3e624e2c0eb01d227147c64ea383be080c0ff82071f1238bc7e58fa283eb07dc0fa8ea31f11117e292845e9aeb11f46ba4ea38e663e2a71dc3c512931de40028e3a85273e54005c2a31f2d00260f7806306b6002498c935326b2003c14940098012002c4a44e9b85c20be47c88f9904920d6c74ac29325924a4a741d2c100e11f9607e8fa087cb0f943f24b35966a3e5a6fcc94b1f1d362e2e88fa099c30794173877898074b041484ba585ca0bac7ca92ad1f252dae26685d10b7d168626185a11f452d4e007828a966f0a847cb49c583123b024ddc08520a926ce0ef81e703c63e8c7c484cb0ba214cc2df498985221eec97780011c7525d60c68f968b4312f47cf8fa1011e16824abc4a11f35252e14d8f96928705ec7cb493d854e3e5a49bc617080a1314230492b9b161c3204dc3af01360772491c5d31d0524865c78c2507662f8248dc91b16a60f045d2491b87720edc5a04917a17a442a485c0e7042923ce6018a21024a2bca478d09306e123b62c191048967163c25948e5880a38a246ecebd1d3e185c71148cf80aa1a5434b88ce91a701640a748cf88223f52460c8c10c22184c75148c19c4e183c70a401180221162458c5bd05760372452c3b9166d22765b58bc30766301244bc38706d921662ab85470b6d20c600e80310889197610892968cb7052c32d407f9356224c13a88e900fe18b44d9465b875a16347f1461f827a3f8a2e0c27911d105b6044808d02d911062c5843724090ef64c4880a871f023c04484b485771b4406780cb011e022c88c42b58112023436e82dc80ff01fc7de88ed00da0ad41c6807f11da01b431582af04e2225a15ac0cd018218ac1c782af056209c418d41518d061a3430f407f91da27041cc82bb056a05a406680cb01160f4c03f88f3127a234c1e090e080ff0aec315816902a201b403f86b111e101fe15d862b02d201b406682b1060a0abc12e83bd01960f4c15a80cf0cb601fa1dec8c111ca26ea15dc2b50c5605a401080cf019a032c047808b0d6a3bdc1c28ea922ee1b6c3788659057615dc22089b300ff18bc4e2808f011201fc046808b0c92437c87690f71f8243e417683bd097a038474d4441811624f44958927124619242cb90fa856b18ac0b4806d019a032c1cc83d1056a110435a91770ab224ac317891a888324f447980cd01960f44067815111a623c41e086b3106217044908df912450ad606680cb0c5605a41cc83d100da033c15a8441113a0edc32e815111e21acc41885c1116237e445a465d819a032c315816907320f4435a91770ab2230431788a488830ad43158169073201b406780c10056006432e86b51dee155c47886db0ab2154c0ba8e9502de139474084410fb6252c42c8ce11285197606680cb0c5605a41cc83d1019e023c046815111e21ac435988310cba170415882af060a0974472893712ea233c90b91f10ac22372472c90b11ca0edc90b48f18196030404480290032022c36785570aa61b6c36e90af047a4c4a15ac3990c5605a406680cb07a20ad435a91770ab226ec3178956856b245c030808f011201fc046815111e20ecc8e091bf213e465c7f38469097a102c0f4810701c200dc98282b50c2938761908e1c8fb718ac23487da9d53033406583d0921f12f475448ed91da243a73fce810862481249bce7f0c22183c8ae48ed91da18ac49b921d138139fe8d0861322bd26de3098f78926f26ac476862b138203340608089011a3bdc36e908d0635244e3158f6091db26ac31588ed0be2348444948ed9356243c4768e7f136523b6044808d0c56224c68b8d2104ea0a8433f82dd0dba1b3c06680cb079623b449b8913136e0ecc4da46058d1a1812487c9ab121e224a73fc0cd019e197488b86131cfd243e044808d121d1efe34187be9063023c0458681106215f42bc4e7f819a033c32d9184919f0e6c4798e7f119d461679e860f136546060db821682d302240468893074e05a21fcc3a707f145de312868d06dd44e62e885e4a22f3de43088f32a21f190c77b50f5806200bc19b4e8d84e24302343c58b086e1a1c6c74ded85ba0b7c696cded1d19246601785011a5a24642b950c5827e38625a4c3af014e069c0d28033218a2d2421a50c5861e0c5c2488573168a12d2861c4910b5e15ca078c2dd01e202aa192c5f504da363a08ec325023a0cfa278c3b709e2442285dc6950cee19cc34990ab8c52191284bc6770ce61892592c62d164941c62b7923ea0b703a472650538482092c19e428f84820a3a81ac6a3267e10624a3c4a501e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa0c7ce84691f2201ac148862b0f7e000c1aa86b906e60a547c7828f851e00ec74140039f2e0a0c1cd862b0c4625d47608f9d08d201ac7c483e51f46130c001845e873725d47608f9100d60a447c4900d1f310a0e7c8839b1f4e01fc4ba8ec103ea0bcc1e780dd05063e742628488879f0bcc4ba8ec109760f3c7ce848988d21bea1e7c97505223b021cdc07f03ea068c7d042fba5de1f0409580131c510b1e7d2800b1f2a3e5c1638f91053a03dc7608f8f018e13349f8824105ca27144a542c79f223e940058f951f2e0a9c14e8ec11f1e00ec17282c71f1a1334004847d09ca170c2e88fa31ec2079c0bd8f891de21eb476f8f99010606cc7248f8a858f03ec2668d748017002c7d2429181ce3e340c58f96800711a43e387cb24961c8c808800300e90a0e76080e71f1a27147ca8fa101be036c17d82f71f4e3e447c9861120561dec3e58f9d03f6102c2028f9f1f3612842f0847309bd07ee2348e2883ef0f6410e41a381fa20ba04ccf8d1d8202d405d80bd01323e447ca8f9703463e641f28355258d068e05a80bb02b7189c7c840999f2202640fa87971de20d541ea8f9881330c047c88ef11f3100260178f9d03463e2c00484bb098612f44a48fa28013068c7c589431f122db40808023005207d41cd8fa303ee002404c8fa70f56134c06e8fa11c6a05dc7c6879d1f2902667ce8f910c2e0e6c7d18009091207dc4a18f8916da008c014800d03c60b1c7c6400983ee3e447ce89431f122db404c815b05223e9c30b80091f320bf47c9902b1f421dec3e584c1126e3e7c1418f9a82b707dc7c8839b1f463e744a18f89020202c44e28fa11f2a3de417d82f702b63e9c7c9874b0c2e07ea148c1f71f22250c7c48b6d02020c0417f8f991f2607bc1ad83ce813307dc7c8839b1f46068c7c589431f122db4080856f1f3e021c14884971f4e0c047cc81ef0131125e0d18f8b07363e8c2b78f9f0aba07dc7c88f9d0c2e3992148c1f707363e8c4a18f89020202c44e28fa11f2a3de40ad87451d1e1ec20fbcf9107363e8c7ce81f50a4207dc4e284891f423e5406d85d11ef20bec17b85b91f4e3e4c30b872920d21ec20fbc9431f1214841cd8fa3004600a40fb81e31f1a0a44163cd251f410a4606d898683ef24f44a18f891f220a441aa84971f323e740318b6d26324d540fb8f9103463e2c4a18f8900c62db44dd83c51f2609047108f8f058e0f5c9588f9483ef184c229807703ee3e92148c39b1f460a444cf8fa70f56134c9f88b34892f3e744a18f891f22018c5b6835b05221eac98c935526b22cd430984531f4a125c7548a811f1d2cd65b687bb1f212a0614f8ec0933f3e447ce8b6d0c2e1eec49ec39b1f46068c7c5802f010e3e7c267893c85230e6c7d181a31f1600bc06d8291010e25267cf893d8ade127a148cf9112863e240318b6d26324d641488fa705fe1cd47c942919f3a2db430b82908f63068c7c58f9d0aba15bc3be8f9e8a53133c8384489804600a40fa80df01ba132c7d0439b9f2212247ca8f9d0f623e9c30b852912863e240fa839b133e0d544a445299f3a250c7c4810105ee0be47c98f9906b63a8c29447b189123e544a18f8903e23e742928b6d02020bec71783030f5700b404282c51f25168630b800c891327141cdc9431f1207c47ce852516da00b400686171f4e0e6c042898d1f250e6e4a18f8916da07c47ce852502020c0a006cd31001a11820d1c39b1f3200a42448f950346008c0fa87b101ba3e444a18f9d1f121eac2d08e351d823e3454087968f570e6c7cc84891f2a068c0fa8a8101063e444a18f8903d212247ca89c50f56182c5b687ba873712247ca8f9112863e241ad839a891312247d38023005207d417d87b10fca03723d8c489174a3e9a3d5c4891f4e2e940fa84891f4e3e540d1802900464aac06e439b834627147c88fcb12863e24011802903ea12ec06e8fa101ee38d47608ef11f19068e4e284891f4e3e444a18f8903d23e745b68101005e036c18082ff1f323e4c1ad839b1d2a3f2c0d184bd0aba127c7cf44899f22250c7c481e91f3a2db430b84c50f6212247ca89c51faa0d6c7e08f9889131ec406d8f9d1f22185c4a18f8903d204040fa82f705f23e4c7cc82491d360e6c1ad893d0a421eac7d1877325da3e8424481a28f633e747c8861712863e240fa8fd10f6227144cf8f9512930d6c59a8f988f633e742628f9112863e240f4808300c62db43d892bb1fc63e546fc812b12923b027f1c9431f123e447cb8f9d098a07a45b6808300c61ec495d8617052a4ad47c74fd59f3a13144a18f8903d22db40418f910c2e1eea7e8cf9d098a3e4430b89431f1207a40418b6d06aa1eec4cfcf9d12863e240808023005207d406f80dd1f42132c2648fa3133e3e7a7e5c9431f12020c0f4810116da49ea7e0c2f905fa3e547c989c513753de64a18f89004600a45078f9906b63e42754c071000a0a2a751d2c90e513a563a9935904920d6c1454df9938a185c98b8df89c5f008c01481f501be03745d2c4cd1f412db67c882eb1f260b8401682c4966f0bcc7d381f5099a2e924a5c22506934bbc38c8348927b0bcc29286171d2923be262861708b520be17d93728fa31dec97787cb0e32116c003807485270a94311415986b605644d141fba5761ca20facfa103f63e540fa8b371d8107ee0fa8ec103f6) (ReplayFast.packedGroup 6 0xfb46ed8b16835b2cc46648649165a1adc5808dc9162e13ec2c08db11a1e369c6f28b2f0dce1ba40c88bcf0d8220843d181b3035a2c9c34a85f10d220c741cf8ade9b6333243248b2d0b2236c26e4c30f163e165c6d34db19b4224f459786a9159e27145934da7861e2c7c6878b2f0d3a1e7c2a28af89a1f343c664c547165e2c0434e8da1061e2c7c664881f244e36c43768b1715be0f049238ace99fb33f42a18af89b4b2c3c350830f20622c7a6d0c59116621a7449e4bcf979e3f92664ced71db62be45e78b2c927b0c3c3598b1f127a2cbc92e9224927b24f42ac8af8927b0c3c3598b1f16621e7c5978b37127a2e667b4883c927b1484598830f127a2c7a59bc30f163e0e5c59b883d209a2cb480a8635164d0ef610883bc8d672c3c598830f163e2c9c3598b2f173218ac6d28b2d0c6e3b325ccc6b3165e2cc45cc8b2d07ca36925ccc6b725a51ace59886b3165a396c41e8b378ed20c3c2e28b1e8d671acc59ac63525a515be29d8b08861f0c3c5cc449b8c8215ba187cb31169e2cdc2c8883307622b7c1db8af10dea332411a8099075208d42c48b37118a2cd45398b010da20c3c053849b02ee07626c5c4ed10e615946c0c11b20bd35d62f88d8e9a9319249164d2f886232de3208d2e966f32dc59b4d318c821ee265bcb2714e607d45968b310de22cbc37a8af1196e3b4a67ec62f19f9343e3248cfd9f9e2cb2664c1ad166b2c9c34a8a73166a493a5a7cb4f07c9301634a922e966f2cdc2a08b0e966f30142ab8b37165d30165808557165e2fc67f283e5179f3b545934b37980a2cdc5788ed1159e2cc45f8922d1056197c3b8907a966f2cc43538b350aaa155c57c8b2f1dae207c913839316621a9c5e783fd07621bbc2d18b170da22cda602cb01166a23144648c0515e208ec1bf85e719920ff45e74cc987920f1c26b4c0596621a9c2ab8b2f17e2207c913882b0ee2301465bc3b715bd30165988f230dd92fc659886a70aaa3b5c57c4bcf835a2cda5d2c1ff25ad2e662ab8b2e96db2cb45a7cb2703ea29ca59bcb27048a29ca0f6c4cd03d92cd62c38b00835b279c36881ad15be066458b4a81874e0c4c79749c58c6a48720dec125037926ee3248cea93671604249842b096d268e040806101c24cea4cfc4cd09c91dce3b98989a666025a4c3cc05024a288a4bac08526c520ee36892e08c3719246d1883b0c35255e1908340929718fc90e4237846e243a4a4c3271031250e29f8c9a8dd71bac41b883f0f221e8c3b881b1221220348a2493d961e2bc456f8937876e4e42487c3190801238e23e84dc905f13ac3508e968fcb078c10b47c58d2a36ac89f47b9886218223d8c1a9035e08042b947af87660f045f847ad88ce1e723d5c1d900a2075a3ceccfd0b351e5e043890e89fb0304065823c8223044427e474ba4b617cc78e47299aba09fc30346f980a202aa1cdc27f0dc60e6c32acdc906a1189e85e8b988c0b165c73d85648b9b19542e645b98b6223b22d0c38d218115be9288fb31aba109c8144529883249bc774451d875643f41a844dfa4a6190430244c18872113224bc3a51b4112261d781d686f70cb41bd90dc88bf1a74662869d0d3e332434d863925a511761d58da6885b0eac1388b4e87fb1bd41d48d8087cb18b459643cf81fa17921e1c125252a14421cdc42d087a147487842ff8d3248e217dd37907a10b1e1d68d4885232f3c0e9428fa112063a141c2070b7d09f613e814d06a10896346867f06dd07d613a88e883db0c04722419d89523f220c3c1bb0f89056e081835b03d902f61ad819b2592268a04cc3a907f900360ff8cb6801701548894009895239f2001cf910012000c0618b371f4100260048f9d12863e240018975098a130c71a8fa701323e8a004cf910006037c0068f9500160f5c1e1800301be25d476081970012000405e400b8016000c06381f507a1002600189431f12078c00440bd801a3e544a18f890006037c4ba8ec100c21de498c92bf033a1c649ac800500ee08942298f9c801b1f94001400b92863e2400180df12ea3b047cc81ef02b5002671a8f8c800f175429440039f3a000c05d89430015000e7c88fa1001a25d4760800305ca001c4e286fb08c626cc7c681751f1207c43988fa2800f3e447d0800d00060b944ba8ec1138a00240fa800b000e14840b383551311003630b80bc800f002c035800d097a130c7cf80071f4500367d080031f220b944e2800d0b4202f630982c71f4d001e7d084cb12ea3b040fa9303000e118c2338d8b12ae137a003cfa100063e4417289751d8227144078fa7058e0bfc3098f9320561dec97787cb0e321174003828680173e840018f9105ca25d476089c51f123e5c005860b017a3e9c163848909863e8c0c58098817b25d476080031f223e247d082e5138a203c26285a108c6149489c8fa28017000c7c882e512ea3b044e2806100163e9c30b84c5136238ea005cf891f42000c7c882e512ea3b0416384cd0c2611a44d886f90f721ebc7cf8fa3013217640c38f9320564bbc38c8d0f1f3611cc25084de80073e540058f910006184c7ce400392ea3b04141806b1f120a447c88f9d08d2000c14788e306b63e647cb82951f1e090401d80710e321f0497782fb044a3e9c05e83e508be3e8a147c9751d823e742348f9105220d541478f8f052a3e5a001c9751d82)) (q (ReplayFast.packedGroup 6 0x3b9c58146a9863a409c63a8c69176e28bc5fd8211236d112637183af0a7e13ec224802f0be6242c567863f1b9d11261d785a70b5a164446f86e312420c5c35d84fb24021124849838506e5112637183af1242169c18b86bb09f6006c1408acf08921a341b9903d0d9a10ec30446279e8e28422d3c3170d760ebc3718de5198e48f21decf1115bd0eee58e89e504222bb218bc53f075e0eac1d38a09130e0eec18b83b3076e27f444e81251d96189c1e1841d1d4a246a18bc541077a261c1d383ab075e14fc50483170b4e1bac5b286a90a8e3232375c3af0a7e261c1de83170b4e0e9c1d58a09042227c42a386a91479169e6478211147d0c5e1de83bb130e0e9c1d583af0a7e28242ae85210b4e151c18b812504223b2c66e4317864229b44fe8ecb0e2a488c40683168b4f0ef41dd8987074e0eac1d7853f141213ec2ae85210dc6169c108877f0e1a06442ba85910dd6151c94d89fa8eff0ebc4c387a50fbe1dfc2a3927f13f51dfe3d187b30ede20fc7918ee88b4f0c842ae85210f6e1bac2c881e71bca064442187a50ede49943bf883f067e365c77484c70b4d1ede4f981251d96151c5c343bd874e0eac1d7853f14120eec190898709f6157429086e307ba1ecc3db87910f461da419f870d032245542ba85910b8e0ef40928a5b0dd627ca1decc8f0dd62d921ddc987074e0eac1d7853f14120eec56989d70a822b2c1088547060e2b421ddc987074e0eac1d7853f14120ecc1dd8e370d5227ac108854116450eee1d583bb0a8e2cca1ddc987074e0eac1d7853f14120c9c37185470a822c844f48211077a16446f28191077645124c3c3a70756261c505854715e5282e1d583a7130e2b1457a83af0a7e2824354c6a907821b8c94d86c50b2220846f287a3241127be90c81bc930f0e9c1d583af0a7e28241908547130e30b45ab88f3217a27bc2c88b3693df0e9c29f83af075623cc5ab83210dc637940c8926d123d261e1d383ab075e14fc50486e309f6261c4f78f471699261e35186c51dda208440f89870f46489c1e0937515e249d2504ca09173a2b544ff81250a8e3b2c5d44a098a82282457189d915b62b0c1dc82111c6e151c5704a098a8e2d1c5048ecb17b2282c5f54b4796922ce2505cb47063e1aa4761899314152d1e59c8ecb168d2d265e18bc114063c245dd480b941206b2375c3b3064e1bac4054a09941204945df4b37a50649d2598cbbd10ee281a597cbdd18424e7c6734b2d9aca0db258fc30d062a22c258bc2e30f012c3e0da9108909f10741e14341909e0d02584c3b725352c062e5927125d124862998cc71bc9246e48d892095f3297c0d68ce51e8e324a578c1911b092b7e1db870c931b2b745de8a071e8e2f7a310c6830cf61a24347928084af1a3434186890d1e095c4c68620959f1ec42bc4115822a06ba4f3c6a30d3a2dd24c7c133028600ca325c1e10c9507b607d81ec89bf09e426f45c983c2172249ec20716d524663538f6e9217124c48c48ed874e3d0a472c1e312152326074807684ab00b412a48c78d1644c2462c0fd133d09f61d5827c9187162c83a48758afa430a3e6c38d1d191ef67b18c948e0f00dc4c746b389921c1a2a7c1b50a9d180635f86b283fb07f4300476d8c7e21d23a3c67d0d0a18940bf473f81e63eea388c4fb19d91c061d3920a84ab006c12a46e98dae4452373c6d122491ace34e87008cd715c47944665986a30fc2ce8c3c8b4f169c0aa464b81c646022d5d2ff26b22d4c60a444380aa1044254844287cb07fc718435787c60fac372432b88ca2392187c6810ed90c1e884938524fd06b65b6800f835a2bc41878b1f0dd2082c195820d060e084c0074307835a2bc43598b2f0dce49a44138711060e1934332432b861e2c7c0d68af10d662cbc1f28b090dce1ba4580821113ce49a44148769104e1d5434f864b0b8a29cc26183af014e18643358d5a825313ac6ad400f9186231c1ab87470d660c3c1f2800f0ab61b9c3598b2f061e2c7c0d68af107ca2c249348af914e620a43b485cb0422279c1d788210d3e1e7c2c88521103e489c0e18b011c32029c08d8d5b10e613a46cf85ab202e2b3a007c8c3118e4edc97693190e7e1acc59786e7061e2c7c0d68af107ca2c24934882103861e8c2a28b0f1b4a4a2492b8593008e1ba4108854f02522b7c007832b12ea0e8a374c30f163e1acc59786e7263e49a21bac21106e91b9e3598b4f165d0f963598b2f0dce0f947f28fd3164d1b9e373853f161d1b9e58086b3165e1a8436088290ed21b9c4f386b3165e1b044148769061e2c7c2e58a7304164312373c30f163e06b48358af08d672c9c5398b31061e2c7c0fa8b2d0d4a151c587859d127915be2ce92f2835b0c3c58f81ad161e2cc42ce856f165e2c045f88fac8adf06b45878b31061e2c7c2ce8b368a8717b43de41ad9602150c5978bf103590c5e41087a3123d06b65398543165e36840d689e707522c0459887f31042070c3f788290ed215bc58b84fb11da4404249858f0aea49cc46288c9014e0c5c6238b488adf1a742c7830f163e165c2e3879f04162be46c5856e84670ea418c82330801150e2a18cfd0de61a4c0d689e71602163c1d48521061e2c7c57c853d16121b9c20e8b270dca16a43688b2d16622c5c35285970d651b9e37986930b1e0ea437387cd08e200846f446e78386) (q (ReplayFast.packedGroup 6 0xbb43f8875f0ed615940de89570b2a1664107824312e906fe2a38541062e0eac1d78115074e06fc4f48af3164208447348ae113d22c640cc87ef24ee14fc58541bf8756150408a831716322c842cb8b328343080496b41958f4a1f84439415795be33e466e411f8a7e323208ac195023e055c08a81b10ed620ac31986c6832b14fc08f811502ae06840d887950eba065418b83af038219740df41c1822a047c1d78ecb147506fe76581b10f221ecc51a85a7191106861d3811f022a14fc7658c00832b047c0ab8321022a150418b83af074e06540df8bed18162864492853b03322ffc27681a116a206c4421878f0f2a1fc49a7875d0ece34e42b2839f0382143c25f81f3077e038c68541a1874e15040ab89271336047c08a81a118321a7c190862d252106fe08f81570642045418b81bf04be0664127425f823e04540ab81b10f2a1d9c0ca8541062e0ebc5138a4d0a7628dc276850f083a32da0dfc11f022a055c0d8878f269e15041d78adf04be06fc52d425f823e04540ab8321062e093e22f8992842705841c18370837f047c08a815703621e3c9a78adf0f2a1d740ca854103820244620811f022a055c0d8878f269e0c8456f87f1062e0ebc29d877f0dc610c43a584b70c56121c3339290832b047c0ab81150a820c5c1d783a7182e295c65d819903621e3c9a78adf19a9055e2a08bd7032a14fc08a811f075e3b2c0ab8a02832b14fc08f8115074e1aa20abc211263e1b14334833f262a1e52096d31f0d8d048e4528bae823f0eac0d641158a7e150418b83ab075e06541d3824f0dc6045403f88b7116a22ac4288199057104561098161075606542a28317075e093c08f8521074e0e0c08a81230416062412f826505aa06648378f07037e040c0ab80390eb61d1492587e10e7a1c7c096807508d60fb216acaf70c622c4c0fa8b1484cb1b1c4108759037e06641b28ae8837f41bc78381bf0206055c01c80e10ff1097e0ca83ab0a820c5c1d7824f074e276c4f189e10a8627aa091c3af062e084c1c1811502c206541d585451a9e14fc08f811b0a42063c03c812304be277c4ee89e10c66279436382751042070c1f6841d0f8a181a12fc5d3036a0b3c16a906f21b6433c0818157008a090c12f4123842605841c183af062e04541d5853f032a093c08f852120fa431c08181570e8a1cdc1b683b1073a06642e98b0705aa048c13290fe873b06541d583a7075e276c4ee86331a95045608a92d703fe36221b2c30716350ae636388210eb2070c3f783ed1a723a9c20e848715ea2c1469e8091096d084e0ca811f07560ebc4eb853f158e0c5c56483a70a822b145658211049e0664276860515a5065629f83a7032a30041d383af032a049450f420d876e24820cac5450329068631b86e10dae45fc75a85f121dd06561278321062e0ebc29f82b906ca04940908449076e0c1c584927f0b3e0ef42a1820d042620844158083034221943d18771032a0e746ef939e913b164485f47c5913a3572313c5f10c0d0d9615c853f049e0c5c1d78365146a28fc2a1c59716110d9615c83170a7e093c10883071912093c15c8211060e0c5c1d7853f075606641b2863313dd0d9610883210d8e3b14410882b04ba1d643d187711a7a0e8c1ef80910c4d0ae629f824f0a820c5c1d782b906ca31fc0cc8a3686cb15041d78361824a296215cc541075e093c1de82b9024a296a15cc24f0a8214fc1de8c8e849f14fc1d583af1015047e1b08507074e0eac1d7811f049e15041b2812505722b6a1b2c507062e0ebc35f83ab140a276481984ed1e5610747bd825d131a17a43034361875e047c1b0853f14050d861d383ab075e047c12785410a7e2eec15cc2111e0a1f12127c9ff15aa049429f8b9c823f1a8c18b83ab074e0c9c15c8361049e118c3628821103e070c3cc89f106ca047c092812315d2227c5768ae709da0fb476a89490812150c577424f874e0eac2a082b906c20c5c19386a30d8a208440f88290f46070c3cc876906ca27c408f812502462bac574889f15ca066427683ed0f3e247c1d18949081216542cc85cb077e093c10792de93e30ebc1d38a1e86c30e9c15c853f18010ae619386a30a420ecc9118e370e2a208440f92670f461e643a2921f06c24cac1758249057127be6198a2b15f6210c61f49ed81120b624c3c30107a124861ee93850fe516d61d393a50b69189e159862691bf00bc00f814e913b1a3434581630231210e0cc812513dd1bae06690930dd5203656189ed024a2ce23e2cae3141a04945e147b784ce09cc019421d81d60c2c3c5821c8dd71aec1b946a99d962e72313c30505b116d66b282d88b67039c80645ad8766247a0acc1ef02b1169e1089108862f151418b444994d63d1c64e431788921b8c1d789210b4e16d42d985ad062e1aec27d9201074e0e0c3fd8373163e31ac1d387fb075e1b8c4859093165a029413982d888930c5c1c1853f0b4e112437183af124216d42c883170d7613ec90083ab074e1fec1b9868d18560ccc19a8ea10d52107420888d30f12444c3e28603009e18ac0c7820b0dd6189c5db8a2f0786314a313c6270f6e2ec47a38a008c4f189c5f947b7860e1dfe5188f4718a91aa634685a70b5a16441d7831709f61b8c90083ab074e1b8436b86dd0c0e097440a82812126496c4d9862b0d521bae5738ad7160a) (ReplayFast.packedGroup 6 0x63c2ad820b045e02e44a08857056218ac3ad88d50d461b0427388210b221e4410f8d9310ee22823adc00f00d636343ad83b1259e25523d2cf0b001e01a43ca80b91282215c15487a504ba391c45047b3801e01ac034823b031d1e9600786f5074a3a423cac6f507524ca23bfd29b12a91abe05c800f02364c6c105822f1f6a4bd42c88d4f043e364a2dec0d501a216f43ad421f80d643aa10cc06b0cf619cc1b940b1843e02c410c469b88ce44da1e5c00f00d20c4c1e5457f8afe36da217c42f172d0f7e4a686390c82253a131d1ff22f6184c8fa400f84c60e0c4a8800f0aa225b21acc62d1349003e034800f06b20c141ef82ad0c820c14446895d0a330ebc6eb43df84c60e3412e83df10f209d445c43df8a323cac1ef451984c60e6428c8641135914661ac826307320c1444a8eaf04ea26b21cfc54500bd0d66131838d001e098c1cc818503160d644b08e1911290d661318519001e15544cd84eb00d24894410882903861da4285841d06b21214151839f0b890d66131899b244a20843c8818b030a0f7c35780d5018601ac00b802508fa138c8188e1906b23abc84e825d050a106476a862d117d146600782630a8a06140c588891c322562007c00f125a14641ef922310561dc42aa899b1eda21ba1cfc06b0b220e7c84d400f84c60e3418283df0a3201a400782ad04ba3cac0d6400f8c7a19040078f4710d1003e00788be8a33098c1cc85188c8702c4038451984c60e343bf88ca87bf098c1ef85590aa2061447588d90a32214c46b8e1910f514661318f47071a22621efc18b04c50f2e13882a884c70f2c49686430f4a266c34d826312ca1a8491288290ed20f7c42f82110fba49f21efc06b00d20f7c0c7813d00bd0f7e4b2922510561dc410583df114e206c46c87ed11f50f7e4b2922510561dc4034833907be0424182851911b2421c79542638a8a098a34dc55104c5190e1e582630c8615444b843cb84c6155449686430d361e5446587b304c6034c068806b00d2266c3da881b027a063c10585450796260484f91bf07ba149493c47b58c86266c496869b0f66098c035806924764d6c2a2818f07ba260408d87b48f6701ac1d8836d11d60ee44e3469b8d36266c3d2c55504c51a6e496879504c601ac034869b041608442a2818f0f66046c6d7469b80d61e941b683b10b861e54131892d0a8a1f1440d92d10d361f747da47c59aa622b23d2c92d04c61e943e285450d52236c362882b0ee223fc3f6c3b307b91f76496806b00d248ec83e911f220e3c4c8308eea8f8b1e94496879504c6082c10885450f6701ac03488ad10c204f40c747a580d601a491284eb1042070c286811b25fa4c7c912451980d601a41b6837307620c743c985191a951e56131877f8a8a0ce42aa805e8eb701ac1878d9c84c7190c496875b2636098c0a2931b02363c2c67f877f1336358409e906b1a251dfe67f8f0b2636046c05c85411b5e2512131c75b2636046c3218f0b1a9e098c7658cfe84c724b43ad86431e1615344cd931b017201ac09f853f1a262514108826320fa149488f476782960eb45cb868f06991d6e3fd820b0c863c2c05c892d11aa02e478688f48e7b18ac9b246438c864bac05c93068c871cf431f86430e9702e44a646438c861cf62ac80d301a20f4c49680b911aa25544a683b921621cf44da894e8e7b01ac7a5473b8cce1534382c53f00bd199e1c9882d092e3ef41b883310cce223483346a98d421a8c46d4667905a1a3c4618c6a846f0e4c11b46379efe400c909463185fa1882302c38b06e1167e21b858b0e75084e19a82128b33293452185a314b516567f981bb224d159636c86e10801150e95081d286834ba4092834085df150c8da82ef2329150e17182e92341108e3a28739084514f635089e68a77488428f45038da21a44280c5030a01122611885890911140628080328a2b07e411e450f8a2a4912278c71311a6181a22fc5571432151c50a8553142613c450e845f1afe288a22fc41d08bd13c62ab8a190a8e285451184879ed220f4826445f8b52286a224c63f1ded08e62588d2881ff01ec11c80fe877b153c8c382b8873f46e429291b083d30e7c0f481e303de43221cfc39f03c207ac83f439f927e41b21cec0710e0e00e4001437187563afa1b2c0e900c20ba426292be86bb031406c84e4862f3edc66a42ed8b2e164c61d42d58d2e299a163d1eb0e0a45c215cc03901ce065a107c467041d099666390e884bf03f4272424f937633c2107c9c9007a01ca0e0c68f09ee13e483382c6837f1fb46d141bd814e3c720cad25708ae11b20abc3af14d1047e19a80be822b04542a383af14d2150408a83170a8e06540df81bd17b2047c65f8199024a49243c78795269e1d740ab41bd837a04542a38317199506f60ca821106ba06f40df812510e506f60ca8211022a0c5c2a3853f190e2f040cc81150a8e06545e081bf09e2327a0cac1bf022a150418b83af074e1b8c0ca8ba31816286460e81990a7a2ffc924812509da1e3c3ca87f10eba1d9c69c8d470a1e121c048841d096e2fd20cac317074e06546068195062e0e9c1d78115182614f45fe8ba1142e06fc4278ea4832b0e9c08a8c29032a0e9c29e8c00832b06fc08a83af07560e9c0ca85471752066451041958a8e13b42838ba9144224cc479819510e61c346a187dd0fce)))) (q (q (ReplayFast.packedGroup 6 0xe9c18987de86eb0dd427c88a5196e1cfc68b48a5912a154427c437589f222942a484f9114e34bc3318cd118420dd452f48a7914e229627c88a51a5e2252453c4f918d610cc65b48a589f231ac2398cb6912b1afc57c485f9e2a0c5a1dec56107790eb66498f4714bd051e345885f09bd017e0a3827704d2017a0a3c3ad17560d4c0a3839e80bf0eb402f839f069913e6319862d112a31220a7c4f9029d168613c85a0914309e446847db8fb626647b9489f9eb211a48eb4899998a164c65848959f7e07d43198a8e87ab4abc1ea4867824a219a446d24b02a922261d78d569107179c92086e304720b7243ac0c90635089643a862d18de220c3168225110f34bc55e48838c5a18cc624487b8b121bd493148798a0215ca43ac913044921be3168abc90d317cc2fa813890cb031c06d84e290c332944cf485f826e2e5a42bc4df24b50f261bf83c910a7057c1b648518856496a144c60908560a22427c59319ad167e03f862b235e10dc2cf925b0bea1c12425c0c901b208f22bec57d0dc9210e1d48fa8862f0c5c65d482d818a415a273c697026a139a40dcdc3106d200e20e9256829b045416e4139829a04e23fdc5450b991fe608681ae827304e401947f1866a46ea3ebce1918d512562d7857310ea1f5c24a8f348bef04dc01945ef9656088c5864409808a489441081c30d4213ac09092571032102412385ee844b1c3c3198c450bee0e0c3158f4f19de089495789868bef18cc622862b06fa01f49ce82b08223044409885f68fbf0e4c3d747dda4d606b23e9c6650b2e168c61b47c5875e1ede053858f03b11ed60da937481331bd411a80988f67049494847af8dea3a423d4c58705fd048e0918b4b02461ebc5cd412382460ecc4528b5e8f4b0e4c1fc4667828a199a3cac30d062a03723a5c25d0e951e2620c926b04ba1dfe08d874a8eb70ca41b9474b9c323d3428c473b83120aa2061c3af01851ca614f828e8a7707fc7fd449b8632126a007c00f0a75140e00785028a03003c28041c1801e0702388c00f0f6d1c16007898e8dd7003c37541ed801e07b21f2c00f07c90e6e007839a8a3b003c28e46af801e1ca2088c00f02210d1e00783468bef003c2fb46a9801e4c0a005c00f0015175e00787888347003c0d145bd801e23c2273c00f21e5137e0078d5c89af003c458449b801e1f4a213c00f16b1073e00781ce8843003c42543e9801e126a1f1c00f0e210f7e0079112873f003c87e4359801e135a194c00f21250a260078d72850b003c213409d801e0272137c00f1a4908ee00789f6843f003c5074177801e05da10cc00f1689053e007826e81bb003c06e4033801e00ca09ac00f24410426092832881ab2f942bb40d3827a3862068c3a706260dc40c084008187029c16e40b9874e1002035c00f210101a61c9821a80bf003c0a38134804b00b48b1400f801e155c2a3802500bd009e233917c804b003c2ac874b0eda003a011c4050841005e20287ce801f01ac012801701a2003c1898299004602e410f88868047034400b8299001e0c4c0358025004618ac01388210386003c034811b0173125c02f406b802e18ac011802509ce009c06887b3023615542a68cff1042070c007831300d34a2444440278fe61b043508982804b1514068800f01720c4c4414017802e008e068800f0626225200bc01700461514007838b0aa201a41578279004a046c01392c3018601ac41040c38d521b12013c279004e01ac41087f324d226e2035c1c312d64a244be402784f20d62012c00f071601a4157855513360e94035818f069a082c3df85cb04f2200c3ef8edb1349008e0078017071602e403483df055d005e0078025073e139c00b86f50f6608ec805924107fa16441d880d2802f1c141cf84e701a2003c013806b00d2008c00b855b01863dd410c85bd07d20f8c1f5818f25c2053a069c0b90efd030e67f80c31d9604244cd88a111321a8c14440c39336139c06a80d30cb2188c5c986ae804b00941cf80c2804b0344007802700d2005c01283a9073e139c26f8313055e1ea414244df81a2035412f439f8aaa0e7a068c0d1001e01a43d240d181a211f426f84e70bae030e76c84e701aa030c0358069031e402c27245d7801e0354061879509c9137e06884df001e0e941c486f50802009c34c85d689bf034426f847d25790f2e13f82de81a31cec06883cb08ee137e007806907120ac21e5c73b01a2003c1c583cb09be223239dc0d1001e1cec1c980691f020ac239dc73b01a21d6c007806b00d21ed41be8d8d05620ec431586410c7a26bc6a489a48f6b1ed4034891d055a09d447047b5801e1ed41be88e68f6b01a400b802505620aa432082848eb71d6c39d47a587260ac23adc6a30d8a20843c8831f067a097400780690e7b0e4c154473b935a03440348641090a10c44b040d181a21534007839301a214fc39e80d100be003c24b82790e751cf6785873d0172046c03482b1055218ac12e875b11aa488c41087911de60f7c6a7473d81a2087e0a2805e81a33c2c273821f0236034405c80691282251415886a10e7a4a221efc2791299034678584e7043e0f7c06980d106f6003c0c083d504350a2603586330f3e3a5c2c8828887bf139c0078023002e053c117821b076202e4034895505623b4c1ef44e78726003a10fcf0b001e01ac03487a51336) (ReplayFast.packedGroup 6 0x4b609880d313f204b40d6854d1e8e2da20a7cadf161e06c2096c131170a2d5406989f90422052c09640d38262053c13f830901a629f2184c131029e15345b4827f046206b453e8f491c3109fe0988b62829f04c453e870f0262053c5b98b63022a22e40988b63170a053c5b9853f16d22d540a581ad0d8e3bd4765882b0cde046c3b8874b1d89053e0988b8502961a843608b630e1e29f41d780a7029e04a45b4427d871a0752099c4410d0e363c099814309bd07561d58351104a09fc0ea834b02820d320a7c4370b1604fc852884722a215fc7ee413182620f6c1e2827d073e0f9c184814f0d46052c361882b0ee220840e187a313a62a7454383b30b5a0f740c88199036a2ab49449155154d0f9e0988a94878b04c4184839f15661a8c0a586c310561dc4543851d13a5053e220814e873f04c4545414f828a053a184c27d0b420f6a13ec131035a052c54583c5150d04c6351814b08ba0c241d583db04fe09f41a8811b02620504357841d073e1b0c410882b0f46070c3b88f390a222efa1cfc27d029630049b2839e87b71a8c219430988ba0f9c351814b035a0c7c3c487b309121b0c948881f1056489c3b88309024a3274774865f20f50f1635186c310561dc441087a3206a0c7c94880450766487c58b83da861321c4351814b0d8620ac3b8881f0f32489c4108791063e29ac80b83b91dd241ec6cb925907ba1944327830903c6414c1e2448988ba06b41f387890f660c7c351814b0912287a3d9c31f0d46052c94888b11e551e260d6831f07ce1a8c0a58c2125221e2452f812519251e2652f854d0d46052c36188290ed241ac66844898f66300222ec6a302962fe4361882110561e8c3b88489075631ac13f845c89130f9c3c486a302961b0c4108791091206b23c4c54d17f20f9c351814b0d8620a43b48a2d20d6319a244ca2d10ee31421f3c6a302960ebc3f686c3104220ac3c887a30ee21f741f3858f014e1e240ed81ad03220d442d68bdc87cf0f9c3f686a302961b0c41087910fba12243d181910b5a2ed21f3c7ed0d46052c361882110561dc40e187a3075e1afc45b8c6b07ce06b481a825d08bb3ce45da43e78a7e31441d7827f07ce117463147dd823604f43ee48b78fda1a8c0a586c3103e489c6338c731f72316a3f6c6a3029622dc0a588c30a7e300460d86a30d822fe41d780a71ab6308427687ed1821230e351814b1812230c60d88b784622fe406988b71c31230e49883af0d46052c3608bf90b1e029c0948c01027e308445fc687086e0c94140800e917304f41a847ed822a163c3688d570cab1afc37b451d84221fb21a8c27f06a214743469024873f046c0a0839e8a3b09fc41283510a3a1a346d5445d90e60fb408d841d0ca90f9e13f8115027a0d4434486950b060f9a069c23101a509f60a2827c889b0cc41978607085610ec019443d946628e42298a24873f04c4288841d0d5d0e6e21b857e829f10dc43484f7029e113213ec39b104a09fc13e845d22a210f41cf434d88560e7a09cc13906990f8627a907707c122de0d6811b12f122d613686069163097408d868682931a1c6c78137829204dc26f48ad908e0f7c86b48ab88ce3d723dcc64104f21ee22fbc58d0c0e4a2c80285f3029217da434cd8f088221a4343427d875648dc35786070d1a09f209cc68f02710a16320828484af19ec12b4667874a199a287c4130a1d22962c0890a91431bcc4764255805e0952374c6d50dd121462f9885089ef13dc461415b80ca056a3cbc0670f2d221e23489388f5b00f43d6480f81d63382401c2f3101d0e6e412839a8d5f209435746678712228433346318386200a1b3c3a3110e05f61c68df106e209c418983670c620aa40be821a910f0e8c21681f50e1f10cc34e86a3171d10ce0a586c110561dc440f92270865170604f8c4289f30b7c24b82dc8983030c28c8497861a0b12219cb2f0cbe246c3768ce6885f0c34155440980b2111a1d1c5c1156d0dd613b805906a504e6197813909820e7a035c38d073e01aa147c6f71b7d03be147858f01dd070603682ae829713e4315862d110e052c1128b8a829722940a5837508121a8c362882918d62adc5938cd10ed2172c1d780a7200e36b20a5c43300fe13e41d1814b114a07042178c6a88671c3c20488a50865102627c854907450a3e1d48393045e0a3a1d1c3a3114a324c452862d09f22c9c4d489a7063e3cac6d684090a8a32ba1d1c4970e1e22941d14497914a125a387c70f114b18b427c862b110d03be11783a9234a063c0568113046e1b6c0774887910e3b549ae82751529221e4438c6e90df0c4c54a406b884200b403543e9956e09c418982ac850b09e4142838d069e04c41f442858d1a0cbc198828520a1125e27c8c6b09b2125a1d1c4f90746125a219c4f90866125e03e838d00fe18ac6358ab7075637c41b8832f02822f34210443389f20e8c1ba43ad84ee050424b43a3871a1a6403f862b18d62adc1d582711be20dc4347868d065e0cc412b814100660b7421286b308350dd61d6862d06ea13e41d188a5086631ba1d1c8a509f23f4c1d64327864e0e8a1d6c1ad0c5a22ac43784f91daa0eb2437c62d10de31ba455cc991e8e2992437cc6b097307d454a4433886618ac2c584b9090a34bc98e4375915613e44568ed506ea21ba456c375152922ae1ba8ab6914f)) (q (ReplayFast.packedGroup 6 0xebc0a382b50672181c2c1800b026206440a586a30d8620843d18a8105660c9c5da400b952a0cb412a80d3075e051c15a83390c06190454a832d04aa034c1d78147056a0ce430386950b0600c4817870100160cdc05081bd0a0215cc35f81f50a621af2176c32d0b121a54198834d01a61274927803505da0d3e18980ae869b0cc419683af0d2a09e40694331865a0cc406943398bea137c0508700866308d41d4869510f609e4342849d0c0e00d437492a71cf90cbe0928855150a1b02196c12d152a3754189840f0e790c967698a6486033c7c43b421d85ce0f6410e42ff88ee156a020c24100810b760bd856a84f31bd41d241bd89be140a00ac40b002a1df2029c39b00a505ae2c781bc806305ac018842d067105f61ac924282d700c4216816b15720e341a6816b82fa05ac216812c82d70d9c55b827907ea0de416e86070cfe05aa16ecab704f22a5443483f506f236541bd841d0236089430086c11042070c219428582de0db213bc4150a2d09c65d2836c82d70cb41b992e502d5095e77f90990ae905ae196836f02fa36549d2837302d60aa20eac6a10d3e32b20b6c62d1711051634d912e827b16e406e4031871a00c2078ca4508a62972018c17d00620eac078855907a904e623c82ae81e304e42ab80f0827300c41d5833100621b8c09c8e81027a0d3c346844d02d905064258ec6827b04f40a2814102db00c41d58ab682a33c9c25b41418eda156a09ec54701e104e601883ab075a03c60be803107560f52035c167031d00c6078876d028200c403580f10d1238ca078c0f102fe01ac0be80d3079a0e22078c06b12d21efc078806b0062162409e90c104621ca2078c5410061017e06d8f1a806301ac018805f0c3e163c0b64031806201ac07881510272214455b413981e201ac018815102721ee455b413980d603c4018815102720ce40ea42099ca632720a8c271098104e609c820900d605444b4420982fa01ac09c80f10c761bdc1e68209082200d491842098ece18f431d801f005e00ac244855a83bb1844307917483ab1684322416d82da221209cc0f100d607543b6817f0c761ac409c820906ea077403580f103aa05fc31d86b104120dd42fc876d005e109443088ad156d08260bf858f240a419402f41dd8ab211120eac17d079a075401a806b01e21bdc91841d581e201ac0be808f00be034c0bf81d50c761ac483241d582fa0f3448b86f724621a243a383ff053e2eaa091c0ed03120772078c06b0f9a1684549406b884201ac13b827103aa03c46f8832f0d061a243478497060101ae2108df10946048c0bf827718d605b40358371065e09c42ab82850ff217042ac868902fa0f342a38181030605bc42c82af04121b2c17f891b093e246c0bf868d0d1e0f3412b8411095612c426a8dec84af0c941f4412384ee108463583711be20cbc13884a30aae0a140be85590c76151c12b818310b20b74048815110c2048c1e691f710be2e3c5318c2517c2335466281990ffd048e0e58122894705f40968ce481e303c416b427784ee392a24fc037061247f2210c339093d0a1614288a50052108224fcabf07eb05f40964317862e33a21eac12d157d0eb63b68a92874b1b442be43a3825a0e2648b824f23910d4e06d8874857733642ce8cb8850b22942c082bb006505f60be80571f7a0a1455b43178c5a338a134c6db07ea258a068c3171e2a226202bc0d100ae060c39340d1956e015c0c1860480af015c2a080d080af0e240b980d10a8e015a0a0cdf1156d015e02b8fbd02820eb41d2806b04d209c4198c279156d09a61c483a507aa19141574141828209c41d1414181a21adc1c483a506a63ab43478331028209a41548311261212221a2d0a723860d6c8b6405780ae151c068405790de015a134c16f0a6d015e02b8389093e09e432282b080af199c26e838900ae1c9c088c43f078a311202bcfbd01a21a6424f8057068a09a4088449f87120aa2244c6b7068e18a222ecedd09b90fa68f68f6708ce47ba1f0c02f088904e632d81390ecd034633380d087bb42cc1f08f0087b70f6c308861323b90f6e8b4860f22e50e461c88f330c1e3cf21e5c05908890e4630889b6871703840738fc686974714854835b22dd09fe17582f305e2467a068c27f0696034445383db157d0d2e1c583a507ba404c0c1868307210ce63b68ab684ff09fc1c482af04fe09e41f44027804e3cda13fc389074a09fc7de83ad00d60344453833907aa2a5219cc3cb069509fe1eb833904f20f2c13f44338a222a7220dc35106ba4a9427243db87160e941ed838b0d7e0e9414b87af0ab50f5621592d887971afc1b3864486030d4c0a0869903aa0f2c16b80ab018e4a02176c30107a900de3e9866505da3102013c0272305000e01c803700050f9e3ed863687c3119c85c43dd874a0a7c1edc18306a5072e44f91e48153072c48780a8878b475c2968f588273146c2148138876709043b99018873f18d480a40d181a2156a1a8c0db269109fe0d6827f06970e2c068834b069b2afc0ea8c7086973394068c76d07161bcc0688ab6864b238c251841a8613194c626427f98521db4610427d9cbe3c820a3c6d10b06355a064c441086e051a029c687088210dc2c591511e3a014c007832501520324079849f24c104c627a83e1082215e2096c13116c604b4387827d14f9) (q (ReplayFast.packedGroup 6 0x3d7c30b8f2c804f24d43e492bb1eb2479c14b916d256a452a00dc0090726477a00bc009045e0e4c0d9831907ae005c03b871f0e8604ec10a81e503c2006c87391c1011608ec8f091d5100645aa00dc393045e009c00b80770e3e1d0c1eb81b3027602c42e1821503ca1c643ba92ef0f8202d4189801b0b3614842db855d0ef9006e03683930a66006c1aa91bf256e45a439a91988037059c085801b01dd04ee1c9822f224502d60138009045e04ec05a80e701c244f47e680890936134c89b9141081605143e181599d1e122a0a2c8ef221904ee1178393224601dc38f874303660f5c4728393214d009e004822f072606cc1eb81df040e0804102801700ee1c7c3a1821522360f5c03b871f0e86085484283d700ee1c7c3a182150e3208a49669355223e448486385270e660efc0cf401781ce448a004c22f07260ea40d9831306320f5c04784cf0936077c1038201040a0ff41fd8e4f0e9e1b6c13481d70f5602b400486b3025e169c1f382990792009c0a28545069a16dc70b8493006608fc00b8159058640348a3813b22350b0e073857d058643320acc15901ce44320acc0770e3e1d0c10a910c802f056403b871f0e86005c10a907882b3039c8424017a15a422c85180172141051601385910ab614848e190a722da0d6c0ac8b5f1dc22d72013c06d028a009c1ee85b307d10f9e1178393011e133c24d85a700da0ea4100820707f60ff413486b306260c6400483e7011e133c24d8201040e0c4c1c9822f07fa0ea41fd86db0f560c6413480090d66169c03681d7025e215c2428c448b4f08bc1d4808f099e126c1008393040e0fec36d81d7030608bc1c9808f099e126c103820107fa0ea41fd82690d663d622d0c08b019e027427145978c8a1734823442d885a29d2260c3b111410da635884c085030da449b414f8ee21dac3b7814e84db0a0413680328b07040c80743778cfe1a341bb40038006065a2b7c4c30add15f6073912a8ad7185c26292b88a4f019c04384bd263111567ab8f5b0ac23c1a211c56b08ca11ac78c442189d61a942ce8919084241cc41b8839107a070c3c187692512149c2e3804703361154211456f81d20b944434011a59a1f0429284c3002240422b5d12d08d23c5a29bc6f10f510f8600d83e08a5b131c26291d886cb00ec1b2400b9a62002a28ec00b0a2f10dc30445038d0e002a27fd169098645ba26dc225245900de2db817f061200dc8f444c18c6a1b3a175c55b0dee2f52124c24905d625d21bcc59706f1007600e8281014a1c0225cc5f5116912de36885811e1d127e25b8dc482c709d408a816309f2029426f902500650cd613a83131a2e029419a82a907fe137c24f416184ea058425c929f0c0d12e623b9038896f49c443943358d760cd2251c6a50c35127e03c803310a210ac14f8606893b1e8472d44978de211221d0c1251ad20e8224ac133028d0fd62e28e071cb504de2fe813682c7006c017816309fe0fd42de447b8d6a2cd2087c4b509e21b5408744798de611e41fd443994c610e4595447982ea225a23bc42b08760ca2226c64919cd10e60928c96886729a40928c9a885b2a7c09289d482a3054426e4335866a47e2212c313157105960b285bc81ab16bc24880d481470ea411780a28843206c48c4415a2224342138c15d04e2047a15dc2bb19e1103e0da93a887ff0ccc86e43f58dd60fd207fc4db013e0c5407f43f587a2426485a405d80f201720a1c2a5053e146200cc01900561114902405d814a050c21c805c87bf02344f643ab8f221e8c1d2406986260eac03443d5a5aa0fea1e3c31306610eb60748f5880d30c4c03443ab9a6a10d209dc03b00dd028e09d80a286630ea41c98330874b06c46c0870c87430664753439b9fc2185c7fc438da3e6185c8bc438993a60cbc54e437b872601f418982a886f31674520437587620b321b8c82110561e443d18771029d05b6112816c86cf051c635434d80fa3c0a178c35b05e103be1c980ee84a700c4129415b808a056a196c6a70add0bc617885aa827b21f42c48495027907261d4883a828f12e400540bf8cfe1fc426f40a187be21e2005c32d069a04c435f86f700162a541d783630142146c2fb40a18b1a0ebc5ea8147093a00d49bc853b07a1002e35f832d0262052c018834d0dee2a541d781470d8e20840e18363001606b46288ecb06ce046c20e860701421a2c342868d0bea02fc44481c909f10d9e62883ed18c50cb62a6834d152a0ebc0058e9d065a181c050868d0cfe0e0c8dd40a1875e0282196c5410c02052c36188210386107419640a18c0e17d426f80a109f10d361a68131029631cc363882b0ee22fe45168c670b4e2ed21a6c54d0062052c62881ad065e28b219cc0db24bd0cc61178400826f1a2c09b8b96865b314492b8c5a864f181c23d860285db192453542558b1a210a0dec10f09e104c6437813082e3063c0b0855a826304c40de8639055504c6005814b026205c41d4858d152a0b5c159853f027e204c11781d70762064430086c110421e8c1d08bb48263002c0b883a9152a0b5c40983c70261048e0c18122837b0df4005417180162a541d382df081e0df415440d386fe086c0b88d8c80172d8c0a582ed152a002c35180d2826309441628641205e4012069c6c3103e489c0fa8c6718c631bc7e28c7280172a54196825501a6) (ReplayFast.packedGroup 6 0xb434a80730c0e01e41d3863f025a05fc1e68917049e454c8d58ff7008245ea016c08f04ea00a416c802d0c0e07d434a807300f218fc012838301fe024c0c4817903060db41d883e51246055c1928a6a81270e0c154408f84ea181c34a8073005201e408a8d8f013900b634a807304ea181c0148079022a1b8c1ef8d8f0c7e00940fa80db011e0b64049862105fe01e406c80db05b20b1401681150dc6035435e82768127036406d82ff06b2035424783830e76179a047c2750c0e12b4254869500e600a403c82cf1b1e03640fa8115074e1b8c31f802505fe03540bf802501b24b5c2e1863f0976036c13a81f509aa17541e8808f054e0e0c0bd812d1bc207a448b824f22f63dac8cf857d0491023e047817906da0e8a047c08f238607940f590c6811f023c7a28f51043a3c4a047d19b010a475c8f3914b06ca46a203cc6e509620b7a014c2750c0e363c31f803100e6009434a8313061a0a941518315011e024c01480cf01b201e411e8be305fe04540a686e509561884297818f09aa14c4087407980e61a540be82d3245d00a604982a304ea0a940188d8f004a07d4056879500520d8c27886e3071e39fc044808b0bc201e4491886c815b07d413a8607085602b404982a3054a0c4c6c78dab0c7e01cc34a80af05fe045437284b1016204b403c8cea8163032c0b240af80e61a5491782d3015a024c15182a5062618fc0fa807919d6214c09640ad81260a8c13a8607054a0c4c6c7863f1a5e07d40398695015a07e410380af025a33ac05885870bce12b403c40b185fe045437284b100f102be10381f904060ec415182a5060a18ac18790bf0b0e179c256807919d60b3461340ad815a09d43ca80890b6a0d8a056c31301b24e92049c1f502fd023e151863f03ea023c26885dc811f1a5403982750c0e129c37282c9022a34bc0fa84a1011e0c5418683130856363c6d580930d021a0c7ef80330d7a05741b692dd2132220c85f40938d2a01cc13a8607094e1b94164831303ea181c254808f085636ac04985b5079a080c3ad40938c0e12a40478dab012611dc1d14093822a023c30386950d223f7c1b785010cd604b4287824f122e055c82790ed03723fda039c6850da21b5c0fa82751a4205fc3038073006a067416f82a5054605ca039c6890cfa0d3c05782fb079a0a8c9bd40258d2a029c012807324661a143748d9880e7423c04986d3004a38641d787b7021a022c053869500e609b421589b3214a105c7728e2c80e7009470c83af0f6e0434039851905ee0ebc01287b70116386408682890292024c36980a70d2a06941629281097213ec2b8817d013b18fc17f4093804a0ebc3db808b0d02423c13a851905ee024c0d2809d09221e5204ec58f21ae05dc2b94093a11e0ebc01287b71c320434039d2a1018a036477290d70bbe01ca012c221045a024c0c08275075e163c05381db1d0e030c28c8d2d0922009427c40938126029c1d782750c7e028a049c0a7075e027404982750286028e8bf84f8813b09d4061851905ee0a8c12840938462163c73f822d1dde029c04e80931a5e05cc0a8847721ba0baa04ec0a7075e45fc13a84f881273bbc09682310b1e39fc0498221014e027406181f519d6109c03cc0791ebe11447fa4079a532114403c409d814e163c1d785ff04da45640b54093885617cc6cc40799fd6185c7eb4073a1ae429421884e480df09743b8877e80c317fc21f402f8b3a1f6448c4027806206b200bc68b0d1a0462009c5130889002626286170fa204ac009800500e6116a000c22f07260c64188801708c6009c891831126120c4418c83130726005c1178463004e000403c82a5052601bc04980d900c20a5c1d4802f013a0a2400483fb0de617348f24009802e0c642318079054a0184189800900de024c04e83eb01b24a8c18c8311254215b409e83e306a23bdc1f9855a813b0c441898393002e118c03c82a5063208bc0138093034e21648f2814b157d00be0c1822f0752048c07686d50dbe16342c48569235a38b42a1802d005e045c2fd86910a6216da049c22f0752060c148406f872608bc03083a90936081c10083fb0db6024a030c1831d750006000897307260c4418c822f002e118c01381cb05320f1418991e700de39f412a806080df005c1c98311063208bc2318027039642ec00081730b1e0d5a030c43f0c7e23a4098824e80030c4418c8393045e005c231802703660f5c04e84bb09a6028c03080e7015a079410a806f0ec200043bc82f523cd02b6117839306220c6400b8463004e470a051c22f07260c4418c801708c6009c7ac409d86220c641c9822f002e118c013800907520fec18986db07fa135c10087ab04d202b4259841d0e9e1bcc2ad81d7025e046c065889f013a4abc8f3409d8c8e12241049023049d009e26580b107fa097a00bc009045e0e4c1d481b306260c6418883d7002e05dc26580b107fa0fec2f284e304d201f4051809d011208140ef847d0a8a16dc85b86810a0208fc2fc86570582009c00d8f511df23cfc78381070519009e11780b107fa17948908027225102c6103821f10fa1682013c22f1e2605dc1d483fb04d214d488e803d080e11f403a911f224e1c643e081fa8037039c9d893e8802f005c1c991d6802f006c00b83930622102c984802701620a9414b83db229a45c43e791ea8163))))) (q (q (q (ReplayFast.packedGroup 6 0x374100820521a642440da812e803f0b2c15f400781223f5c0039107004640b40dd916d099204048b38047003e0234796901f01dd024604884a522d90246048916c813b49349334091800e007c8834007815e001c7eb916d0992129407f40078312001c0488f2d01c23cb4290810122ce008c8169169203e0e7438c87c1259a272405d84ff02aa0272003c1010312407c0118101205a001c86981b903123cb48b3804701dd001e040810122ce008c81681752122040c003916f03e245b40e782e122d213fc80885250e9a0c0c3e580e101ca2724796916108ca0a948b8410fa02214943a687cb1391043626893b88217038486541018202041e239916c820345b426484a1003e08ac88340ff8bc2138a05ac023205a42440f1809f007e178c39287751ffe1df48b440aba12245a429192a8813f008c8169267014a1d12046c47f004640b405784a5011a3f5c39580e303761d0c04f84e48143499c848401f899202bc00f8f2d08fe138200fc4c9004640b405780e7012a1c7c3a180a1036606ec7eb80ab003e1262050c4c9015e138c04fc5c30ba2085c0f3916e812b008c15c902c811b008c81684a5007e3f5a02cc0eb0b49010e057808d047645bc011902d03da133488383e501d6079c86981b50ac2085c48a854e805714940584023a2da02548b480230086060c79685e10bb61744883916f013e459c02c873f0a363f5c0b785410aae42442928c39020211a49159255205e45c401580a100c20d9c0d780b51491027e01185e1220e17448b781831e5a039c8b48467007a01c404f8718812b1554011404380863f5c0e88023012a45b2021d16d0086434c0e28023012b38247058edc8087010c88380230b86192c3b292ff22da008c2e8916f02de42448b481072021010e01185e122d9008e087846322da04648b38123004606cc04a84a51fae010c07f80ef8e0e038459f4095a2da03bc0914023824645b40578023094a1be2011c10f004601f47964023821e45b423e8fd700460434869810f08c61c1c38d933301c204648b38043012a06dc0854023804607040188712824705bc8b6810f08fa42448b5811922ce060c7969169097a083c8b480630a421494091916e825f132c01e916900fe018c05780e703c6254c9c18d030e320f6c1148779127a0b848b280dd076a08040cf90d2824745b40879169097a04648b381831e5a00f48b8808708c6048c38c87c1126a182c1ed893d22ca0604883880f19ea4582091c0751e5904668b68473021f042c0c18f2d01ce043c8b3803d22d2407c20292fa821f060c08784dd22d9043e8b4810122d9042e0c0910682033cb42568fd7094245ac25e840b103a1c643ba848a81ff060c79640ef815e132427140d58996138a011c181220e141c0c1851b1e5a459c80f80e7007a01c48b4871b0e72008a062c52522d102fe3ea93550e0d02d60db90d2815f02bc8b640b182f24242057c0f301ee3f5c796881d01ee03cc7eb80df0e364ccc3c38f2c815b1c6c052d333007d028e0f381e503c645bc8b290910a6624f204fc01102de424204ec5332121023e6b78d6d0dc900a631a802880f305fc8f5406f9f9e22840bf834e8083076c1598efa80670c843638be91d8a01bc415402d84ea051a014c6b50d261b442d485f108ee231c348401584ea005430481f51a5e00b408a869500e600a421d841d1a4219fc28b80250062412c019814b025a0e0c8ed812d0d8e20840e1804124ae32642298c308083010443180be8083070c63d92e9035900ce08a841d19d6055c6258041083a326c229862f032900b613a80150c121a5403986e50962028a014c3a7062601e200ac015005a00a431f81f519d6005433f868d0bd218ac69780730d2a093c01985810dca04546258cf1196a023c37688390f0a18642298cb8811f0ec47208916806718fc0fa801502fe00a4127827519d617f42f98d2f00661b8c08a8f1d05a60b3c6258cb908a6480c8ab82ef234201243c0403384ea00a400a85f500e61a543728c0506c613e42578d2f0c7e07d413a813302fe093c2ad8033122e0f348fd403387060582014c0150bea09d4014811506c600b4096838302c500b62fa8a8122221e92014c275026634bc00a85fd0c7e09d403986950ab6161c91788a7240a04b41c1867f0d1a390405f8373014a080c2da40158c7e34bc13a802503ea01cc34a8dab1b1e181c215802907be01e41d3802d059e023c0968329234600cc0808079074e04b4256809f09520b3c08a841d0c560bfc363838302ba209c3a8809d1106024c0368183061e0db4138855f0aba02b48a791dd23c241248ce8243008a019c0438014815b11c4184409d87061cea047c2750052023c0c4818b0551023e34a807304ea181c01480790c7e07d401682cf1b1e34bc018808f054e055c6758115083a060c625804108a6469c8cc914920860b8c0228780811f1a5403982750c0e00a403c863f03ea33ac01684ad1b1e34bc018808f030a055c08a841d1896010422991d6811f1a5403982750c0e00a403c863f03ea00b4256809f09520b3c6c78d2f022a1074012808f05fe220c2c886e3022a02740ab8ceb0062312c05687eb250e0102056c1c30a16326a04ec4e90af2329a020c04118f9023e17f8cc7110606842d8856d1856063c34883830d7901065e483c3162100b60fa82750052) (ReplayFast.packedGroup 6 0x1b1c0a58080810700c40d688210f46201c4864081810e020c0408880810702040418131111635043af880920d5020604089c2810704ec4384081827602044388083010a04bc6a08757269e36cc486412f810e24ba040c087137e04ec097808301020214438890d125e26746d987a70eba257c29b81ad1a8e152c4b7413b9122257c01289a8810f021c098c557137d04be2dd8674810f04bc09889bf0062021c459854712ee26447b487a7100e240a043c5530ab20e5c2a386f3010e1fdc3b7813b100e04f209dc0870fea1e0c45788a31152164c97b813b117504f604387f50f0623f448088f70b264bdc483813b86d226c2043c083010e34e42b18966826304bc4d089850a8e25ec2778083010e00c42b381ad0fee1dbc4038bd6825f26fc018812f10fe12dc47c412f8de61a4c09881c9035a020c04088070f4e1d746a3812e8263154c4b7412f90ba12dc426412390421e4408cc3430359043e14d836c820f469c8df83d9223d04166728c71004a2afa077c5210b3216740774101818e4f0a07fc5ff1c7903be2c98a5481cb016c129402fa71e2f5a014c02f005216746608d791d7100be01480e5044633946f18c21096e2ada014c0290ab203940148ed508c6088c6758649209a20dc41e87a303861da407782230aa2326a014c0e5065a0edc1e082230b3a121c01785c510021e443f78eb90052015c07f81b3035a49240d8938f023609740298905193103fe3c881ad249206c455f8c9b023601e2014cc291262395c608802916a903966f180ff17f23f3c07240ff844631c2077c59d09d6108428687b50b8d03962438c6e81c3103c82c40d5870205ca037c06f1e1d02ee1e0901c816713bc2d1849d250d02a62c48888813f108c04f405983ca0162009c4130025002e474800a80f31104059405587060ffa028c051015100de6228b5b017600dc7528a8e806f125c2a9863f08923ecc4a586dd0db60e1406a88e90c060c24345807900fe2a3c21784f900aa46b426f8163006e057412b837681ab09d454740bb989a312c06a8a2901762eb206ac02d151d031611286c681874e3c0d880bf84ba046c47485028177052c44d825904ba046c09288e90a0630c200ac275002a051a05bc31304ea210205ac30717ad02ce2c588be81630e0c73940af88fa1912055c39b2001028e69580a19d3e119c749409fa27644cc2338f20812b363c0a340918d4a3f6203ac3db058d01a65cc8fb8805b0094016406799262adc034803100ea08940338caf006206b455b8069006201d408d8dbb14be089435086c3075e029c0948e190462334203acacd16ce2dc46dd8daf13ea489408d83af014e04a470c82311701019e765806680d301a41aa812c80d32adc1aa803100962252033c82f1619012e1d3822f0b1e029c03481d88083163c1d780a70082030a023c2250fe620ac3b88f2309b5010e5928b28805706649ba402387723f6200fc58706cd001e00f910702ea00ac8489169000e45ac011902d1e5a00e4023804b0086166a025c023205a4244081800722d645a420584bd08c645b4048916f202205643a24047808e3cb48489169003e441c290852522de012c231873122d9012e8b69169003e441c003916b057a012c2ae84ad0efa02fc7eb4047804640b479680392122040c003916b22d212f400f910722ce407c087804722de14848b682bd0aba1df43ea935500e9012e00f91070baa02bc06a4047808e2724021c7c70f96492c391864302a900ae00f8189220d007e8b6801f0096019c0f3800722d6008c81691690086149c04a92ff0055025600f8023205a012c8b3804700ce079c003916b0086149c986935500e2166c04a8f2c813b3f0c246402ba03e05e401580a08087012c8b3800722d6019c25f8023205a039c0758f2d22c205e4152909122e2040c232810e803f010c796801f22d2025601580668087012c8b3806722d202cc170800722d612fc681860b0cae19348b9401f8166008c816804b22ce011c003916b003e3cb48b4901f0f39007e05880b705c2001c8b5804b22ce101c011902d008e019c0f380870206499c40b80951e5a027c7eb801f0086458200fc23f052e450c121801f22b5010e003916b015e0b9c17182e922ca456c8b98043099a170c5bd4095a4961c7c04a404b81564244011902d00ce031493392ff0eca027402580b30fca170c0518463013e3f5c25684dc8097019c0559091018a008c81681030146118c003916b097e079c0438e091c160c0c07180e71fae3cb402584ad100a1172055c1790156434c05a855d03f902d68b481791e5a008c816800722d60ae438c87750ef902ae7968023205a001c8b583bd00cd028e04e80a3015605e479640ab800e45ac03384bf03ce008c816803901ce01c438c871f0f821dd43a1821722d2102c2cd85930919028e0338023205a42440518f2d0072039c0388719002245a2051c0a308e6001c8b580b51fae12b40558c390a821372051c067000e45ac011902d020a15842e4854f1e5a1d4c97f8179212240448b4409d804640b40d981bb0e7e3f5a033d16d22de019c048c0af227102360fa8c4480cf45a4003916b004640b4231810700ce1484299859b013a4242033c463000e45ac8b484bd00ce021c011902d015e459c8b684cb08fe11f4796917101ce340c9c1807f07b61c64051877905c2)) (q (ReplayFast.packedGroup 6 0x61c04740119a56006472a80e90329002600d8673053a19dc3128693001233ac0bf88c111b9002600d80090ce60a7433b805b0c4a02c420e80190d2a1a5c0a5817f1d3e3aac6958e551c463af472c84bd081603a430b82090df6118c0dc843f104212b40e18d5107da027438540098d2a19dc33980090c560044021862502d9010e004801104ba1a4c31586950cee19cc34c86251e56010a008c01b0706004406880090c56033c23186950cee19cc349869902f6062c31280430f7a04940288059173d014634a86931719004600d817b0012033c028862b08c600647028e111a0e35f470688c90e321f0484b8e1500220cac70f88111c4d014606880090c56033c33b867302d2189400c8d8305ca33ec01c84630d2636443098ba719d60144125871482d3002431586770ce618940688009019e118c00d825d0d2a1a4c34c80430f7a062c2a2855502d233ac65983171a76333a0b4c6130c1a346c7458dd10a12074412640d1803603440ab4059803201646c18dc70b66381202cc0e911921c7c3a180591aee40346e04157803206140bd8cf71abe35646b190091aa9034600d840d0036034406784630032055c40881851ace357c6ac8d7101d2200a0abc01b001200640c28d671abe35642b78d6a81a3002431590968013033c231801b0dbe1b8436c80d102d2061404781571d3e425c71180191caa03a4881871900223adc96681030012305475e88111d0905a614e801a81a3006c14e8d2a819f006c011829d01a102c634a869708221284223401b8036398468880190d2e0ac423a816900c101461728c03050d006e00c82b11a22398c233847d004500660588051019e0a8c73180cf054639ac00d802308ce033c15180192176068c494816988a2036673084ad1a7d033e00d80230d2a1a5c050843f019e3acc25684511aa1033e34a8697003610fc01184691d3212b42288d44814301b406780a0807b00f401d8df281a3028c067c0cf0b9e346a067c46508d23462058c62b00361a5433b86730d2601fa028c0511a560a84739407f8c4a173200cc01b0d2e1a5436f8019110a033c00d86970d2a1b7c00c807f01821b841b184e105323aca00dc6e1003601fc05880d1041e0d8a068c893003502c600d86e10d2a0a541b1888e8037006c15181fc811b39bc2928d8680a30a8c1528d108037006c028812d029602c2028c6950d26339201bc695156d006e03e8463006e155400d40378aaa0e4c06c8319062200dc36f86950cf239ac35482190ae60344737401b87260c64189831107ae00dc36f86e10db219e424d81df044e0fec1418b4303fe063c2ba808d1bb2349c6da801b106a06cc0288d4c811b1a540684037811a19dc3398037019e0364100821d0c4900de01b81cf02d2126a0e7c677011a073c01b83930a820d747354037840a1a5410682170546087c07e8bcb006d087e10b821d854639aa10bc08d0cee40ea106c20d040a085c103820307ed085e18683d2841b083404686770ce60a8c312420f853239ca106c2051cba1a4c0968916840b19ec81c42018cee19cc0d18628811b02343498695054619140fec47d1cd5023634a8693011a10942a086930d2a1fec3498697011a0c1434a86991ce6324c5948cd318460e0c5c68e2514c21a4c082415782f6366a046c14b02fe3af434a8cdf0d2a113201bc91b1cb9008e6228023189200dc23d8156806f055c01b8fcf17de31345ad803702ae0234546890504ba07f40188a6e83fb14a432f8faa811b023401bcc4900472a3c01181fd02ad008e013803700462a3c100879102ae30bc6228b5b14523a9443b84371861080641b8037189a2d6c80b8bee806f0d5401b802680472a3c305802302fe0c240ab83af040238cc1c28c45004a13748f34201870a39e2011cc4d0d4a2a3c3058b5b006206b40ab830900462fbc0fec0b71889008e294802304ba0c1428c8c2e83f742540a7883e82af312c0fd8a8f004e311461781a702ae04b205fd035017e265a0fdca8f188a312c01881fb16b603144108791185e009451481ed186214fc03c811b0232097409b41fb806206b40a59035132e30bc12e811b004a1a1c51481ed186102a6106820b076e0e92039c6f500e602a20acc1f10a4a05620fcc03103db3d1c0d641e996622032042c08514e507860d6882317ad07760188a7083b717b42f581638e92058a0ecc587003213641c741d18d5a1e3c20c41cf8c7a40ea0e5c25d03950006000833083972bfc7958b8a838b052c1b3825d206a2e2a0e0c25d006206f60d68f2b14f9021e1c88086836f06dc13140ef81de16641bc8a4a83730314841402f805e06b209bc1330ab5025628e8137012906de0ee838c836b0e1c3f841af87620e920d3c58700e609120d2c6950379064e0b58192834319dc34a90aa8103020440b419f810215aa0cec0811f61056e040815a832b02049f2417d810218520bbc081257105ae04086fc82cf02043bc416581024c620b1c0810e11058604087ba82b302049a9415786aa00da0aad1d31156476a0a8c05f050505364338876829332047a38a4e828b294c7a38c848287052c36188210f224e3c5e8413d94f627344cb81250aa22a6209dc275001504c613a84948193051c80d80c9012904be0a58ce4810f3cec7bb86171f0d02167958a768107029c684404182360102040c0830102) (q (ReplayFast.packedGroup 6 0x6c028801114f600945b040598c5e008a028cb79003700f400d84971981006e660801b00220094631401b807a151c01e8aa9199a2a8c243801a8087155c01ecccb00222ab40168cc0802300f46658557002100f6529803d03f2321201ec54d002300446088ccd007a00c44f08ad9197a2c4c10883b7037e2c540fa8a70807b32f45298ccd0422010c01e8bd31e8e088c5dc853f178900f61db83711c3a014402c8921155e00f463240598296332a028c01119860314096404384222f441408321076e07ec70e8793024a097402185471945010e4828c830266318200dc47b1555004655680110062010c0d38afd0036332c00881a706ce0974666869d0285010e0088031162615340214011802232f2021c01b0292332a008c01b1996009c0088225199a01c444d825d06ce096408d805100b21a1c021407180a2006c6658ccd04462f1202cc01b028a332a028c0270036332c29f8144803700c40d685570a8e006c0288a4d17ae04246504051999a155c008854700360144400879100b20fd40388a51138a293a038c1c30f220494924928917890166077859d24922f12028c5570a8e262c2e2401b8aa6006c645403d8236049403c8c8680230044665803d006201444f081ed160d01460a2803d80a200f40a5805900f2046c013899716f901661b3825d00622bf481a8b6080a3014402c80230c66077453d89cd06022a6202cc14b027a0772028c03d0062052c53d80bf14e1010e1118ca2807b00c45898ccd029214fc65182230a9a32ea008c557198233340088547072e0e7c05b8aa3090e2aaa00dc547072e154c6408c77073e320c00cc487199900462a98547006206b45268b77191605346504009802205e40044011802200240288019007a006c7b886950d261734759401981ee17445bf4011808600640088e728033002402c86950d261204322860b00120a7c00d8019054e37ac73b8d871cde38fc0038189098e07c40ce8dca80b300240c68e6a80a3006c00486730d26120c0d0401b8036010e0c680088037002403e801a807b01f4004401b8036002473580f7133d006e735800908fe133400480f7003238fc34a869309c2006c14f86451bd6398c30580070766408469f80d90ef6251c20287cb1cce12f42e88179011a118200dc6950cee19cc349807f1ce500260288019007a002400d905b00ee1c6c39b8dfb007609841208e1a807b010c004803d053a198c75940518012348c00484631d3211a47598051053a39aa028c6950d26002475986450c16386c00c905b007a37ec1a4902080870024735403d80120064726401b9a46002600480118d261a54097400980120064008801b08c611cc23e803d1d2634ac72a8e9f050e1c643e080430a421d044e4860b0986131475b88111d79010e00d846308fa34ac0048473007a006472a82870e321f040748e9f0022010c49e8ebd1006388a021c47d1d3e11cc749840508c63adc26184590a4a366c0bd8e728037006c008800900320aa42c886730d261a5c33c82dd0706006437087df0799006e008801b0012014402180110012006434a8693018e036c17e84e5055a17443228e1f1c72182c37f40518012006404940438086006434a869300a2016475b8dfd1ca219143058e1f20424bbc38c8efc80b3081c1c983d280a300642b28e6f006f081c1e9401b808600246958d010036174469381e70d2a1a4c69586450c16002468280191a1a341c1d9819d19e612fc4a38d1e8037340434a86930c8a182c68280191a1a1a5c2ad8521006e33ec0f182a91a0e06148108cf7111a1dda008c01b1a5611f4008804382ea0162008c01b1a5611f40048d051a2a006468680110c1634040f28d070766067467984bb01e6251c2728d1f0ba212fc693401b802219dc339801b08fa189200dc01b0022182c004804300a2016403885c30ba2063c0ab808f01d23bf438c871f25de1d0c8108e1f1b8238340f981f6811f00647218dc71c0a02f46c1407180b21a4c34b855b031e14840ab80710bca0fda038c03b0032037c07981970e321c6c96692ef266601c47218f851b0501c681080971a6d016634986970e6217841fb855a80a300640c282a88087002401bc01902f60aa200dc00900321a5434b8de71bfe37bc23e82e7004637d42338df3087e12842568df71a6612f400d8d7b02ea268c0f28dbc803700646f382e703de268a008c0090036010c6958dff00763a142f08ddd1d3e0044028401b8036002401b84dd10ca118c32b88e300b100de00480190d2a1b84349803705be12b403880230c8a028a038c01b02fe0024231847d00b300646958e551bfe3a1475b8ebd01d200ec17381f3098e05f200dc0090dbe1a5434986970996006c06080cb019a135c0ec83671381006e2c880090032006c01e80431d2634ac72a8dff1d0a03a417380590e62176423180710e321c6c9aa87c10eea4ccc04b8d510d663aac74f85270f5a24d43be81ef03d61aac1f84059808634ac0048e85003600f46ee80518032395407480a100e21c843c682d080871a5434980ae807b00f468c80491a09006e34a8693003611d4322401b801200646958e551bfe3a1474f80e900760044398826f0bb2118c4328071095a1c6c4c48d50802334ac01d80191caa0b9c36f86950dc21b6434b8ddd03ca004425e8eab119e10442508d510812) (ReplayFast.packedGroup 6 0x9d412e80c510421e4401680190062022c044886b117a0d0c27e85d2802b002c0668383008200542a886bf00561914155402b801603341c18551005a14fc020802b002a089401186bf0c8a39d401991db231e146c04e80f10b2a165a020c00b002a033406288210f22089400c80311356010418e8047065213dc1c1811b02de060c154833f06da0c141ba8aec808f017400540418016017400580cd0aa2162c01586b900320e0c2a68fdb1eca1fc4740820302de05e41a382fb09ee0aa4273825b05920b52015c02b00321952019c00b019a08942a880230b160e0c0aa818302f20c3c28f402d80320104016800b003e014c1128031184206b455b803317b9010e2268cde8083002c016809504f609ac21b813f001d00b6635802d1529007e2a8800a8033007c06288210f2200640058031150e030c55b402b8a9a002a00cc019003f03340054019874e0c4c01880c506fa20843d188a7003e097401382d705520acc06983b1104600640f0401f914e005406288210f22002c29f8031005e00649c785ee80330054005853f178e088c5f040158262002e00586bf003209d400a8057028e0ad41c1801f066a150437b401f8016006400f814b004e0cbc0168ecb148e002c00c81f50c0209d409d8015015e20840e1801f004e015c1c186dd0da61afc2759257083a36642f488190ab601f419d914a8033007c005802701920ebc00c80c510421e443d1802b01b2046c02180a71c320104105822f017e02d40948bc6808731b400c802b00860314668854510521da42e2859d18b1010e01580c90d7e010c05f855a8087007c00c802b0046010c06c811b018a209c3a8881f0706089435f817100da012c023869d18d9012e2388022808f2ecc01381270242107c284895b253a091c0b14043818a20843c88027271e2eca015c0c90032031441087910016009c118802b0686046c3eb402b819200641c18231001600ac12e80430f8a146470c93a70509010e06288210f22002c1d7858900561e8c112802718da2fdc0548bb2803304b400c80c9001600c402581cb06f5007e00586bf003e324c13a801500ae051c15a83830086069c19a855a808732740058c9300ae07d4021820909b5010e60083b7177d007e005813b0a8a019c627400b8296010c0628821001609743c88027271e2a1a005cac1156e007c35f800b008e181c345868d00fe0e0c6c483b1113a20ca03fcab7028e002c00f86bf026d011e55b800b028e007c35f8137156e051c00f800b153a10742c280110b02031441081c30a1613a4900847708762b0435f807f09be42fc2c88e2b0425010e55b81c10085007e560814b156e009c00f804304ba226c543401f950e011c1be8ac102961fcc4108791004e4e3c12e801f019e1e8c3c883a9046a06bc1fe404795822a2c54383b7008d033e06780268087002c02140d99d96009a02bc13b00ad0346522812518f1030e06181ac819f052c1c440cd8aa2014a064ca5f03f2324a04ac0c9028e35d43cd80948197031440f87e9104e1d54112835508a64a1c30c861d0a560bcc14592c90b0501561c180550829003e2c59205001d026e04d8010818315cc00840bf817e151400c40bf845e08c410580c510521da42e580b5982e02d466a40738da60f1a015c073005631aa05dc92b036206443c787170ae902c65ca8be7078233c2057c0c50085028e8e891cd0ac2438a00bc01709bd01069c781b104ba0102004c00901c9028600480fe813b00245f1409b8012072204cc00904f1025e004835681270024488408f801248ca046c00903990216004893a810700245c8407f80121b9a03ec0091db901e6004881480ef00241f7407180121b92037c0090d21015e13a804280a70064037805700a614fc018804304ba046c29e859f02461b02037c0190086097401882750109015e00c802d152a0064021825d006200940de40438032051c021858f004a052c01886c7104204b41d481ad15822a1c11793970755010e00c8495003223a40218c9916d232744228bbe808700644748b9302961b0440f9227006206b419789f914d6299417689970176202a01ec5810021006600c812c8037002443d4019956e015c00c81cb06cd006602b803d112a006c668858b0086008c01e8019171e298c351831f0d8a264c79588211052046c12e87ef0ed214fc6ea8cb101c2004427a857f088621243cf40438a7e088c657403d809631b40a5801b09ba0c4c0d983d7045e0e4c10d912323520ec40758833245a079c32882150f160c2a00dc01b0296339c0158589046a1bd401e811b01360c4c04c83b106a220cc2c884e10bcd00f60a58ce7003209645ee402b801208d437a83a7010648cc05387c51d124dac7fe84f88037006402b814b00362e3c18f86a32522153421c401b8012052c1d3801900ae297c13c801100361fcc4cb88210f221e8c015854d03d1006e004801914be0e9c0e282790022161c92785bb02962d040cc84031b720a9c6d4401980ae2c9a008c011003600f400c85571815006601e85470022006c60380430032303a021c011003633040fa8a888023010c008803d0b1e01bc5564051878a008a021c03d18be02dc548401b807a010c00d8ccd0022155c028806918ba00945544051807a151c02180111546009462b4043999a006c01e80431976151c0348ca28037)))) (q (q (ReplayFast.packedGroup 6 0x14c00940118146005400086f309ba0d7404284ab095a128403783d508361b5c1d3821b079e097c4628be501b612ec1608fcf00220064809867f00ae180c14b8abd010e24244bf8561003e01f486a861121ed007e48481b703e6007c055827f1345015e000803100aa0f8446980751246274200cc0151f9e00c402a86c90c7e024c1f088310032151c02b406f802a137404284ab1d0212b41ae80010d6a487404580d51e1e023c2fe847700de025408b81a8811f000402a83e10352023a04ac0010062015404785fd034a248c4e9408f800200c402a83e111a6248c4e7408b802a487437982a50172252c55b4085802a1bcc70080a9156d01ce0098010800308bc000404d8d4a1a9c659400d8c7e0052000c0010166028c26e801507521bcc200800d0166003e14b829900d5003600a83a90de61004189801500021bcc1d483fb08020be400780ed01ea060c0e9800d054a022c06e921d06a1003e00a800f0c7e0aba007c0b30002028c26e80550221000600a8559011e00542c786f307520fec04d853b030607fc4b18fcf0a8e155c1ae8233000201cc20080950952021400780a7009a1c0c30b871c812b005437983a907f6026c0ff855706ba000404a409b802a1bcc04d83a907a9026e00a86f3075210042c7921d054a05cc6f4408f802a1bcc04d4073802a1bcc039808e8167156400a40b19f9e0052057c5930d5601741af40a9802a40fc31f8f408147155c00a402380ba008a04cc5470029004e00980a2810b3df4903807f242101ae04e91d680b700f478740558aa60052024d0b1002901061ae814100d5004e22a807f002500be31d8014805b495c22b801d80ba01640114013a3b243942b091d48013018c31d80630bfe016c1c381730d6a002434685530109002603185ff00b60e1c0b985570d6a004c3478009005a00747c183290b163a02016c3a7005e00b200ec0130aae10a403185ff00820ccc2eb86b5070e05cc3478009063a097420e803100aa0b6c59e8435022a12d446987b106ba44d40a089230092063c00e836b020e10f4276850b0fce37345934055870e155c02a82c5018e035c06d84e50b7e3a1c04c81ab0129004e03185ff00b60e1c0b986b5002601ba031c3870aae018c7ae91db00fe02748e984dd095a11447f94063870e018c04e838723ad018e2ab838701523d5426e8063239612b42288fea8153155c26e83870a8e0d7489a806700fa3d4c7ad84ad09423b3c7ab809f015232cc05385250efa3be415b816f02ea1cbc771803f1e2502a63098006814f32cc2d1884e813f2184311409da3ca01f47ac401b8036410204cc03d0969025e8de807f237d025604a91de80373b8c03f90428017155c2a6801b0062229c005401b8236162411a83a903ae4f5400d4095a3c61584874402388da008a048c46f0045022622580228103113c011407f88ce008a03ec4690045019e232802280c711ac011405d88a6008a02bc55d0a09014e2ae92d6802315dc00840498af60042023c4c302b1007622f801c80831ad40da403380c60202017c3a725cd00b61bf847880571b3488f4025813e008a00fd1912312158486c4019866e17ec0374015804a00bc0208015003200cc29c8115051d006600f8067002a017400c86a7005600b41db86ef107e053c013402b8a4202542a68040804b00640088041004a14e40198549004600ac0598096805700bc0fa802a804b010400a805d0032011c0128067042214fc01982810059009600c807d005e00ac0208015004a163429f85b70dee22243428eb11ce21cb426e829b064d0106017801500ba0064015801f00820edc016404180ce014c1aa8057002a017400c8041013249943f08785006206b4044811d1e620cfc1a18e03083a19b4334825d00921824313862b012e01fc251861901220b94202819280a7015c029801500ba00641dc802b003e0264033926510ee009a04cc0191072368c0fa80968017002c2164097801633aa04ac00b05750226005843280ff002c127407d8016383a033c00b14d101760058c2880af002c64d405380162e52023c00b19b1010600589bc8067002c65c402d80162f9a00ec00b144100660058cf0802b002c017801519b2002c01681a719c90056005801f14d22f9c00a8cf10b8600a400c8cb8802b002c01783a719e227045f380331936007c5348031035a10cc6388ce5013222942c0801d002a13ec42a80bb076202c419490368067002c082800b17ce002c534853f0a9a0052017c00b157d00b60058c708057002c672401f8016041200cc00b19b200446788a69006206b41d08942802b002c6788cd9005232e2007c0971795002e005801f00a60054007800b092a0062007c019001610dc80280c510421e44018825d04f6003c08d8118802b005454a4019956e005600a836704ea31aa00ac02b0016153401680cd0aa214fc00a827504ce0e0c139825d018a20843c88023006200bc02084f700660ca40c88cc71eca00644f2938f140d00660ea8031018a20843c8802f10521da43ac804700324e3c19e8bc717b619b433783230195006600c802d00620eec2e54047803200c41a18cf915d9010600580cd018a20843c88759005a0064018811b0e0a0d0c4528aed13ca2b7432e8010806700541398267001600ac09a80cd09ee047c388402b801615340668383002a) (ReplayFast.packedGroup 6 0x3d2a011c0990166007400680a30c92016400281010836195c59d91fe803b028c01e80450166026400e8cb3004a2dc432483b9000a040420d8657239100760518045008e00f404c804d016600c400e8023035a333c275805d17020c7c4ca803b00b2192409381210a52076c3384023803a121c0348b88803b008c243801c808f011402a80a3191600f404c8c79090e3242022c045013232c2022c0a30166011402e8005083600a48df4045807a338a020c099004900f6059803c803f03f400f403d805e028c04f800480772e047648ca88073025c7a840378086477201ac35d226a139426480c08067164c2d18cda80030004020401580c60052016c001067100ae00093a48053000448d402780023bfa012c0011811008e0008c16803f000418d401d8002307a00cc6cf0029004e3658014801f00041a9400987320052002c0150ab2005473680310aa6004c002800f0032018c02886cb0c7e018441888cd001212c403c4019802a00048eb800f2352007c00382e5000a0d5400985570a8e05e40c190a7021e41140818047250a478a002c0070026003c011802502f2060c0c4829f214e411489180050c1602f48e1862320c61962002c015000200940bc90a70312448c0f18013053e479400791a9003e001c2ab85470032477c8eb84bd0c2613cc00e8004804b005400780130aa639b401882b10d9218fc02880a121ea3e0a007c00f0025008e00084bb2352008c02f91c28047007c00382e500ca008c0b381650e320bc4853817902de05d47ac90450572448a011c1ef03ca429c0ba9122803f0eb407581892245001600382e502ee05840028345032a05e47ac401d8a4a05448f14013802a00040038023055e18ec8a58f5900760aa400e91df0482155c8eb840b003e448c0ba818101f2004c85390450a2a056c8e14023800200748ef914b000e090403281790306062485390452246078c02281030046475c205815b02d600cc8e187450a4a0be40cd91e306aa00da011c179214e060c8228103229601140c4912303c600748ef8007048246a417280eb0f2e475a00fcf5923ae039c0cb871925de04ac011401da3ae452c0038241003a006400f91a9055205e40c490a72246078c075819f004705fc8f34019802a151c8eb91e5013a00643098179030606247f78cb3214e411489180810112054a00fc0150c7e0a947ac8051088611447f7401d802a18ec155810d0c45006600a85531ba6473c03391d6802700540c48f59036639b400986cb011a042c7f74013831201aa008c0e7007202b40cb400b802a009431586cd005609f403f911c800300541ca80150ab201540008c93002a02dc05180550002322c2a3801c800300542a3800b000202dc553400b802a000481f867f0c7e004c008820b003e005400080b70c7e00440c080a30162002c00c8ab0803f16742e388010c62496a000c015002600440c081890416151c0518001004e015400f8ca918b2034401a8661093e016a00fc0150026004410580a30162007c66780290982384a00fc013090e007a009c015002206040c4854700aa028c0008031002600f4658802d083a335421c8c6d004602bc330805a807b02c46714013802a151c05880a9083a02dc31f80110302028c009800b19ae32ac00cc05900ba4172009c0150022082c2a380271602004a008c0150022107400c86f31c02151c01180a9006b2a94014c0b1090e2ad2011c0a9157500765508055003a2a5a008c01500aa1bcc70080110a8e2a5c00a8019002201543798e011542007602a80b1090e2a6a008c0150de638042a38011002700044e580b1000200b44e84011802a006400886f31c02151c009802725d20d040e1831f1002171453c859d14fd004600a86f31c02151c0588001003a0044315863f13a2008c92b8a4480471f8c3a880231489004612e8011055d007612e8011055e005401392e90fce1dac43b8547002602c431f8b71005a2e2200cc015003e18fc00c82af04ba007420e80a8803b005400080a314b20154645800b0a8e004c05880270a220d043f1831f0ea22dbc00e8b82803f028c6684019802a151c00a80a3003218fc6684019802a01b43798e01003e028c02a8c8b00161444286841d09d60064654401f814602c43f18751156201640258091083a01740548ca8803300547a090128023004400a80010de6380498e817903060f5c8229123214e3fbc0f181bb01c6085405287628027005400086f307ae0d548878011003e00a401a8013224600640bc931d214e34747f74019a2463d640c787fd04c9004e00a80130de6443c0088018806b005400986f3221e0044700801983120142009c0150de6443c0088e6d1296000402a843f00260e9c7878e01062608dc11c818900120b7a009c0150de6443c00885470162475c02a80290016000400980190879004e00a80290016252c0588001004e04940098a5d090e298a014c015003e1bcc88780112089007e00a86f3221e00444a580010062015446f83cb002a15640c1805080332a5c55080291505004e00a802700aa151c068400b80160004013805506c2322a008c0150022062400c80d51296004c55b4019802a004407d85e109ca13240c484dd0de6106c1fc8035156e005431f80a9056212ac03b4013802a00442f080fb00021cc427284dd06ba132478784ab007a)) (q (ReplayFast.packedGroup 4 0x2e00280010166040432b84dd02be44d40ba816f02ba001c0368015001a004c005801b05721c6438d8775266600fc01b802100da01fc7f48947095e473403980710efa071c0d5400f897614b427280f31fe9001e0598007105a1794002400782fe00040598007003205e4087807b001d006600080b3002a3d7c0068042800f00040598355003200740b980151e4a3d6c7af8013098e001c032824105e60a2c3bb93592496008c0ba8f1303ce059407180051d9e137408084af003e0b4c038402380020d5477c836d0e660be40138f06803b0004059817906da00ac1ae800480330aa400bc07b02f20004059836d001f00b427280048003005c0bc80a30032003c00b809902de05d40898001075e075c2c78c6a8003005c04c816f00aa02cc00c80050002106c1f080290071006600b8179001e09d400682ae801f028c007800d156d003e00b817901660ac4007825f00d5005e059801d0092028c00b81010009005e00e801704ea0034002865700ea2af200bc01d001a180c33f80190db6182447482af009e1a143458025004614840bf885b014601540c1807b010639fc00b8191000a0d7420d9135006a00cc7ff834b12122e0a012c01d001a04e43044023808200740248023013232ca011c02301322dd4059801d001a028c02c80050836) (q (ReplayFast.packedGroup 2 0x44d432b800b08a200344a384af00e601c40e38be4801b3fa403f8fea801702cc26e84ad094211447d78feb00020d7489a8ff103e20d54007852526221f52001c0010166001c0af816f02ea001426e8101226a195c00584ad09420e2c00187190eea0034228800f801e3fb4205848a801b410c88f80111fd5) (ReplayFast.packedGroup 1 0x9014600040018017016600bc00a40038132001400180010166001c03680150026008426e810106ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34782 : (runProg 6 (evenMask 217) (s34782,get4 s34782 0) p34782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h54 h56 h64 h76 h83 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s34782 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,Z7036,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R Z4968 u38 38) u93 93),(R (R Z7798 u40 40) u99 99),(R u71 Z746 71)⟩,⟨Z1658,(R (R Z5613 u53 53) u117 117),Z1658,Z1658⟩,⟨(R Z2607 u118 118),Z6400,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4203 u22 22),Z7194,(R u7 (R u1 Z195 1) 7)⟩,⟨Z909,(R (R Z5222 u22 22) u93 93),Z909,Z909⟩,⟨Z1863,(R Z5762 u50 50),Z1863,Z1863⟩,⟨(R u121 Z2956 121),(R Z6584 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4387 u93 93),(R Z7404 u99 99),Z387⟩,⟨(R u71 Z1175 71),(R (R (R Z5369 u38 38) u53 53) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2126 121),Z5970,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z6759 u40 40),Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4614,(R (R Z7612 u83 83) u99 99),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1427,(R Z5488 u50 50),Z1427,Z1427⟩,⟨(R u126 Z2382 126),Z6188,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z6877 u40 40),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7075 u99 99),(R u65 Z24 65)⟩,⟨(R u76 Z785 76),Z4989,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1734 u38 38),(R (R (R Z5639 u50 50) u53 53) u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2661 u83 83),(R Z6440 u83 83),(R Z2661 u83 83),(R Z2661 u83 83)⟩⟩,⟨⟨Z290,Z4266,(R Z7249 u28 28),Z290⟩,⟨(R u84 Z1013 84),(R (R Z5276 u22 22) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1951,Z5789,Z1951,Z1951⟩,⟨(R u57 Z3021 57),(R Z6648 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z450,Z4436,(R Z7447 u28 28),Z450⟩,⟨(R u57 Z1242 57),Z5401,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z3357,Z6791,Z3357,Z3357⟩⟩,⟨⟨Z621,Z4667,(R Z7672 u99 99),Z621⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5513 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2411,Z6240,Z2411,Z2411⟩,⟨Z3589,(R Z6896 u40 40),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R Z7129 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z5021,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,(R Z5692 u127 127),Z1760,Z1760⟩,⟨(R u84 Z2708 84),(R Z6496 u28 28),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z318 71),Z4296,(R Z7285 u40 40),(R u71 Z318 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6713,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),Z4474,(R Z7482 u40 40),(R u76 Z480 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5425 u50 50) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z6064 u28 28),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3418,Z6823,Z3418,Z3418⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4716 u53 53) u117 117),(R Z7735 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1566,(R Z5549 u93 93),Z1566,Z1566⟩,⟨(R Z2453 u127 127),(R Z6298 u83 83),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3642,Z6931,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4086,Z7160,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5045 u50 50),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1791,(R Z5727 u38 38),Z1791,Z1791⟩,⟨(R u56 Z2885 56),(R Z6538 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4346 u50 50),(R Z7353 u28 28),(R u7 Z335 7)⟩,⟨Z1129,(R Z5338 u93 93),Z1129,Z1129⟩,⟨(R Z2079 u120 120),(R Z5855 u50 50),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3206 126),Z6737,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4546 u38 38),(R (R Z7578 u28 28) u83 83),(R u76 Z529 76)⟩,⟨(R Z1363 u28 28),(R Z5456 u38 38),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6128,Z2310,Z2310⟩,⟨Z3469,Z6848,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z707 7),Z4944,(R Z7758 u28 28),(R u7 Z707 7)⟩,⟨Z1633,(R (R (R Z5576 u50 50) u93 93) u127 127),Z1633,Z1633⟩,⟨(R u108 Z2498 108),Z6348,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3710,(R Z6969 u83 83),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z7042,(R u1 Z12 1)⟩,⟨Z754,(R (R (R Z4975 u53 53) u93 93) u117 117),(R Z7810 u40 40),Z754⟩,⟨(R u1 Z1669 1),(R (R Z5621 u53 53) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2612 u118 118),(R (R Z6410 u28 28) u83 83),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4218 u22 22),Z7200,(R u71 (R u65 Z221 65) 71)⟩,⟨Z935,(R Z5239 u22 22),Z935,Z935⟩,⟨(R Z1893 u38 38),(R Z5767 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2960 121),Z6600,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4402 u93 93),(R Z7415 u83 83),(R u1 Z402 1)⟩,⟨(R u56 Z1202 56),(R (R Z5378 u53 53) u117 117),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2145,(R Z5980 u83 83),Z2145,Z2145⟩,⟨Z3325,Z6773,Z3325,Z3325⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z4632,(R Z7621 u83 83),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u84 Z1431 84),(R Z5494 u50 50),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2390 126),(R Z6196 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z6884,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7090 u40 40),(R u65 Z28 65)⟩,⟨(R u76 Z791 76),(R (R Z4998 u53 53) u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1743,(R (R Z5648 u53 53) u117 117),Z1743,Z1743⟩,⟨(R (R Z2665 u83 83) u99 99),(R Z6448 u83 83),(R (R Z2665 u83 83) u99 99),(R (R Z2665 u83 83) u99 99)⟩⟩,⟨⟨Z294,Z4275,(R Z7254 u28 28),Z294⟩,⟨(R u84 (R Z1017 u83 83) 84),(R Z5285 u22 22),(R u84 (R Z1017 u83 83) 84),(R u84 (R Z1017 u83 83) 84)⟩,⟨Z1957,(R Z5796 u50 50),Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6664,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z461 u12 12),Z4450,(R Z7452 u28 28),(R Z461 u12 12)⟩,⟨(R u57 Z1250 57),(R Z5406 u50 50),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u44 44),Z6020,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,Z6800,Z3375,Z3375⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4679 u50 50) u53 53) u117 117),(R (R Z7692 u28 28) u40 40),(R Z646 u93 93)⟩,⟨(R u126 Z1542 126),(R Z5519 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2426,(R Z6256 u28 28),Z2426,Z2426⟩,⟨Z3596,Z6902,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R Z7136 u28 28),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z5027,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1764,(R (R Z5698 u53 53) u117 117),Z1764,Z1764⟩,⟨(R u56 Z2830 56),(R Z6508 u99 99),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4300 u53 53) u117 117),Z7298,(R u71 Z322 71)⟩,⟨Z1104,Z5319,Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z5831 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3105 108),(R Z6718 u83 83),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z484,Z4486,(R (R Z7524 u28 28) u99 99),Z484⟩,⟨Z1328,(R (R Z5430 u93 93) u127 127),Z1328,Z1328⟩,⟨(R u108 Z2279 108),Z6080,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3427,Z6831,Z3427,Z3427⟩⟩,⟨⟨Z687,(R (R Z4923 u22 22) u93 93),(R Z7740 u28 28),Z687⟩,⟨Z1585,(R Z5557 u93 93),Z1585,Z1585⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6308,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3649,Z6937,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4098 u50 50),(R Z7166 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5052 u53 53) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,(R Z5736 u38 38),Z1828,Z1828⟩,⟨(R u57 Z2941 57),(R Z6548 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4356 u53 53) u117 117),(R (R Z7357 u28 28) u40 40),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5344,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R Z5862 u50 50) u127 127),Z2083,Z2083⟩,⟨Z3231,Z6742,Z3231,Z3231⟩⟩,⟨⟨(R u76 Z573 76),Z4562,(R (R (R Z7590 u28 28) u83 83) u99 99),(R u76 Z573 76)⟩,⟨Z1374,(R (R Z5469 u53 53) u117 117),Z1374,Z1374⟩,⟨Z2325,(R Z6152 u40 40),Z2325,Z2325⟩,⟨Z3488,Z6854,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z716 7),Z4950,(R Z7767 u28 28),(R u7 Z716 7)⟩,⟨Z1640,(R (R (R (R Z5583 u53 53) u93 93) u117 117) u127 127),Z1640,Z1640⟩,⟨Z2507,Z6360,Z2507,Z2507⟩,⟨Z3716,(R Z6993 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7051,(R u1 Z16 1)⟩,⟨Z774,(R Z4980 u38 38),(R (R Z7824 u40 40) u99 99),Z774⟩,⟨(R u65 Z1692 65),(R (R Z5628 u53 53) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6418 u83 83),Z2620,Z2620⟩⟩,⟨⟨Z247,(R (R (R Z4239 u22 22) u53 53) u117 117),(R (R Z7217 u28 28) u83 83),Z247⟩,⟨(R Z942 u20 20),(R (R Z5260 u22 22) u38 38),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1899,(R Z5774 u50 50),Z1899,Z1899⟩,⟨(R u121 Z2964 121),Z6620,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4414 u93 93),(R Z7434 u28 28),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5388,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5990 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3335,Z6782,Z3335,Z3335⟩⟩,⟨⟨Z599,(R Z4647 u127 127),(R Z7630 u83 83),Z599⟩,⟨(R u76 Z1436 76),(R (R Z5499 u53 53) u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2401,(R Z6206 u99 99),Z2401,Z2401⟩,⟨Z3564,(R Z6888 u83 83),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R (R Z7100 u83 83) u99 99),(R u65 Z33 65)⟩,⟨(R u76 Z797 76),(R (R Z5011 u38 38) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1750,(R (R Z5668 u53 53) u117 117),Z1750,Z1750⟩,⟨Z2674,Z6464,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z304 7),Z4280,Z7262,(R u7 Z304 7)⟩,⟨(R u84 (R Z1021 u83 83) 84),(R Z5293 u22 22),(R u84 (R Z1021 u83 83) 84),(R u84 (R Z1021 u83 83) 84)⟩,⟨Z1968,(R (R Z5806 u50 50) u127 127),Z1968,Z1968⟩,⟨(R u121 Z3046 121),(R Z6680 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4456 u53 53) u117 117),Z7465,(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2221 108),Z6044,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3382,(R Z6810 u83 83),Z3382,Z3382⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4695 u53 53) u117 117),(R (R Z7713 u40 40) u99 99),(R Z651 u93 93)⟩,⟨Z1553,(R (R Z5532 u38 38) u93 93),Z1553,Z1553⟩,⟨Z2431,Z6272,Z2431,Z2431⟩,⟨Z3614,Z6909,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R Z7145 u99 99),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),Z5031,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R (R (R Z5713 u38 38) u53 53) u117 117),Z1771,Z1771⟩,⟨(R u56 Z2834 56),Z6522,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z327 71),Z4318,(R Z7313 u99 99),(R u71 Z327 71)⟩,⟨Z1114,Z5325,Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6725,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z493,(R (R Z4498 u53 53) u117 117),(R Z7534 u40 40),Z493⟩,⟨Z1339,Z5436,Z1339,Z1339⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6094,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3443,(R Z6839 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z695,(R Z4932 u22 22),(R Z7745 u28 28),Z695⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5562 u53 53) u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u108 Z2485 108),(R Z6322 u99 99),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3661,Z6944,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4107 u53 53) u117 117),Z7179,(R Z163 u12 12)⟩,⟨(R u84 Z901 84),(R Z5200 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z5748 u38 38) u53 53) u117 117),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6560 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4368 u127 127),(R Z7372 u40 40),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z5348 u53 53) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2099 57),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3302 126),Z6747,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4582,(R (R Z7595 u28 28) u83 83),(R u76 Z577 76)⟩,⟨Z1390,(R Z5475 u50 50),Z1390,Z1390⟩,⟨Z2339,Z6166,Z2339,Z2339⟩,⟨Z3498,Z6860,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R Z7779 u99 99),(R u7 Z723 7)⟩,⟨Z1649,(R Z5597 u127 127),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6368,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3733,(R Z6998 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7065,(R u65 Z20 65)⟩,⟨(R Z781 u12 12),Z4984,(R Z7835 u40 40),(R Z781 u12 12)⟩,⟨(R u65 Z1704 65),Z5633,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z6428 u83 83),Z2634,Z2634⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4254,Z7240,(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1009 84),(R Z5269 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1920 u117 117),(R (R Z5779 u53 53) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6634 u40 40) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z436,Z4422,Z7442,Z436⟩,⟨(R u84 Z1225 84),Z5395,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2175 108),Z5998,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3351,(R Z6786 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z609,Z4654,(R (R Z7645 u28 28) u99 99),Z609⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5508 u127 127),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2405,Z6224,Z2405,Z2405⟩,⟨Z3572,Z6892,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,Z7120,(R u1 Z37 1)⟩,⟨(R u76 Z802 76),Z5016,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1756,(R (R Z5676 u53 53) u117 117),Z1756,Z1756⟩,⟨(R u84 Z2696 84),Z6482,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4290 u50 50),(R (R Z7273 u40 40) u99 99),(R u7 Z314 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5301 u22 22) u50 50),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1976 u118 118),(R (R Z5812 u53 53) u117 117),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),Z6704,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z476,(R Z4466 u127 127),(R Z7471 u99 99),Z476⟩,⟨Z1288,(R Z5421 u93 93),Z1288,Z1288⟩,⟨(R u108 Z2269 108),(R Z6052 u83 83),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3388,(R Z6815 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4706 u127 127),(R Z7724 u40 40),Z657⟩,⟨Z1560,(R Z5543 u93 93),Z1560,Z1560⟩,⟨Z2449,Z6288,Z2449,Z2449⟩,⟨Z3619,Z6915,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4076,(R (R Z7153 u40 40) u99 99),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),(R (R Z5038 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,(R (R Z5719 u38 38) u50 50),Z1787,Z1787⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6530,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4330,(R Z7330 u83 83),(R u71 Z331 71)⟩,⟨(R Z1125 u118 118),(R Z5332 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2067,(R (R Z5848 u53 53) u117 117),Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z6732,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4518 u38 38),(R Z7559 u40 40),(R Z518 u12 12)⟩,⟨Z1355,(R Z5442 u127 127),Z1355,Z1355⟩,⟨(R u108 (R u76 Z2288 76) 108),(R Z6118 u83 83),(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3452,(R (R Z6843 u28 28) u40 40),Z3452,Z3452⟩⟩,⟨⟨Z702,(R Z4938 u93 93),(R (R Z7751 u28 28) u99 99),Z702⟩,⟨Z1614,(R Z5570 u93 93),Z1614,Z1614⟩,⟨Z2489,Z6338,Z2489,Z2489⟩,⟨Z3668,(R Z6963 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4190 u22 22),(R Z7189 u83 83),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z905 84),(R Z5213 u22 22),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1859 108),(R Z5755 u50 50),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2952 121),(R Z6568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4379 u38 38) u93 93),Z7387,(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z5359 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5960,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z6754 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4594,(R Z7603 u83 83),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u84 Z1422 84),(R Z5482 u50 50),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2346,Z6176,Z2346,Z2346⟩,⟨Z3505,(R Z6868 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4962 u53 53) u117 117),(R Z7789 u40 40),(R u71 Z739 71)⟩,⟨Z1654,(R (R (R Z5604 u38 38) u53 53) u117 117),Z1654,Z1654⟩,⟨(R u121 Z2548 121),Z6380,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,(R Z7020 u99 99),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,Z7038,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4969 u93 93),(R Z7802 u99 99),(R u71 Z748 71)⟩,⟨Z1659,Z5615,Z1659,Z1659⟩,⟨(R Z2608 u118 118),(R Z6404 u83 83),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4206 u22 22),(R Z7195 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨Z910,(R (R Z5225 u22 22) u93 93),Z910,Z910⟩,⟨(R u108 Z1864 108),Z5763,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4391 u93 93),(R Z7406 u40 40),(R u1 Z389 1)⟩,⟨(R Z1177 u83 83),(R Z5371 u38 38),(R Z1177 u83 83),(R Z1177 u83 83)⟩,⟨(R u121 Z2128 121),Z5972,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z6761,Z3322,Z3322⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4618 u127 127),(R (R (R Z7613 u40 40) u83 83) u99 99),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5489,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u126 Z2384 126),Z6190,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,Z6881,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7077 u40 40),(R u65 Z25 65)⟩,⟨Z787,(R Z4990 u127 127),Z787,Z787⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5641 u50 50),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R Z2662 u83 83) u99 99),(R Z6442 u83 83),(R (R Z2662 u83 83) u99 99),(R (R Z2662 u83 83) u99 99)⟩⟩,⟨⟨Z291,Z4267,(R (R Z7250 u28 28) u99 99),Z291⟩,⟨(R u84 Z1014 84),(R Z5277 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1952,(R Z5790 u50 50),Z1952,Z1952⟩,⟨(R u57 Z3022 57),(R Z6650 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z458,Z4440,(R (R Z7448 u28 28) u40 40),Z458⟩,⟨(R u57 Z1244 57),(R Z5402 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2204,(R Z6010 u40 40),Z2204,Z2204⟩,⟨Z3359,Z6795,Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z4670 u127 127),(R Z7680 u40 40),Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5514 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,(R Z6244 u83 83),Z2413,Z2413⟩,⟨Z3591,Z6898,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3919 u93 93),(R (R Z7130 u28 28) u99 99),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z5022,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z5693 u50 50),Z1761,Z1761⟩,⟨(R u84 Z2712 84),Z6498,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4297 u53 53) u117 117),(R Z7286 u40 40),(R u71 Z319 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5313 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5826 u50 50),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6714,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4476,(R (R Z7491 u28 28) u83 83),(R u76 Z481 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5426 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2276 108),Z6068,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3422,(R Z6824 u40 40),Z3422,Z3422⟩⟩,⟨⟨Z680,(R (R (R Z4719 u53 53) u117 117) u127 127),(R (R Z7736 u28 28) u40 40),Z680⟩,⟨Z1574,(R (R Z5550 u93 93) u127 127),Z1574,Z1574⟩,⟨Z2454,(R Z6300 u83 83),Z2454,Z2454⟩,⟨Z3644,(R Z6933 u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,Z7161,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5046 u50 50) u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1818,(R (R (R Z5728 u38 38) u53 53) u117 117),Z1818,Z1818⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z6542 u28 28) u99 99),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4350,(R Z7354 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R (R Z5339 u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u120 120),(R (R Z5856 u50 50) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3209 126),(R Z6738 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z535,(R (R Z4550 u38 38) u127 127),(R (R Z7583 u40 40) u83 83),Z535⟩,⟨(R Z1364 u28 28),(R (R (R Z5460 u38 38) u53 53) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6134,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3470,(R Z6849 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z710 7),Z4945,(R (R Z7760 u28 28) u40 40),(R u7 Z710 7)⟩,⟨Z1634,(R (R (R Z5577 u53 53) u93 93) u117 117),Z1634,Z1634⟩,⟨(R u108 Z2499 108),(R Z6352 u83 83),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3712,(R Z6982 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3773,Z7045,(R u1 Z13 1)⟩,⟨Z758,(R Z4977 u93 93),Z7815,Z758⟩,⟨(R u1 Z1672 1),Z5625,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R (R Z6412 u28 28) u83 83),Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4227 u22 22),(R Z7205 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z938 u20 20),(R (R (R Z5243 u22 22) u53 53) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1894 u38 38) u53 53),(R (R Z5770 u53 53) u117 117),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2961 121),(R Z6602 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4404 u93 93),(R (R Z7416 u83 83) u99 99),(R u65 Z415 65)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5380,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5984,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3326,(R Z6774 u40 40),Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z4636 u53 53) u117 117),(R Z7622 u83 83),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u76 Z1432 76),(R (R (R Z5495 u50 50) u53 53) u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u126 Z2391 126),Z6200,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,Z6885,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,Z7092,(R u65 Z30 65)⟩,⟨Z794,(R Z5001 u127 127),Z794,Z794⟩,⟨Z1744,(R (R (R Z5649 u53 53) u117 117) u127 127),Z1744,Z1744⟩,⟨Z2666,Z6452,Z2666,Z2666⟩⟩,⟨⟨Z295,Z4276,(R Z7255 u28 28),Z295⟩,⟨(R u84 (R Z1018 u83 83) 84),(R Z5287 u22 22),(R u84 (R Z1018 u83 83) 84),(R u84 (R Z1018 u83 83) 84)⟩,⟨Z1961,(R Z5801 u127 127),Z1961,Z1961⟩,⟨(R u57 Z3032 57),Z6666,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4452,(R Z7456 u40 40),(R Z462 u12 12)⟩,⟨(R u57 Z1254 57),(R (R Z5407 u50 50) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2213 u44 44),Z6022,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,(R Z6807 u83 83),Z3376,Z3376⟩⟩,⟨⟨Z647,(R (R (R Z4680 u50 50) u53 53) u117 117),Z7704,Z647⟩,⟨(R u126 Z1544 126),(R (R Z5520 u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2427,Z6260,Z2427,Z2427⟩,⟨Z3609,(R Z6904 u83 83),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3967,(R Z7138 u99 99),(R u65 Z62 65)⟩,⟨(R u1 Z825 1),(R Z5028 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1767,(R (R Z5703 u53 53) u117 117),Z1767,Z1767⟩,⟨(R u56 Z2831 56),Z6512,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4306,(R Z7300 u99 99),(R u71 Z324 71)⟩,⟨Z1105,Z5320,Z1105,Z1105⟩,⟨(R u71 Z2012 71),(R (R Z5833 u53 53) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3114 108),Z6719,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z485,Z4488,(R (R Z7526 u28 28) u40 40),Z485⟩,⟨Z1336,Z5431,Z1336,Z1336⟩,⟨(R u108 Z2280 108),(R Z6084 u40 40),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3428,Z6833,Z3428,Z3428⟩⟩,⟨⟨Z689,(R Z4928 u22 22),(R (R Z7741 u28 28) u99 99),Z689⟩,⟨(R Z1600 u93 93),(R (R Z5558 u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6310 u28 28),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3651,(R Z6939 u99 99),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4100 u50 50),Z7170,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R (R (R Z5053 u53 53) u117 117) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1834,Z1834⟩,⟨(R u57 Z2945 57),(R (R Z6550 u28 28) u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4362,(R Z7359 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z5345,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R (R Z5864 u53 53) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6743 u40 40),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4566 u50 50),(R (R Z7591 u28 28) u83 83),(R u76 Z574 76)⟩,⟨Z1379,(R Z5472 u127 127),Z1379,Z1379⟩,⟨Z2330,Z6158,Z2330,Z2330⟩,⟨Z3489,Z6855,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R Z4951 u127 127),(R Z7768 u28 28),(R u7 Z719 7)⟩,⟨Z1641,(R (R Z5586 u93 93) u127 127),Z1641,Z1641⟩,⟨(R u57 Z2521 57),(R Z6362 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3718,(R (R Z6994 u28 28) u99 99),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R Z7058 u28 28),(R u1 Z17 1)⟩,⟨Z778,Z4981,(R (R Z7825 u40 40) u99 99),Z778⟩,⟨(R u65 Z1694 65),Z5630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z6420 u83 83),Z2623,Z2623⟩⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4240 u22 22) u53 53) u117 117),(R Z7219 u83 83),(R Z268 u22 22)⟩,⟨Z943,(R (R (R Z5262 u22 22) u38 38) u50 50),Z943,Z943⟩,⟨Z1902,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1902,Z1902⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6622,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4416 u93 93),Z7436,(R u65 Z424 65)⟩,⟨(R u84 Z1219 84),(R Z5391 u50 50),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2164 108),(R Z5992 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3337,(R Z6783 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z602,(R Z4648 u127 127),(R Z7631 u83 83),Z602⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5502 u127 127),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2402,(R Z6208 u99 99),Z2402,Z2402⟩,⟨Z3566,Z6889,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R (R Z7102 u40 40) u83 83),(R u65 Z34 65)⟩,⟨Z798,Z5012,Z798,Z798⟩,⟨Z1752,(R Z5671 u127 127),Z1752,Z1752⟩,⟨(R u56 Z2683 56),(R Z6468 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4283,(R Z7267 u40 40),(R u7 Z305 7)⟩,⟨Z1023,(R (R (R Z5294 u22 22) u53 53) u117 117),Z1023,Z1023⟩,⟨(R Z1971 u118 118),(R (R Z5807 u53 53) u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3047 121),(R Z6682 u40 40),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z470 76),Z4461,Z7466,(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),(R Z5417 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2222 108),Z6046,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3384,(R (R Z6811 u83 83) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z652,(R (R Z4696 u53 53) u117 117),(R Z7716 u99 99),Z652⟩,⟨Z1554,(R (R (R Z5536 u38 38) u50 50) u93 93),Z1554,Z1554⟩,⟨Z2438,(R Z6276 u40 40),Z2438,Z2438⟩,⟨Z3615,Z6911,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R Z7147 u40 40),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R (R Z5032 u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5715 u38 38),Z1773,Z1773⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6524,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4320,(R (R Z7322 u28 28) u83 83),(R u71 Z328 71)⟩,⟨Z1116,(R Z5326 u127 127),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5841 u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3195 126),(R Z6726 u40 40),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4506,Z7538,(R Z514 u12 12)⟩,⟨Z1340,(R Z5437 u50 50),Z1340,Z1340⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6100,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3445,(R Z6840 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z699,(R (R (R Z4933 u22 22) u53 53) u117 117),(R Z7746 u28 28),Z699⟩,⟨(R Z1604 u127 127),(R Z5564 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u108 Z2486 108),(R Z6324 u99 99),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3663,(R Z6946 u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4108 u53 53) u117 117),Z7180,(R Z164 u20 20)⟩,⟨(R u84 Z902 84),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 Z1855 108),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2949 121),(R Z6562 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4372 u93 93),(R Z7377 u99 99),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z5350,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5954,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3303 126),Z6748,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4586 u127 127),(R (R Z7596 u28 28) u83 83),(R u76 Z578 76)⟩,⟨(R Z1391 u83 83),(R (R Z5477 u53 53) u117 117),(R Z1391 u83 83),(R Z1391 u83 83)⟩,⟨Z2342,Z6168,Z2342,Z2342⟩,⟨Z3500,(R (R Z6864 u40 40) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),Z4959,(R Z7780 u99 99),(R u7 Z725 7)⟩,⟨Z1650,(R Z5598 u38 38),Z1650,Z1650⟩,⟨(R u121 Z2541 121),Z6370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3735,(R Z6999 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3839,Z7066,(R u65 Z21 65)⟩,⟨Z782,(R Z4985 u50 50),Z7842,Z782⟩,⟨(R Z1706 u99 99),(R (R Z5634 u53 53) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2635,(R (R Z6430 u40 40) u83 83),Z2635,Z2635⟩⟩,⟨⟨Z287,Z4256,(R Z7243 u40 40),Z287⟩,⟨(R u84 Z1010 84),(R Z5272 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1921 u117 117),(R (R Z5784 u53 53) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3018,(R (R Z6636 u40 40) u99 99),Z3018,Z3018⟩⟩,⟨⟨Z440,Z4424,(R Z7444 u28 28),Z440⟩,⟨(R Z1232 u120 120),(R Z5396 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2177 108),(R Z6002 u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3352,Z6787,Z3352,Z3352⟩⟩,⟨⟨Z615,(R (R Z4658 u53 53) u117 117),(R (R Z7647 u28 28) u40 40),Z615⟩,⟨Z1461,(R Z5509 u93 93),Z1461,Z1461⟩,⟨Z2406,Z6226,Z2406,Z2406⟩,⟨Z3574,Z6893,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R Z7121 u99 99),(R u1 Z38 1)⟩,⟨(R u76 Z803 76),(R (R Z5017 u53 53) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1757,(R Z5679 u127 127),Z1757,Z1757⟩,⟨(R u84 Z2701 84),Z6484,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4291 u50 50),(R Z7275 u99 99),(R u7 Z315 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R (R Z5302 u22 22) u50 50) u127 127),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1977,(R Z5817 u50 50),Z1977,Z1977⟩,⟨(R u121 Z3060 121),Z6708,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4467 u127 127),(R Z7472 u99 99),(R u76 Z477 76)⟩,⟨Z1296,(R Z5422 u93 93),Z1296,Z1296⟩,⟨(R u108 Z2270 108),Z6056,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3390,(R Z6816 u83 83),Z3390,Z3390⟩⟩,⟨⟨Z663,(R Z4708 u127 127),(R Z7725 u40 40),Z663⟩,⟨Z1562,(R Z5544 u93 93),Z1562,Z1562⟩,⟨(R Z2450 u127 127),Z6292,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3620,(R Z6922 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4078 u38 38),(R Z7155 u99 99),(R u65 Z71 65)⟩,⟨(R Z859 u83 83),(R Z5041 u127 127),(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1788,(R (R (R Z5721 u38 38) u53 53) u117 117),Z1788,Z1788⟩,⟨(R (R Z2876 u120 120) u127 127),Z6532,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4334,(R Z7333 u28 28),(R u71 Z332 71)⟩,⟨(R Z1126 u118 118),(R Z5333 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2071,(R (R (R Z5849 u53 53) u117 117) u127 127),Z2071,Z2071⟩,⟨(R u126 Z3202 126),Z6733,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z519,(R (R Z4529 u38 38) u50 50),(R (R Z7568 u28 28) u83 83),Z519⟩,⟨Z1358,(R (R Z5450 u53 53) u117 117),Z1358,Z1358⟩,⟨(R u108 Z2289 108),(R Z6120 u83 83),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3454,(R Z6845 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z703,Z4939,(R (R Z7752 u28 28) u99 99),Z703⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5572 u50 50) u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2491 108),Z6340,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3670,(R Z6965 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4194 u22 22),Z7191,(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z906 84),(R Z5214 u22 22),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1860,(R (R Z5757 u53 53) u117 117),Z1860,Z1860⟩,⟨(R u121 Z2953 121),Z6572,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4382 u93 93),Z7396,(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R Z5362 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z5962,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4595,(R Z7604 u83 83),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u76 Z1423 76),Z5483,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2347,Z6178,Z2347,Z2347⟩,⟨Z3506,(R Z6869 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z740 71),Z4964,(R Z7790 u40 40),(R u71 Z740 71)⟩,⟨Z1655,(R Z5606 u38 38),Z1655,Z1655⟩,⟨(R Z2556 u117 117),(R Z6382 u40 40),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3756,(R Z7028 u40 40),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,Z7039,(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4971 u93 93),(R Z7803 u40 40),(R u71 Z749 71)⟩,⟨(R u1 Z1663 1),(R Z5616 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2610,(R Z6406 u83 83),Z2610,Z2610⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4212 u22 22) u38 38),(R Z7197 u40 40),(R u7 (R u1 Z206 1) 7)⟩,⟨Z915,(R (R Z5227 u22 22) u93 93),Z915,Z915⟩,⟨(R Z1867 u99 99),(R (R Z5764 u53 53) u117 117),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u121 Z2958 121),Z6594,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4394 u93 93),Z7409,(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5372 u38 38) u127 127),Z1182,Z1182⟩,⟨Z2131,Z5974,Z2131,Z2131⟩,⟨Z3323,Z6764,Z3323,Z3323⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4623,(R (R Z7615 u83 83) u99 99),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u84 Z1429 84),(R (R Z5490 u53 53) u117 117),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2386 126),Z6192,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z6882,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7079,(R u65 Z26 65)⟩,⟨Z788,Z4992,Z788,Z788⟩,⟨Z1739,(R (R Z5642 u50 50) u127 127),Z1739,Z1739⟩,⟨(R (R Z2663 u83 83) u99 99),(R Z6444 u83 83),(R (R Z2663 u83 83) u99 99),(R (R Z2663 u83 83) u99 99)⟩⟩,⟨⟨Z292,Z4268,(R Z7251 u28 28),Z292⟩,⟨(R u84 Z1015 84),(R (R Z5279 u22 22) u50 50),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1954,(R (R Z5792 u53 53) u117 117),Z1954,Z1954⟩,⟨(R u57 Z3029 57),(R Z6652 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z459,Z4441,(R Z7450 u28 28),Z459⟩,⟨(R u57 Z1245 57),(R Z5403 u50 50),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z6012 u40 40),Z2207,Z2207⟩,⟨Z3372,(R Z6796 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z629,(R Z4674 u50 50),(R Z7689 u28 28),Z629⟩,⟨(R u126 Z1539 126),(R (R Z5515 u50 50) u93 93),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2418,Z6248,Z2418,Z2418⟩,⟨Z3593,Z6899,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3923,(R (R Z7132 u28 28) u40 40),(R u1 Z43 1)⟩,⟨(R u1 Z819 1),(R Z5023 u50 50),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1762,(R (R (R Z5694 u50 50) u53 53) u117 117),Z1762,Z1762⟩,⟨(R Z2713 u120 120),Z6500,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4298 u53 53) u117 117),Z7290,(R u71 Z320 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5314,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5827 u50 50) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6715,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z482 76),Z4478,(R Z7517 u40 40),(R u76 Z482 76)⟩,⟨Z1322,(R (R (R Z5427 u53 53) u93 93) u117 117),Z1322,Z1322⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6074 u99 99),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3424,(R Z6829 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z684,(R (R (R Z4720 u53 53) u117 117) u127 127),(R Z7738 u28 28),Z684⟩,⟨Z1578,(R Z5551 u93 93),Z1578,Z1578⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6304,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3645,Z6935,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R Z7164 u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z890 u20 20) u22 22) u50 50),(R (R Z5047 u53 53) u117 117),(R (R (R Z890 u20 20) u22 22) u50 50),(R (R (R Z890 u20 20) u22 22) u50 50)⟩,⟨Z1821,(R Z5730 u38 38),Z1821,Z1821⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z6544 u28 28) u99 99),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4352,(R (R Z7355 u28 28) u99 99),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5340,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),(R (R (R Z5858 u50 50) u53 53) u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6740,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z538,Z4554,(R (R Z7588 u28 28) u83 83),Z538⟩,⟨(R Z1365 u28 28),Z5466,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6136,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3471,Z6850,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z713 7),(R Z4946 u50 50),(R (R Z7761 u28 28) u40 40),(R u7 Z713 7)⟩,⟨Z1637,(R (R Z5580 u93 93) u127 127),Z1637,Z1637⟩,⟨Z2500,Z6356,Z2500,Z2500⟩,⟨Z3713,Z6989,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R Z7046 u99 99),(R u1 Z14 1)⟩,⟨Z768,(R (R Z4978 u93 93) u127 127),(R Z7821 u99 99),Z768⟩,⟨(R u1 Z1674 1),(R Z5626 u50 50),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2617,(R Z6414 u83 83),Z2617,Z2617⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4230 u22 22) u50 50),(R Z7210 u40 40),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z940 u20 20),(R (R Z5252 u22 22) u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1897 u53 53),Z5772,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2962 121),(R Z6604 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4407 u53 53) u93 93) u117 117),(R (R Z7418 u40 40) u83 83),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5384 u50 50),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5986,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3327,Z6779,Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4642,(R (R Z7624 u40 40) u83 83),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5497 u50 50),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u126 Z2393 126),Z6202,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z6886,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R (R Z7097 u28 28) u83 83),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5008 u38 38) u53 53) u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1746,(R Z5652 u127 127),Z1746,Z1746⟩,⟨(R u56 Z2671 56),(R Z6456 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨Z296,Z4278,(R Z7256 u28 28),Z296⟩,⟨(R u84 (R Z1019 u83 83) 84),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u84 (R Z1019 u83 83) 84),(R u84 (R Z1019 u83 83) 84)⟩,⟨Z1963,(R Z5802 u50 50),Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z6668,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4454 u53 53) u117 117),(R Z7461 u99 99),(R Z464 u12 12)⟩,⟨(R u121 Z1265 121),(R (R Z5408 u53 53) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2216 108),Z6028,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3378,(R (R Z6808 u28 28) u83 83),Z3378,Z3378⟩⟩,⟨⟨(R Z649 u93 93),(R Z4686 u50 50),(R Z7707 u40 40),(R Z649 u93 93)⟩,⟨(R u126 Z1545 126),(R (R (R Z5528 u53 53) u93 93) u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2428,(R Z6266 u99 99),Z2428,Z2428⟩,⟨Z3610,Z6906,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4055 u22 22),(R Z7140 u40 40),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),Z5029,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,(R (R (R Z5704 u53 53) u117 117) u127 127),Z1768,Z1768⟩,⟨(R u56 Z2832 56),(R Z6514 u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4310 u127 127),(R Z7302 u40 40),(R u71 Z325 71)⟩,⟨Z1108,(R Z5321 u50 50),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R (R (R Z5834 u53 53) u117 117) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3117 108),Z6720,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z486,(R Z4490 u50 50),(R Z7529 u28 28),Z486⟩,⟨Z1337,Z5433,Z1337,Z1337⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6090,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3430,(R Z6834 u40 40),Z3430,Z3430⟩⟩,⟨⟨Z692,(R Z4929 u22 22),(R Z7742 u28 28),Z692⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5559 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u108 Z2481 108),(R Z6312 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3653,(R Z6941 u40 40),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z141,Z4104,Z7173,Z141⟩,⟨Z897,(R Z5056 u127 127),Z897,Z897⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R (R Z5742 u38 38) u50 50) u127 127),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u57 Z2946 57),(R (R Z6552 u28 28) u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4364,Z7369,(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5346 u50 50),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z5865 u53 53) u117 117) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6745,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4574 u53 53) u117 117),(R (R (R Z7592 u28 28) u40 40) u83 83),(R u76 Z575 76)⟩,⟨(R Z1388 u83 83),Z5473,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨Z3491,Z6857,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z720 7),(R Z4952 u93 93),(R Z7771 u40 40),(R u7 Z720 7)⟩,⟨Z1643,Z5591,Z1643,Z1643⟩,⟨(R u57 Z2522 57),(R Z6364 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3719,(R Z6995 u28 28),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7059,(R u1 Z18 1)⟩,⟨(R Z779 u12 12),Z4982,(R Z7830 u99 99),(R Z779 u12 12)⟩,⟨(R u65 Z1695 65),(R Z5631 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R (R Z6422 u83 83) u99 99),Z2629,Z2629⟩⟩,⟨⟨(R Z269 u38 38),(R Z4246 u22 22),(R (R Z7222 u40 40) u83 83),(R Z269 u38 38)⟩,⟨(R u84 Z1007 84),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1908,(R Z5777 u50 50),Z1908,Z1908⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6628,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4418 u93 93) u127 127),(R Z7437 u99 99),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z5392,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2171,Z5994,Z2171,Z2171⟩,⟨Z3339,Z6784,Z3339,Z3339⟩⟩,⟨⟨Z605,(R Z4649 u50 50),(R Z7636 u99 99),Z605⟩,⟨(R u84 Z1438 84),(R (R Z5504 u53 53) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2403,Z6212,Z2403,Z2403⟩,⟨Z3569,Z6890,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7104 u83 83),Z35⟩,⟨Z800,Z5013,Z800,Z800⟩,⟨Z1754,Z5672,Z1754,Z1754⟩,⟨Z2694,Z6472,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z306 7),Z4284,Z7269,(R u7 Z306 7)⟩,⟨Z1034,(R (R Z5298 u22 22) u50 50),Z1034,Z1034⟩,⟨(R Z1974 u118 118),Z5809,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),(R Z6688 u40 40),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z472,Z4462,(R Z7468 u99 99),Z472⟩,⟨(R u121 Z1277 121),(R Z5418 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2225 108),Z6048,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3385,(R Z6812 u83 83),Z3385,Z3385⟩⟩,⟨⟨Z653,Z4702,(R Z7717 u99 99),Z653⟩,⟨Z1555,(R (R (R (R Z5538 u38 38) u53 53) u93 93) u117 117),Z1555,Z1555⟩,⟨Z2440,Z6282,Z2440,Z2440⟩,⟨Z3616,(R Z6912 u40 40),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,Z7149,(R u65 Z68 65)⟩,⟨(R u65 Z847 65),(R Z5035 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R (R Z5716 u38 38) u127 127),Z1779,Z1779⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6526,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4322,(R (R Z7325 u83 83) u99 99),(R u71 Z329 71)⟩,⟨Z1119,(R Z5327 u93 93),Z1119,Z1119⟩,⟨(R Z2024 u99 99),(R (R Z5842 u50 50) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3198 126),Z6728,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4510 u127 127),(R Z7541 u40 40),(R Z515 u12 12)⟩,⟨Z1341,(R (R Z5439 u53 53) u117 117),Z1341,Z1341⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6102,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3446,(R (R Z6841 u28 28) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z700,(R Z4935 u22 22),(R (R Z7748 u28 28) u99 99),Z700⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5565 u93 93) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u108 Z2487 108),Z6328,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3665,(R Z6954 u40 40),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4114,(R Z7181 u99 99),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z903 84),(R Z5206 u22 22),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1856,(R (R Z5752 u38 38) u127 127),Z1856,Z1856⟩,⟨(R u121 Z2950 121),(R Z6564 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4374 u93 93),(R (R Z7378 u40 40) u99 99),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5351 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),Z5956,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),Z6749,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4590,(R (R Z7598 u83 83) u99 99),(R u108 (R u76 Z579 76) 108)⟩,⟨(R Z1392 u83 83),(R Z5480 u127 127),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨Z2344,Z6172,Z2344,Z2344⟩,⟨Z3501,(R Z6866 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),(R Z4960 u50 50),(R Z7781 u99 99),(R u71 Z733 71)⟩,⟨Z1652,(R Z5601 u38 38),Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R Z6374 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3737,(R Z7000 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R Z7072 u28 28),(R u65 Z22 65)⟩,⟨(R Z783 u12 12),Z4986,Z7852,(R Z783 u12 12)⟩,⟨Z1712,Z5636,Z1712,Z1712⟩,⟨Z2637,(R (R Z6432 u40 40) u83 83),Z2637,Z2637⟩⟩,⟨⟨Z288,(R Z4260 u93 93),Z7246,Z288⟩,⟨(R u84 Z1011 84),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z5785 u53 53) u117 117) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3019 57),(R Z6644 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z446,Z4430,(R Z7445 u28 28),Z446⟩,⟨Z1235,(R Z5397 u50 50),Z1235,Z1235⟩,⟨Z2180,(R Z6004 u99 99),Z2180,Z2180⟩,⟨Z3353,(R Z6788 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z618,(R (R Z4659 u53 53) u117 117),(R Z7651 u28 28),Z618⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5511 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,Z6232,Z2407,Z2407⟩,⟨Z3575,(R Z6894 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7123 u40 40),(R u1 Z39 1)⟩,⟨Z808,Z5019,Z808,Z808⟩,⟨Z1758,Z5680,Z1758,Z1758⟩,⟨(R u84 Z2702 84),Z6492,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4292 u50 50),(R Z7278 u40 40),(R u7 Z316 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5303 u22 22) u53 53) u117 117),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),(R (R Z5819 u53 53) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3069 u127 127),Z6710,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4468 u127 127),(R Z7474 u40 40),(R u76 Z478 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5423 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2271 108),Z6060,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3413,(R Z6817 u83 83),Z3413,Z3413⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4713 u53 53) u117 117),(R Z7733 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1563,(R (R Z5545 u50 50) u93 93),Z1563,Z1563⟩,⟨(R Z2451 u127 127),Z6294,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3632,Z6923,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,(R Z4079 u38 38),(R Z7156 u99 99),Z87⟩,⟨Z864,(R Z5042 u50 50),Z864,Z864⟩,⟨Z1789,(R Z5725 u38 38),Z1789,Z1789⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6534 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4340,(R Z7336 u99 99),(R u71 Z333 71)⟩,⟨(R Z1127 u118 118),(R (R Z5334 u50 50) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2077 u120 120),(R Z5852 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3203 126),Z6734,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4530 u38 38) u50 50),(R (R Z7571 u83 83) u99 99),(R u76 Z522 76)⟩,⟨Z1360,Z5452,Z1360,Z1360⟩,⟨Z2295,Z6124,Z2295,Z2295⟩,⟨Z3456,(R Z6846 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z704,Z4940,(R (R Z7753 u28 28) u99 99),Z704⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R (R Z5573 u50 50) u53 53) u93 93) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6342,Z2495,Z2495⟩,⟨Z3707,(R (R Z6966 u40 40) u83 83),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4196 u22 22),(R Z7192 u28 28),(R u84 (R u76 Z187 76) 84)⟩,⟨Z907,(R (R (R Z5218 u22 22) u53 53) u117 117),Z907,Z907⟩,⟨(R u108 Z1861 108),Z5759,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u121 Z2954 121),(R Z6576 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4383 u93 93),Z7400,(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R Z5365 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),Z5964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R Z6757 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z583 76),(R Z4598 u50 50),(R (R Z7607 u40 40) u83 83),(R u76 Z583 76)⟩,⟨(R u84 Z1425 84),(R (R Z5484 u53 53) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2377 126),(R Z6182 u83 83),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,(R Z6875 u40 40),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R Z4965 u127 127),Z7795,(R u71 Z742 71)⟩,⟨Z1656,Z5609,Z1656,Z1656⟩,⟨Z2589,Z6390,Z2589,Z2589⟩,⟨Z3757,(R Z7029 u40 40),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R Z7040 u83 83),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z4973 u50 50) u93 93),(R Z7809 u40 40),(R u71 Z751 71)⟩,⟨(R u1 Z1666 1),Z5617,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z6408 u83 83),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4214 u22 22),Z7199,(R u7 (R u1 Z207 1) 7)⟩,⟨Z928,(R (R (R (R Z5231 u22 22) u53 53) u93 93) u117 117),Z928,Z928⟩,⟨Z1871,Z5766,Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6596,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4399 u50 50) u93 93),(R (R Z7413 u28 28) u83 83),(R u1 Z398 1)⟩,⟨(R u56 Z1191 56),Z5374,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2136,(R Z5978 u83 83),Z2136,Z2136⟩,⟨Z3324,(R Z6769 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z589 76),Z4630,(R (R Z7618 u40 40) u83 83),(R u76 Z589 76)⟩,⟨(R u76 Z1430 76),Z5492,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2388 126),(R Z6194 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z6883,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3862,Z7080,(R u65 Z27 65)⟩,⟨(R u76 Z790 76),Z4995,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1741,(R (R Z5643 u53 53) u117 117),Z1741,Z1741⟩,⟨(R (R Z2664 u83 83) u99 99),(R Z6446 u83 83),(R (R Z2664 u83 83) u99 99),(R (R Z2664 u83 83) u99 99)⟩⟩,⟨⟨Z293,Z4274,(R (R Z7252 u28 28) u40 40),Z293⟩,⟨(R u84 Z1016 84),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1955,Z5794,Z1955,Z1955⟩,⟨(R u57 Z3030 57),(R Z6656 u40 40),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z460,Z4444,(R Z7451 u28 28),Z460⟩,⟨(R u57 Z1248 57),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u44 44),Z6018,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,Z6797,Z3373,Z3373⟩⟩,⟨⟨Z632,(R (R (R Z4677 u50 50) u53 53) u117 117),(R (R Z7690 u28 28) u99 99),Z632⟩,⟨(R u126 Z1541 126),(R (R (R Z5517 u53 53) u93 93) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,Z6252,Z2423,Z2423⟩,⟨Z3595,Z6900,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3931 u38 38),(R Z7135 u28 28),(R u1 Z44 1)⟩,⟨(R u1 Z821 1),(R (R Z5025 u53 53) u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1763,(R Z5696 u50 50),Z1763,Z1763⟩,⟨Z2825,Z6504,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4299 u53 53) u117 117),(R Z7297 u28 28),(R u71 Z321 71)⟩,⟨Z1103,Z5317,Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5828 u53 53) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6716,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z483,Z4482,(R Z7522 u28 28),Z483⟩,⟨Z1326,(R Z5429 u93 93),Z1326,Z1326⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6076 u99 99),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3425,Z6830,Z3425,Z3425⟩⟩,⟨⟨Z686,(R Z4730 u127 127),(R Z7739 u28 28),Z686⟩,⟨Z1584,(R (R Z5553 u50 50) u93 93),Z1584,Z1584⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6306,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3647,(R Z6936 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R Z7165 u40 40),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R Z5050 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1822,(R (R (R Z5734 u38 38) u53 53) u117 117),Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z6546 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4354 u53 53) u117 117),(R Z7356 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z5341 u38 38),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u120 120),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3228,(R Z6741 u99 99),Z3228,Z3228⟩⟩,⟨⟨Z545,Z4555,(R (R Z7589 u28 28) u83 83),Z545⟩,⟨Z1373,(R Z5467 u50 50),Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6142 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3472,(R Z6851 u40 40),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4948 u53 53) u117 117),(R (R Z7762 u28 28) u40 40),(R u7 Z714 7)⟩,⟨Z1638,(R (R (R Z5582 u53 53) u93 93) u117 117),Z1638,Z1638⟩,⟨Z2504,Z6358,Z2504,Z2504⟩,⟨Z3715,(R Z6992 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R Z7048 u40 40),(R u1 Z15 1)⟩,⟨Z773,Z4979,(R Z7822 u99 99),Z773⟩,⟨(R u1 Z1675 1),Z5627,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2619,(R Z6416 u83 83),Z2619,Z2619⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4232 u22 22) u50 50),Z7212,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z941 u20 20),(R (R (R Z5254 u22 22) u53 53) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1898,(R Z5773 u127 127),Z1898,Z1898⟩,⟨(R u121 Z2963 121),(R Z6612 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4408 u53 53) u93 93) u117 117),(R Z7420 u83 83),(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5386 u53 53) u117 117),Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),Z5988,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3333,(R Z6780 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z593 76),(R Z4646 u127 127),(R (R Z7625 u40 40) u83 83),(R u76 Z593 76)⟩,⟨(R u84 Z1435 84),(R (R Z5498 u50 50) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2394 126),Z6204,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,Z6887,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R Z7099 u83 83),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),(R Z5010 u38 38),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1749,(R (R (R Z5659 u38 38) u53 53) u117 117),Z1749,Z1749⟩,⟨(R u56 Z2672 56),Z6460,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4279,(R Z7258 u99 99),(R u7 Z302 7)⟩,⟨(R u84 (R Z1020 u83 83) 84),(R Z5290 u22 22),(R u84 (R Z1020 u83 83) 84),(R u84 (R Z1020 u83 83) 84)⟩,⟨Z1965,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1965,Z1965⟩,⟨(R u57 Z3034 57),Z6672,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4455 u53 53) u117 117),(R Z7463 u40 40),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),(R (R Z5413 u53 53) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2219 108),Z6036,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3380,(R Z6809 u83 83),Z3380,Z3380⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4690 u50 50) u127 127),Z7709,(R Z650 u93 93)⟩,⟨(R u126 Z1546 126),(R (R Z5531 u93 93) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2429,(R Z6268 u99 99),Z2429,Z2429⟩,⟨Z3613,(R Z6907 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4056 u22 22),Z7144,(R u65 Z65 65)⟩,⟨(R u1 Z830 1),(R Z5030 u50 50),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1770,(R (R Z5711 u38 38) u50 50),Z1770,Z1770⟩,⟨(R u56 Z2833 56),(R Z6516 u40 40),(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4316 u93 93),(R Z7310 u28 28),(R u71 Z326 71)⟩,⟨Z1110,(R (R Z5323 u53 53) u117 117),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z5838 u50 50),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3119,(R Z6721 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z491,Z4494,(R Z7530 u28 28),Z491⟩,⟨Z1338,Z5435,Z1338,Z1338⟩,⟨(R u108 Z2282 108),Z6092,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3441,Z6837,Z3441,Z3441⟩⟩,⟨⟨Z693,(R (R Z4931 u22 22) u50 50),(R (R Z7743 u28 28) u40 40),Z693⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5561 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2482,Z6316,Z2482,Z2482⟩,⟨Z3656,Z6943,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4106 u53 53) u117 117),(R Z7178 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨Z899,(R Z5196 u22 22),Z899,Z899⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5743 u38 38) u53 53) u117 117),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u57 Z2947 57),(R Z6558 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4366 u127 127),(R Z7370 u99 99),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z5347,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5868 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6746,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z4575 u53 53) u117 117),(R (R Z7594 u28 28) u83 83),(R u108 (R u76 Z576 76) 108)⟩,⟨(R Z1389 u83 83),Z5474,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2336,Z6164,Z2336,Z2336⟩,⟨Z3495,(R Z6858 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z722 7),Z4953,(R (R Z7777 u40 40) u99 99),(R u7 Z722 7)⟩,⟨Z1646,(R (R Z5594 u53 53) u117 117),Z1646,Z1646⟩,⟨(R (R Z2530 u50 50) u53 53),Z6366,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3722,(R (R Z6996 u28 28) u40 40),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7061 u99 99),(R u65 Z19 65)⟩,⟨(R Z780 u12 12),Z4983,(R Z7831 u99 99),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R Z5632 u50 50),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R (R Z6424 u83 83) u99 99),Z2632,Z2632⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4248 u22 22),(R Z7224 u83 83),(R (R Z270 u22 22) u38 38)⟩,⟨(R u84 Z1008 84),(R Z5268 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1919,(R (R Z5778 u50 50) u127 127),Z1919,Z1919⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6632 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4420 u93 93) u127 127),(R Z7439 u40 40),(R u65 Z431 65)⟩,⟨Z1222,(R (R Z5393 u53 53) u117 117),Z1222,Z1222⟩,⟨(R u108 Z2173 108),Z5996,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3341,Z6785,Z3341,Z3341⟩⟩,⟨⟨Z606,(R Z4650 u50 50),(R Z7643 u28 28),Z606⟩,⟨(R u76 Z1439 76),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2404,(R Z6216 u40 40),Z2404,Z2404⟩,⟨Z3570,(R Z6891 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R Z7105 u83 83),(R u1 Z36 1)⟩,⟨(R u76 Z801 76),Z5014,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1755,Z5673,Z1755,Z1755⟩,⟨Z2695,(R Z6476 u40 40),Z2695,Z2695⟩⟩,⟨⟨(R u7 Z312 7),Z4288,Z7270,(R u7 Z312 7)⟩,⟨(R Z1044 u22 22),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1975 u118 118),(R Z5810 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),Z6702,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z473,Z4464,(R (R Z7469 u40 40) u99 99),Z473⟩,⟨(R Z1282 u93 93),(R Z5419 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2241 u99 99),(R Z6050 u83 83),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3386,(R (R Z6813 u40 40) u83 83),Z3386,Z3386⟩⟩,⟨⟨Z654,Z4704,(R Z7718 u40 40),Z654⟩,⟨Z1557,(R (R Z5540 u38 38) u93 93),Z1557,Z1557⟩,⟨(R Z2448 u127 127),Z6284,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3618,Z6914,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,Z7150,(R u65 Z69 65)⟩,⟨(R u65 Z854 65),(R Z5036 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R Z5717 u38 38),Z1782,Z1782⟩,⟨(R (R Z2874 u117 117) u120 120),Z6528,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4326 u38 38),(R (R Z7327 u40 40) u83 83),(R u71 Z330 71)⟩,⟨(R Z1124 u118 118),(R (R Z5329 u38 38) u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2058,(R Z5846 u127 127),Z2058,Z2058⟩,⟨(R u126 Z3199 126),Z6731,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4512 u127 127),(R Z7551 u99 99),(R Z517 u12 12)⟩,⟨Z1353,Z5441,Z1353,Z1353⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6104,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3451,(R Z6842 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z701,Z4937,(R (R (R Z7749 u28 28) u40 40) u99 99),Z701⟩,⟨Z1606,(R (R (R Z5568 u53 53) u93 93) u117 117),Z1606,Z1606⟩,⟨Z2488,(R Z6332 u40 40),Z2488,Z2488⟩,⟨Z3666,(R (R Z6961 u28 28) u83 83),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4118 u127 127),Z7188,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z904 84),(R (R Z5211 u22 22) u38 38),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1858 108),Z5753,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u121 Z2951 121),(R Z6566 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4375 u93 93),(R Z7382 u99 99),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5355,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5958,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6751 u83 83),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z580 76),Z4591,(R Z7602 u83 83),(R u76 Z580 76)⟩,⟨(R Z1393 u83 83),Z5481,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2345,Z6174,Z2345,Z2345⟩,⟨Z3503,(R Z6867 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),Z4961,(R Z7788 u40 40),(R u71 Z736 71)⟩,⟨Z1653,(R (R Z5602 u38 38) u50 50),Z1653,Z1653⟩,⟨(R u121 Z2547 121),Z6378,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3741,Z7008,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,Z7073,(R u65 Z23 65)⟩,⟨(R Z784 u12 12),(R (R Z4987 u53 53) u117 117),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1714,(R Z5638 u50 50),Z1714,Z1714⟩,⟨(R Z2660 u99 99),(R Z6438 u83 83),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z289,Z4263,(R Z7248 u28 28),Z289⟩,⟨(R u84 Z1012 84),(R Z5275 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1923 u117 117),(R Z5788 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3020 57),(R Z6646 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z447,Z4434,(R (R Z7446 u28 28) u99 99),Z447⟩,⟨(R u57 Z1239 57),(R (R Z5399 u53 53) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨Z3355,Z6790,Z3355,Z3355⟩⟩,⟨⟨Z620,Z4666,Z7659,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5512 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2409,Z6236,Z2409,Z2409⟩,⟨Z3579,Z6895,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,Z7126,(R u1 Z40 1)⟩,⟨Z811,(R Z5020 u127 127),Z811,Z811⟩,⟨Z1759,(R Z5686 u127 127),Z1759,Z1759⟩,⟨(R u84 Z2707 84),(R Z6494 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z317 7),Z4294,(R Z7284 u40 40),(R u7 Z317 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z5308 u22 22) u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3071,Z6712,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z479 76),(R Z4470 u38 38),(R Z7481 u40 40),(R u76 Z479 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5424 u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6062 u28 28),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3415,(R Z6819 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4715 u53 53) u117 117),(R (R Z7734 u28 28) u99 99),(R (R Z676 u30 30) u46 46)⟩,⟨Z1564,(R (R (R Z5547 u53 53) u93 93) u117 117),Z1564,Z1564⟩,⟨(R Z2452 u127 127),Z6296,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3633,(R Z6925 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z4082,(R Z7158 u40 40),Z88⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z5043 u50 50) u53 53) u117 117),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1790,(R (R Z5726 u38 38) u50 50),Z1790,Z1790⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z6536 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z334,Z4342,Z7342,Z334⟩,⟨(R Z1128 u118 118),(R (R (R Z5336 u53 53) u93 93) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2078,(R (R (R Z5853 u50 50) u53 53) u117 117),Z2078,Z2078⟩,⟨(R u126 Z3205 126),(R Z6735 u83 83),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4539 u38 38) u53 53) u117 117),(R Z7577 u83 83),(R u76 Z525 76)⟩,⟨Z1361,(R Z5453 u127 127),Z1361,Z1361⟩,⟨Z2306,Z6126,Z2306,Z2306⟩,⟨Z3458,(R Z6847 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z705,Z4942,(R (R Z7754 u28 28) u40 40),Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5575 u50 50) u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u108 Z2497 108),Z6344,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3708,(R Z6968 u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4199 u22 22) u93 93),Z7193,Z194⟩,⟨Z908,(R (R Z5221 u22 22) u127 127),Z908,Z908⟩,⟨(R u108 Z1862 108),Z5761,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,(R Z4386 u93 93),(R Z7401 u28 28),Z386⟩,⟨(R u71 Z1171 71),(R (R Z5367 u38 38) u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z5968,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,Z6758,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z584 76),Z4602,(R Z7609 u83 83),(R u76 Z584 76)⟩,⟨(R u76 Z1426 76),(R Z5487 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 Z2380 126),(R Z6184 u83 83),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,(R Z6876 u40 40),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R Z4966 u93 93),Z7796,(R u71 Z745 71)⟩,⟨Z1657,Z5610,Z1657,Z1657⟩,⟨Z2602,Z6394,Z2602,Z2602⟩,⟨Z3758,Z7034,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34782 ok34782)
