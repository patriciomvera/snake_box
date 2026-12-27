import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s40141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060286475) (lf 882806693443436586) (lf 57349)) (node (lf 12819112095) (lf 981883680853491740) (lf 12819112095) (lf 12819112095)) (node (lf 1144019871287656606) (lf 981890278997311552) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1153045214430625952) (lf 1130534359360454692) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9740205143287027277830) (lf 98965375615028) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10847144912193109417990) (lf 7822230229749414133804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768226848774) (lf 1008918473831350348) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 138001997611078) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 119856096378970) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 8043600170231632674868) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 123152416669792) (lf 7449731147) (lf 7449731147)) (node (lf 3162383) (lf 6051225687487578062860) (lf 3162383) (lf 3162383))) (node (node (lf 7895918115861830975622) (lf 819738703118647320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 100062269603894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 1130494775867523092) (lf 5839167561) (lf 5839167561)) (node (lf 3522881) (lf 828750302432985110) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335429) (lf 98965375057948) (lf 108863999950918) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 981890277923356700) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557171361) (lf 112156897542216) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076604459) (lf 1130507971483648042) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 1144014369366392843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 918828887084433452) (lf 11879620745) (lf 11879620745)) (node (lf 5436416009) (lf 981901273710936148) (lf 5436416009) (lf 5436416009)) (node (lf 2056381) (lf 5682272789415183171592) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 6845923339) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 963869282075738164) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502292496) (lf 1130484879457419272) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162395) (lf 855785093665898508) (lf 3162395) (lf 3162395))) (node (node (lf 84122774184073) (lf 7822338305145354944536) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 8043744286519220420662) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510157849) (lf 1130496975025029142) (lf 6510157849) (lf 6510157849)) (node (lf 3293515) (lf 828753601236353050) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483101701) (lf 139647305891868) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453030032) (lf 1008918473160097820) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 6644392003) (lf 117654858416200) (lf 6644392003) (lf 6644392003)) (node (lf 13503584176538181550126) (lf 138000521216048) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385041) (lf 112155286896651) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 9371864818334892130348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982156300426) (lf 8265123247394833252438) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1153061709118619838) (lf 828753600028393480) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 46731190509573) (lf 83567715778584) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 954862085102796852) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1130511267736879112) (lf 14430150867) (lf 14430150867)) (node (lf 3227943) (lf 6051225691885624573972) (lf 3227943) (lf 3227943))) (node (node (lf 1946378259) (lf 963853890255241240) (lf 1946378259) (lf 1946378259)) (node (lf 106115288703129) (lf 1144014369366786102) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224362949183415074970) (lf 134702523695130) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3539291) (lf 828753601639006240) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 1144008871808172039) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275619) (lf 119853479051292) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715013) (lf 139646433263688) (lf 55530236715013) (lf 55530236715013)) (node (lf 2007219) (lf 1130511271360757822) (lf 2007219) (lf 2007219))) (node (node (lf 1302663) (lf 1008922874092453972) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1008900881376870444) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 1144031961552863318) (lf 121510062301381) (lf 121510062301381)) (node (lf 3318163) (lf 5903624713299868942348) (lf 3318163) (lf 3318163))) (node (node (lf 954862087250813060) (lf 774702705905336344) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282388643) (lf 1144013269855141940) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 1130496974353940492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522869) (lf 828755799856988180) (lf 3522869) (lf 3522869))) (node (node (lf 1279039888305635340) (lf 1143997876692516888) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 4362592287) (lf 8265060184905422045248) (lf 4362592287) (lf 4362592287)) (node (lf 69825364418639) (lf 1130512368859136032) (lf 69825364418639) (lf 69825364418639)) (node (lf 3539315) (lf 7231979450987862016036) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548869) (lf 819738704393715736) (lf 7305766433879904206896) (lf 548869)) (node (lf 855771900802187414) (lf 98964099989532) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1581121) (lf 1008911876761583680) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 138001058676774) (lf 7181492323) (lf 7181492323))) (node (node (lf 684626317392527492) (lf 100064886849590) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 7084369473998944649260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661100425350) (lf 112158239916108) (lf 117661100425350) (lf 117661100425350)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 119856096428122) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 9371765743541136310324) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 123153356243040) (lf 14027448523) (lf 14027448523)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 1253401) (lf 864774698452910104) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 7822338321638029361206) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120967255) (lf 134702523645972) (lf 8120967255) (lf 8120967255)) (node (lf 3227973) (lf 891813891356016662) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 9328721948) (lf 891820484667686980) (lf 1335431)) (node (lf 106113677910169) (lf 105561169854492) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197630113) (lf 1144026463994478664) (lf 141300197630113) (lf 141300197630113)) (node (lf 827469) (lf 1130517867088445482) (lf 827469) (lf 827469))) (node (node (lf 95117487743109) (lf 981890277923356679) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351817) (lf 1008900880974020652) (lf 1351817) (lf 1351817)) (node (lf 58829979623499) (lf 9371927890719907987540) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007261) (lf 7453160220494521352200) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 9329115236) (lf 14161191059) (lf 14161191059)) (node (lf 1369129474381430828) (lf 98964100153396) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206735) (lf 1103469878763061256) (lf 15101206735) (lf 15101206735)) (node (lf 3391773) (lf 101164465766412) (lf 3391773) (lf 3391773))) (node (node (lf 101715094462601) (lf 918817894920978456) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 8265123229802647207990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900401952093700120) (lf 1130511268676403222) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3244369) (lf 828759098794573850) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 94567328710700) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 963886874261880860) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 119853479051336) (lf 15235326147) (lf 15235326147)) (node (lf 1958097) (lf 134703329247300) (lf 1958097) (lf 1958097))) (node (node (lf 647175) (lf 119856096297032) (lf 647175) (lf 647175)) (node (lf 94569476931722) (lf 954857687056285740) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921925) (lf 981902374564741206) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249067201) (lf 882806691161735176) (lf 17249067201) (lf 17249067201))) (node (node (lf 99516071190675) (lf 83569594826776) (lf 99516071190675) (lf 99516071190675)) (node (lf 1581233) (lf 963869284357554228) (lf 1581233) (lf 1581233)) (node (lf 14698602707) (lf 1103496267042521096) (lf 14698602707) (lf 14698602707)) (node (lf 3162411) (lf 7010456383720266088468) (lf 3162411) (lf 3162411))) (node (node (lf 6107127827) (lf 981868288764755992) (lf 6107127827) (lf 6107127827)) (node (lf 4228210715) (lf 918839882200711232) (lf 4228210715) (lf 4228210715)) (node (lf 14832853197) (lf 1130512368456482842) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 882806692772347936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 864790093561856052) (lf 319495) (lf 319495)) (node (lf 11611185315) (lf 123152148201500) (lf 11611185315) (lf 11611185315)) (node (lf 117111747289221) (lf 139646433427528) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023603) (lf 138001460740158) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 116557561659476) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 94565114347564) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989769924) (lf 1008926170412744794) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3178761) (lf 6493920523659648335884) (lf 3178761) (lf 3178761))) (node (node (lf 84022336846697872777953286) (lf 810731500642664472) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 29140480991253) (lf 1144013269855305780) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376054807) (lf 1130507969470382092) (lf 6376054807) (lf 6376054807)) (node (lf 3359035) (lf 855785094202769428) (lf 3359035) (lf 3359035))) (node (node (lf 2214846491) (lf 963864884028997660) (lf 2214846491) (lf 2214846491)) (node (lf 4228309023) (lf 8043735284817523802176) (lf 4228309023) (lf 4228309023)) (node (lf 105785658223678075989245982) (lf 1130534359092019232) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424633) (lf 7305703377987562766374) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 963853892201398296) (lf 891817192172601406) (lf 548875)) (node (lf 35736342732825) (lf 1008906378532012060) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926223028256) (lf 1144019866924908608) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603336999258325028) (lf 1130512369261789222) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 981884783653765174) (lf 352267) (lf 352267)) (node (lf 1368229) (lf 819749697295401004) (lf 1368229) (lf 1368229)) (node (lf 4899528773) (lf 1144026463994724428) (lf 4899528773) (lf 4899528773)) (node (lf 17114783959) (lf 5460866824533992112136) (lf 17114783959) (lf 17114783959))) (node (node (lf 14026940553) (lf 1144034161448697946) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 8043645206227906461748) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 8053932132) (lf 16040714443) (lf 16040714443)) (node (lf 3227925) (lf 7453205258689818394636) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768329) (lf 954846689523990552) (lf 18143619768329) (lf 18143619768329)) (node (lf 93696104730988573316399126) (lf 918834386387435574) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120885273) (lf 1130514567077117972) (lf 8120885273) (lf 8120885273)) (node (lf 3211591) (lf 6272613645666841002010) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 117657073008668) (lf 1597579) (lf 1597579)) (node (lf 123705863905425) (lf 117653516124188) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595480224) (lf 116554944118856) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826438324327) (lf 138001058758704) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 774698310208405636) (lf 105560230330375) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515657) (lf 94566053642284) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 9371954912317672259668) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2089087) (lf 828747002958528520) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 139647037456486) (lf 12013756563) (lf 12013756563)) (node (lf 1369129474381414416) (lf 918833286741590068) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206673) (lf 1130494775062216712) (lf 15101206673) (lf 15101206673)) (node (lf 3211553) (lf 7674737324360576057356) (lf 3211553) (lf 3211553))) (node (node (lf 6789122479188201341064) (lf 8265096191712208519192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 9371927874227233570870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1130517865746268182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178841) (lf 909828290133966874) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000343173) (lf 981879282806915079) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 116555346771996) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1144034160575987784) (lf 14161633475) (lf 14161633475)) (node (lf 1712305) (lf 138002266783818) (lf 1712305) (lf 1712305))) (node (node (lf 1187979) (lf 9060515912) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 963864885371519020) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167996941) (lf 1008923971389489238) (lf 5167996941) (lf 5167996941)) (node (lf 3162371) (lf 7305793433487435923464) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235077) (lf 6715389545532692463640) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 9371927873127721943092) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 119857170497674) (lf 1008889886529028120) (lf 119857170497674) (lf 119857170497674)) (node (lf 172626681348122) (lf 1008911876090298432) (lf 172626681348122) (lf 172626681348122)) (node (lf 1008927827197329612) (lf 1130534358689366042) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3514795) (lf 1071957877122252832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 963869285364187188) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 8053882908) (lf 11611185285) (lf 11611185285)) (node (lf 116561454579844) (lf 963882477154910284) (lf 116561454579844) (lf 116561454579844)) (node (lf 1859795) (lf 1130514570298343492) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 1008923970718318603) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 94566053888044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990906280989720716) (lf 119854821310554) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3293449) (lf 7305577262904345001996) (lf 3293449) (lf 3293449))) (node (node (lf 100615582834835) (lf 8264952076524132401176) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 864791190724673590) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1130517865075179532) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522875) (lf 7453340371076686266388) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 94564845453340) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 954868682172563520) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332689952801) (lf 134702523777060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83572212662296) (lf 909834889216999492) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1144014369366392860) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 954875276826345544) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449960491) (lf 1130534359494672422) (lf 7449960491) (lf 7449960491))) (node (node (lf 1400971) (lf 100064618692662) (lf 1400971) (lf 1400971)) (node (lf 12416508041) (lf 8043645201829859950636) (lf 12416508041) (lf 12416508041)) (node (lf 4899528713) (lf 963886875604074580) (lf 4899528713) (lf 4899528713)) (node (lf 2089211) (lf 7231790284410349322248) (lf 2089211) (lf 2089211))) (node (node (lf 7674638256168252833928) (lf 123153356161031) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 864790092555223092) (lf 12819226795) (lf 12819226795)) (node (lf 53331750412361) (lf 139646433427562) (lf 53331750412361) (lf 53331750412361)) (node (lf 3227927) (lf 7453232280287582666764) (lf 3227927) (lf 3227927))) (node (node (lf 2214797333) (lf 83569595187224) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091735) (lf 954863183272247350) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120868937) (lf 1130488178931875862) (lf 8120868937) (lf 8120868937)) (node (lf 3342663) (lf 7305631313796454940698) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 9328951324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 7114129436) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 981902372551442504) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291535) (lf 1130512369932877872) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 918828891447050372) (lf 105562445381696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3020251171) (lf 8265060173910305767468) (lf 3020251171) (lf 3020251171)) (node (lf 120410416455883) (lf 1144030862041202772) (lf 120410416455883) (lf 120410416455883)) (node (lf 1720444884563509310) (lf 7674539163777948139528) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 29139004497941) (lf 139647037456490) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 8043735278220454035508) (lf 12953460911) (lf 12953460911)) (node (lf 6107603027) (lf 134702523547656) (lf 6107603027) (lf 6107603027)) (node (lf 3195173) (lf 6272568606372032331796) (lf 3195173) (lf 3195173))) (node (node (lf 828750302635278472) (lf 9371900836136794882072) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526455) (lf 100062672486454) (lf 12953526455) (lf 12953526455)) (node (lf 121510733373595) (lf 1130493676758532122) (lf 121510733373595) (lf 121510733373595)) (node (lf 3342681) (lf 7305793443383040573466) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 94567328940076) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 1008923970718318620) (lf 15235080355) (lf 15235080355)) (node (lf 55530236715075) (lf 123153356161096) (lf 55530236715075) (lf 55530236715075)) (node (lf 1666396739890462770) (lf 16845832286) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 963886877550231636) (lf 1695889) (lf 1695889)) (node (lf 3020251149) (lf 981879283881033772) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 1144031961552814166) (lf 114912724082885) (lf 114912724082885)) (node (lf 3227907) (lf 891787499318853640) (lf 3227907) (lf 3227907))) (node (node (lf 954846693886673028) (lf 7895981166252251250712) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 417811) (lf 1008905280631341108) (lf 417811) (lf 417811)) (node (lf 121510330671253) (lf 1130488178260787212) (lf 121510330671253) (lf 121510330671253)) (node (lf 3375413) (lf 6272640663966070390804) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 1143997876692353048) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565801316524) (lf 105561169920064) (lf 105565801316524) (lf 105565801316524)) (node (lf 52232909938767) (lf 1130500274231050272) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309935) (lf 7010528450110397169700) (lf 3309935) (lf 3309935)))) (node (node (node (lf 9739988966106397196292) (lf 98962757812235) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8053932060) (lf 1368103) (lf 1368103)) (node (lf 56630687883331) (lf 981896876067078220) (lf 56630687883331) (lf 56630687883331)) (node (lf 2007253) (lf 1130534361507938372) (lf 2007253) (lf 2007253))) (node (node (lf 2214731785) (lf 117656804851798) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 1144008871808794668) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 119854821359706) (lf 6376005711) (lf 6376005711)) (node (lf 3244301) (lf 8781316788803793485836) (lf 3244301) (lf 3244301))) (node (node (lf 118209782161559) (lf 9371756720948718764056) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 954863182198407222) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 1130488178797658132) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375425) (lf 891794096388620308) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 864790088797028380) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 963875880085143616) (lf 140200551833775) (lf 140200551833775)) (node (lf 141302345375905) (lf 1130512369127571492) (lf 141302345375905) (lf 141302345375905)) (node (lf 3408255) (lf 7305793449980110340134) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90117) (lf 83572212072472) (lf 7231979454286396899370) (lf 90117)) (node (lf 10671579287) (lf 1008905279020367900) (lf 10671579287) (lf 10671579287)) (node (lf 1144019871287591070) (lf 981890279936835648) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140752589553824) (lf 1130496976098770982) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 9731907717) (lf 1144013270727770164) (lf 9731907717) (lf 9731907717)) (node (lf 88859811120685952352403462) (lf 810742497637990444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 1008918474770874444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 1130534361642156102) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 119855827959898) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 8264961099116549947444) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 123153356193888) (lf 6375989319) (lf 6375989319)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))) (node (node (lf 7896026202252887867526) (lf 9371765728147973521432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 100062672257078) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8120885333) (lf 1103475377126588436) (lf 8120885333) (lf 8120885333)) (node (lf 3547567) (lf 7305649325995941199894) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 100064886702108) (lf 936859785516154954) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 1008911876090232860) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115557105825) (lf 112157031759944) (lf 106115557105825) (lf 106115557105825)) (node (lf 876645) (lf 1130511270018580522) (lf 876645) (lf 876645))) (node (node (lf 81000833945388945089052676) (lf 1144014370239397942) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450149) (lf 954857684640268332) (lf 1450149) (lf 1450149)) (node (lf 1663051) (lf 981901273845153876) (lf 1663051) (lf 1663051)) (node (lf 2105589) (lf 828744803935240200) (lf 2105589) (lf 2105589))) (node (node (lf 10134659219) (lf 9329000548) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 1008905279020531764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396644407632502259728) (lf 1103464381204840456) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3195163) (lf 882806691430170636) (lf 3195163) (lf 3195163))) (node (node (lf 101715094462613) (lf 7896125281440327368728) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 963870382527004726) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967193) (lf 1130500273559961622) (lf 8120967193) (lf 8120967193)) (node (lf 3342667) (lf 6494019610548032061466) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 810742500255236140) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 112156897542172) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 117655797940296) (lf 13356277955) (lf 13356277955)) (node (lf 17114718415) (lf 1130534360165761072) (lf 17114718415) (lf 17114718415))) (node (node (lf 647185) (lf 117653516124167) (lf 647185) (lf 647185)) (node (lf 783720904639398026) (lf 8265096202707324796972) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981896882577490058) (lf 981902373222563926) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1153061709118554302) (lf 7305658325498614562824) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 46732801187861) (lf 954846689523630104) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460909) (lf 9371900851529957670964) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 1103490769484300296) (lf 14698586323) (lf 14698586323)) (node (lf 3260711) (lf 6272586620770541846548) (lf 3260711) (lf 3260711))) (node (node (lf 50029725442067) (lf 963853891194765336) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 100063612059702) (lf 12416622745) (lf 12416622745)) (node (lf 1126020317460381850) (lf 138001058578458) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162463) (lf 828755800662294560) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1105927) (lf 1144008872412823596) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 119854821228572) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 139646433280072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2056439) (lf 1130512370872401982) (lf 2056439) (lf 2056439))) (node (node (lf 1433735) (lf 116554944118791) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 1008900881645305900) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724033677) (lf 1144031961552978006) (lf 114912724033677) (lf 114912724033677)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 774702706844860440) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 98964100399156) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 1130500272888872972) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3359031) (lf 7010528441314304147476) (lf 3359031) (lf 3359031))) (node (node (lf 1279038238836817932) (lf 810742494416699420) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523358271) (lf 918839883811356736) (lf 8523358271) (lf 8523358271)) (node (lf 105784551419033653416149022) (lf 1130514567882424352) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3252619) (lf 7305766427282834440228) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286727) (lf 83571943997464) (lf 7305793455477668479024) (lf 286727)) (node (lf 1318945) (lf 864791188308672540) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1008911877701107776) (lf 35738356162593) (lf 35738356162593)) (node (lf 15235301538) (lf 1130507971215212582) (lf 15235301538) (lf 15235301538))) (node (node (lf 1138699) (lf 918834388870463542) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 7822239236948668891180) (lf 11879637157) (lf 11879637157)) (node (lf 117661570228358) (lf 1144026463994675276) (lf 117661570228358) (lf 117661570228358)) (node (lf 8523800631) (lf 138002668699728) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 119856096542810) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 864790089333997620) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 1144037459111116896) (lf 14027448519) (lf 14027448519)) (node (lf 3326223) (lf 6272613637970259607564) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768341) (lf 864774699392434200) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 7896125297933001785398) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272537) (lf 1130507970007253012) (lf 6510272537) (lf 6510272537)) (node (lf 3293509) (lf 7305793441184017317910) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597575) (lf 116557292929052) (lf 936857580453101638) (lf 1597575)) (node (lf 123705863954585) (lf 1144019866924613660) (lf 123705863954585) (lf 123705863954585)) (node (lf 7121298999747529801888) (lf 963886874261880904) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 827437) (lf 138000118562858) (lf 827437) (lf 827437))) (node (node (lf 112709673787525) (lf 981890281211904064) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589961) (lf 94564711465004) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 1008922871475208276) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007229) (lf 7674521149379438624776) (lf 2007229) (lf 2007229))) (node (node (lf 10403111059) (lf 7114375175) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 7822338320538517733428) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206733) (lf 1130491476527284232) (lf 15101206733) (lf 15101206733)) (node (lf 3440925) (lf 7231979437793722482700) (lf 3440925) (lf 3440925))) (node (node (lf 88520954912905) (lf 9371864807339775852568) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 981884781036519478) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449786056728) (lf 1103490770423824406) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3260753) (lf 7305703371390492999706) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483200005) (lf 918828891312324652) (lf 2483200005) (lf 2483200005)) (node (lf 3422871587) (lf 981901273039798300) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 119853613269064) (lf 13624729795) (lf 13624729795)) (node (lf 1958065) (lf 134703463465030) (lf 1958065) (lf 1958065))) (node (node (lf 385055) (lf 123151745351687) (lf 385055) (lf 385055)) (node (lf 95668988559498) (lf 8043744281021662281772) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448843) (lf 9371927891819419615318) (lf 5436448843) (lf 5436448843)) (node (lf 2105569) (lf 891813890416492552) (lf 2105569) (lf 2105569))) (node (node (lf 117108257235091) (lf 83569997479960) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450129) (lf 8265123228703135580212) (lf 1450129) (lf 1450129)) (node (lf 14430134467) (lf 1130517864806744072) (lf 14430134467) (lf 14430134467)) (node (lf 3195179) (lf 6051252713483388846100) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 981868289704280088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627486720042) (lf 954868679756546112) (lf 172627486720042) (lf 172627486720042)) (node (lf 15101305045) (lf 1130514567479771162) (lf 15101305045) (lf 15101305045)) (node (lf 3342687) (lf 891813892027105312) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 864790093830291508) (lf 581639) (lf 581639)) (node (lf 12148056227) (lf 123152416636956) (lf 12148056227) (lf 12148056227)) (node (lf 116561924366530) (lf 954875277900152908) (lf 116561924366530) (lf 116561924366530)) (node (lf 2056419) (lf 1130534361105285182) (lf 2056419) (lf 2056419))) (node (node (lf 1695919) (lf 1144030862913814612) (lf 1695919) (lf 1695919)) (node (lf 103915728511117) (lf 94566053871660) (lf 103915728511117) (lf 103915728511117)) (node (lf 936861435992506508) (lf 1008926171352268890) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211529) (lf 828743704692031500) (lf 3211529) (lf 3211529))) (node (node (lf 84023517438318590189256710) (lf 7527082313574408159256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 169328347856932) (lf 864791188845625398) (lf 169328347856932) (lf 169328347856932)) (node (lf 5839052823) (lf 1130511268005314572) (lf 5839052823) (lf 5839052823)) (node (lf 3391803) (lf 882806691967041556) (lf 3391803) (lf 3391803))) (node (node (lf 2214846487) (lf 981879282806915100) (lf 2214846487) (lf 2214846487)) (node (lf 8523341879) (lf 8265096213702441074752) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1130494776941264932) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 855785095410728998) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 981868290979348504) (lf 909831590682116158) (lf 286739)) (node (lf 53328528777241) (lf 100062269456412) (lf 53328528777241) (lf 53328528777241)) (node (lf 1441187619047604256) (lf 105561170198592) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 1130514568285077542) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 1008906381149601846) (lf 614411) (lf 614411)) (node (lf 12416589991) (lf 9371765739143089799212) (lf 12416589991) (lf 12416589991)) (node (lf 40136939708425) (lf 8043744303011894837332) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783927) (lf 7305541231908302716936) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879587985) (lf 123152013983751) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 8265006135112823734324) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 139646433312868) (lf 16040714439) (lf 16040714439)) (node (lf 3293461) (lf 7010501415318493364236) (lf 3293461) (lf 3293461))) (node (node (lf 2214797335) (lf 963853888912949272) (lf 2214797335) (lf 2214797335)) (node (lf 101717107957927) (lf 918834386655871030) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510256201) (lf 1130517865612050452) (lf 6510256201) (lf 6510256201)) (node (lf 3227975) (lf 6493974574551758274586) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 119852807454727) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 119852807815196) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 116555346772040) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61030076833871) (lf 1130507971886301232) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 918813498284261508) (lf 105560230330379) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 828759099600830600) (lf 1144008871808401452) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385855918090) (lf 116555346903124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438225983) (lf 7010456377123196321800) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 139646433280011) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 918833287144243252) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 1130496974085505032) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244321) (lf 891789698342109196) (lf 3244321) (lf 3244321))) (node (node (lf 720660063086346376) (lf 954846690597830680) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288719541) (lf 1008906378800791606) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275530) (lf 137998776385558) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211609) (lf 7231979445490303877146) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074084997) (lf 981879285827190828) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 116556286296092) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 123152013983816) (lf 15235375299) (lf 15235375299)) (node (lf 140753461969072) (lf 134704134553680) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1187975) (lf 9060565064) (lf 1187975) (lf 1187975)) (node (lf 3288703019) (lf 9371909854331165917228) (lf 3288703019) (lf 3288703019)) (node (lf 44535388872717) (lf 1008923972329013334) (lf 44535388872717) (lf 44535388872717)) (node (lf 3187075) (lf 7674728314962298044424) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 774702703623634968) (lf 117110136316053) (lf 117110136316053)) (node (lf 434227) (lf 1008905279289163828) (lf 434227) (lf 434227)) (node (lf 5704818709) (lf 1103463281961631756) (lf 5704818709) (lf 5704818709)) (node (lf 3244337) (lf 7453205263087864905748) (lf 3244337) (lf 3244337))) (node (node (lf 981871590588432522) (lf 1008889887468552216) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 105559827742784) (lf 12953559221) (lf 12953559221)) (node (lf 53332690034775) (lf 1130493677161185312) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391845) (lf 828753601907441700) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1630343) (lf 981883684142137396) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 139646433263644) (lf 12148056197) (lf 12148056197)) (node (lf 116561924366468) (lf 963882477557563468) (lf 116561924366468) (lf 116561924366468)) (node (lf 1859763) (lf 1103496271069052996) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1008923973604081750) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123788) (lf 1144008871808647212) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1695823) (lf 1144034160576069722) (lf 1695823) (lf 1695823)) (node (lf 3326217) (lf 7453151215494289850380) (lf 3326217) (lf 3326217))) (node (node (lf 118207768879251) (lf 810731502521712664) (lf 118207768879251) (lf 118207768879251)) (node (lf 103915996995733) (lf 864791191127326774) (lf 103915996995733) (lf 103915996995733)) (node (lf 135254360342726) (lf 137998105296908) (lf 135254360342726) (lf 135254360342726)) (node (lf 3244351) (lf 7453367392674450538516) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 94565113888796) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117047) (lf 9371900858127027437632) (lf 140200686117047) (lf 140200686117047)) (node (lf 6510223393) (lf 138001058660388) (lf 6510223393) (lf 6510223393)) (node (lf 3416479) (lf 936849888703545382) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 83572212826136) (lf 936856486981271620) (lf 1106053)) (node (lf 35736342700049) (lf 105557948629020) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389089) (lf 963882476215304264) (lf 106115691389089) (lf 106115691389089)) (node (lf 7181459499) (lf 1130500274902138922) (lf 7181459499) (lf 7181459499))) (node (node (lf 1663115) (lf 100062672109579) (lf 1663115) (lf 1663115)) (node (lf 1515687) (lf 864785693166534700) (lf 1515687) (lf 1515687)) (node (lf 5436416069) (lf 963886876543598676) (lf 5436416069) (lf 5436416069)) (node (lf 2056411) (lf 7305577260705321746440) (lf 2056411) (lf 2056411))) (node (node (lf 1204243) (lf 123154362990688) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 9371810779537410097204) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 1103458883646619656) (lf 53331750395977) (lf 53331750395977)) (node (lf 3277079) (lf 6494019602851450667020) (lf 3277079) (lf 3277079))) (node (node (lf 1677893641) (lf 83569997840408) (lf 1677893641) (lf 1677893641)) (node (lf 101717107859607) (lf 954863183674900534) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704851481) (lf 1130491477466808342) (lf 5704851481) (lf 5704851481)) (node (lf 3162443) (lf 6272631660065350516762) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1089541) (lf 7113768967) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079192) (lf 8053653532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5033730115) (lf 1008923970718318664) (lf 5033730115) (lf 5033730115)) (node (lf 69826438291503) (lf 1130514568956166192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 139275) (lf 1144019866924613643) (lf 139275) (lf 139275)) (node (lf 7181017131) (lf 918828888695078956) (lf 7181017131) (lf 7181017131)) (node (lf 120410282221763) (lf 116556286476372) (lf 120410282221763) (lf 120410282221763)) (node (lf 140204310388927) (lf 828750301493461000) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 46731190542357) (lf 139647305891946) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 8265096207105371308084) (lf 12953460909) (lf 12953460909)) (node (lf 6107619411) (lf 138001058430984) (lf 6107619411) (lf 6107619411)) (node (lf 3309861) (lf 828744804740546580) (lf 3309861) (lf 3309861))) (node (node (lf 828750302635262088) (lf 8043744270026546003992) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115288719513) (lf 100063612010550) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126020867820241098) (lf 1130494776270176282) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3359067) (lf 7453376403172240179226) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 94567328956460) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 117654455762972) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 1144037459110920264) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023669) (lf 134706147819630) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 981901276059746388) (lf 1302667) (lf 1302667)) (node (lf 26941055082509) (lf 981879284820557868) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 117654858547286) (lf 114912724082829) (lf 114912724082829)) (node (lf 3252619) (lf 936823495592640520) (lf 3252619) (lf 3252619))) (node (node (lf 954862087250813074) (lf 8043555118842196099096) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282405043) (lf 9371954894725486215220) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1130491476795719692) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3391797) (lf 828753600833699860) (lf 3391797) (lf 3391797))) (node (node (lf 18143888187405) (lf 83569998086168) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 1144019866924679232) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 138001058627616) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359091) (lf 7305676355290286866468) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760533807327459983364) (lf 98965375451188) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 139646433427484) (lf 56628540203047) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 981896877006602316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007221) (lf 1130514570432561222) (lf 2007221) (lf 2007221))) (node (node (lf 3288473609) (lf 117657073287254) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 7084369478396991160372) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1144034160576118874) (lf 7449747535) (lf 7449747535)) (node (lf 3260685) (lf 5682272791614206427148) (lf 3260685) (lf 3260685))) (node (node (lf 118209782145171) (lf 7084369463003828371480) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424759972) (lf 963870381587365942) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135254360244374) (lf 1130491477332590612) (lf 135254360244374) (lf 135254360244374)) (node (lf 3408193) (lf 7674755343157132083220) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 98960878764060) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 963875880487796800) (lf 140200551833759) (lf 140200551833759)) (node (lf 140752589652176) (lf 1130514568150859812) (lf 140752589652176) (lf 140752589652176)) (node (lf 3441023) (lf 7674737338654227218470) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 155653) (lf 774702708119928856) (lf 891813893100847152) (lf 155653)) (node (lf 12819095707) (lf 98962757812252) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 9371927879724791709760) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214430625952) (lf 1130500274633703462) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 10268778629) (lf 864791188308672523) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 810742498040643628) (lf 12282290339) (lf 12282290339)) (node (lf 963883583311200390) (lf 9371954907919625748556) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121147447) (lf 1130517869235929162) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 119853613269003) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 819754095341912116) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1144037459110953056) (lf 7449731143) (lf 7449731143)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 7896026205551489900678) (lf 7822284261949826400280) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 100063611781174) (lf 1499191) (lf 1499191)) (node (lf 5839167513) (lf 1130496974890811412) (lf 5839167513) (lf 5839167513)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138823) (lf 105562444922908) (lf 114361558089808) (lf 1138823)) (node (lf 87046201075363972919820304) (lf 105559827677212) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288670369) (lf 112157300195400) (lf 106115288670369) (lf 106115288670369)) (node (lf 876621) (lf 1130512369530224682) (lf 876621) (lf 876621))) (node (node (lf 81000834017446539126980612) (lf 954868683447631936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 963864884029227052) (lf 12416491657) (lf 12416491657)) (node (lf 50033081294923) (lf 981901274113589332) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 7231799291609604079624) (lf 2105565) (lf 2105565))) (node (node (lf 10403094675) (lf 8053882887) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 98962757976116) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 1130485978969063432) (lf 123709085573325) (lf 123709085573325)) (node (lf 3244315) (lf 909828289194442764) (lf 3244315) (lf 3244315))) (node (node (lf 88520954929289) (lf 918817893578801176) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802505322647) (lf 963870382929657910) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120770585) (lf 138001058545686) (lf 8120770585) (lf 8120770585)) (node (lf 3178833) (lf 828755800259641370) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 819749699509993516) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 112157300195356) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1144031961552699464) (lf 13624713411) (lf 13624713411)) (node (lf 17114718383) (lf 134702926594110) (lf 17114718383) (lf 17114718383))) (node (node (lf 253963) (lf 117656804573256) (lf 253963) (lf 253963)) (node (lf 783720904639398026) (lf 954857685714108460) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 981897982089117834) (lf 981902373356781654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105599) (lf 828755799051681800) (lf 2105599) (lf 2105599))) (node (node (lf 83418980732527781374738436) (lf 963853888912588824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686289) (lf 8265105214304626065460) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 1130512367248523272) (lf 14295916739) (lf 14295916739)) (node (lf 3309863) (lf 6493947549655459119124) (lf 3309863) (lf 3309863))) (node (node (lf 6107144219) (lf 8265123213309972791320) (lf 6107144219) (lf 6107144219)) (node (lf 12953526425) (lf 1144014369366818870) (lf 12953526425) (lf 12953526425)) (node (lf 15101305051) (lf 1130507970409906202) (lf 15101305051) (lf 15101305051)) (node (lf 3211615) (lf 828759099197227040) (lf 3211615) (lf 3211615)))) (node (node (node (lf 73735) (lf 1144008872681259052) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 1144034160575987740) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926681115943859833552900) (lf 8053932104) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2023651) (lf 1130514569895690302) (lf 2023651) (lf 2023651))) (node (node (lf 1695879) (lf 116557561544788) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 1008900882584829996) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 1008926170010091610) (lf 121510062301325) (lf 121510062301325)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 9371720692151699734552) (lf 30238650343447) (lf 30238650343447)) (node (lf 819754100241744018) (lf 98964100431924) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1761367) (lf 134702523580428) (lf 1761367) (lf 1761367)) (node (lf 3408183) (lf 7010555462912068419604) (lf 3408183) (lf 3408183))) (node (node (lf 1279039888305586188) (lf 94562832187420) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956087) (lf 918839884214009920) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 1130517866417356832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375481) (lf 828755801064947750) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 155659) (lf 918817896196046872) (lf 7674737344151785357360) (lf 155659)) (node (lf 35736342749213) (lf 100060390408220) (lf 35736342749213) (lf 35736342749213)) (node (lf 1441187619047604256) (lf 105560230625344) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6778806309) (lf 1130511269750145062) (lf 6778806309) (lf 6778806309))) (node (node (lf 106507) (lf 954863185889493046) (lf 106507) (lf 106507)) (node (lf 12416508069) (lf 8043600165833586163756) (lf 12416508069) (lf 12416508069)) (node (lf 963883583311200390) (lf 112157300408396) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798647) (lf 1130534362313244752) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 1144034160575987719) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 7527136372163099492404) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 8053899364) (lf 16040730831) (lf 16040730831)) (node (lf 3178773) (lf 828750301761896460) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 9371810764144247308312) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578662) (lf 8043699250522946633782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120885321) (lf 1103489670777962516) (lf 8120885321) (lf 8120885321)) (node (lf 3342661) (lf 7674737329858134196246) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 116557561364508) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 112155286896668) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545776) (lf 981901273039798344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 630829) (lf 1130534359763107882) (lf 630829) (lf 630829))) (node (node (lf 112711552868493) (lf 1008911878976176192) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515697) (lf 94564845682732) (lf 1515697) (lf 1515697)) (node (lf 58829979607107) (lf 1008922871877861460) (lf 58829979607107) (lf 58829979607107)) (node (lf 1810621) (lf 675614717204676616) (lf 1810621) (lf 1810621))) (node (node (lf 12013723795) (lf 7114375179) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 8043699249423435006004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085556881) (lf 1103472077786349576) (lf 123709085556881) (lf 123709085556881)) (node (lf 3490077) (lf 7453340366678639755276) (lf 3490077) (lf 3490077))) (node (node (lf 101715631349909) (lf 7896161310237346398232) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076626847213796245654) (lf 981884781439172662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1130512368188047382) (lf 1794139) (lf 1794139)) (node (lf 3342673) (lf 855785094605422618) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 954857688331354156) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 1008922871206674460) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 119853881704520) (lf 14161600707) (lf 14161600707)) (node (lf 16040730801) (lf 138001998348358) (lf 16040730801) (lf 16040730801))) (node (node (lf 647215) (lf 123154362794056) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 963864884968865836) (lf 1417261) (lf 1417261)) (node (lf 44535388921869) (lf 1008923970986836054) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105537) (lf 936849886690279432) (lf 2105537) (lf 2105537))) (node (node (lf 117110136283283) (lf 83570937004056) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460881) (lf 981883681524891700) (lf 12953460881) (lf 12953460881)) (node (lf 14430134419) (lf 134699301978120) (lf 14430134419) (lf 14430134419)) (node (lf 3244331) (lf 6272613642368306118676) (lf 3244331) (lf 3244331))) (node (node (lf 86871821664394) (lf 9371927857734559154200) (lf 86871821664394) (lf 86871821664394)) (node (lf 172627486720026) (lf 963875879145504832) (lf 172627486720026) (lf 172627486720026)) (node (lf 15101305037) (lf 1130517866014703642) (lf 15101305037) (lf 15101305037)) (node (lf 3408225) (lf 909828290536620064) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 98965375221812) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 123153356161052) (lf 99517413499043) (lf 99517413499043)) (node (lf 954875284410613892) (lf 954875278302806092) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2056403) (lf 1103490773510832196) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574581133446) (lf 981902375571374166) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 1144008871808630828) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989769868) (lf 9371954915616207143002) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3227913) (lf 7010429357724455305228) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279848181766) (lf 7822230218754297856024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856916) (lf 7822284278442500816950) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 1130512367516958732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3440955) (lf 891813891221798932) (lf 3440955) (lf 3440955))) (node (node (lf 4228128799) (lf 1008900880973791260) (lf 4228128799) (lf 4228128799)) (node (lf 96114251527134608588390430) (lf 954868680830386240) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510338129) (lf 1130496975964553252) (lf 6510338129) (lf 6510338129)) (node (lf 3539321) (lf 882806693175001126) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 104465953439806) (lf 548883)) (node (lf 35736342732817) (lf 100062672109596) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926222913568) (lf 1144019866924957760) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449960547) (lf 1130517866820010022) (lf 7449960547) (lf 7449960547))) (node (node (lf 1155211) (lf 1008906381418037302) (lf 1155211) (lf 1155211)) (node (lf 11879637129) (lf 864785691287486508) (lf 11879637129) (lf 11879637129)) (node (lf 5436416071) (lf 8265105231896812109908) (lf 5436416071) (lf 5436416071)) (node (lf 16577650871) (lf 5534689829625983565832) (lf 16577650871) (lf 16577650871))) (node (node (lf 14027071633) (lf 123154631262304) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 864790091213045812) (lf 16040468655) (lf 16040468655)) (node (lf 1071971074416656582) (lf 139646433427556) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 3162391) (lf 828753600296828940) (lf 3162391) (lf 3162391))) (node (node (lf 1677910025) (lf 981868287690866712) (lf 1677910025) (lf 1677910025)) (node (lf 101717107957911) (lf 8043735279319965663286) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967253) (lf 137998642167828) (lf 8120967253) (lf 8120967253)) (node (lf 3260743) (lf 828750302701420570) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 119856096296988) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 123151745351708) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602263833815416992) (lf 116556286296136) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69826438324303) (lf 1130511270421233712) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7527046280383705464964) (lf 105562445267008) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 7822338316140471222316) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 116556286427220) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1720444884563640414) (lf 7305604282303086018568) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 8053932043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 918833288083767348) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 1103478674856214536) (lf 1728595) (lf 1728595)) (node (lf 3277089) (lf 5682272796012252938260) (lf 3277089) (lf 3277089))) (node (node (lf 828750302635278484) (lf 954846691000483864) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416639157) (lf 1008906379203444790) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 1130534358420930582) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227993) (lf 7453340374375221149722) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221568645) (lf 981879286095626284) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 1144030862041055260) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 123152148201544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811059) (lf 138002669437008) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 112159514984524) (lf 1302673) (lf 1302673)) (node (lf 24741897609229) (lf 981879283478380588) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448781) (lf 117654858530902) (lf 5436448781) (lf 5436448781)) (node (lf 3195139) (lf 882780300064096264) (lf 3195139) (lf 3195139))) (node (node (lf 117110136283269) (lf 7527046284777389129752) (lf 117110136283269) (lf 117110136283269)) (node (lf 450611) (lf 1008905279423381556) (lf 450611) (lf 450611)) (node (lf 1531270608053633044) (lf 1130484879725854732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260721) (lf 6272631656766815633428) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 83569998069784) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 105559961960512) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 1130494776672829472) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244399) (lf 7305658340891777351716) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 1008905281637974068) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 7114375196) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 963882478497087564) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 1130517868833275972) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 117657073123414) (lf 3288473613) (lf 3288473613)) (node (lf 846771849111306380) (lf 94566053920812) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465227) (lf 119853881802842) (lf 5436465227) (lf 5436465227)) (node (lf 3178765) (lf 7674512144379207122956) (lf 3178765) (lf 3178765))) (node (node (lf 100615985504407) (lf 810731502924365848) (lf 100615985504407) (lf 100615985504407)) (node (lf 99517816152213) (lf 864791192066850870) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211594469526) (lf 1130534357749841932) (lf 118211594469526) (lf 118211594469526)) (node (lf 3277119) (lf 7674728321559367811092) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 94566053412892) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117039) (lf 8043744292016778559552) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457250336) (lf 1130507971080994852) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3359103) (lf 101166210596902) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138821) (lf 1143997877564981272) (lf 107764488323140) (lf 1138821)) (node (lf 53330676293657) (lf 918839882200645660) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 981896874993221704) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181262891) (lf 134702523826218) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 100064887128118) (lf 1155085) (lf 1155085)) (node (lf 1368201) (lf 864785693569187884) (lf 1368201) (lf 1368201)) (node (lf 44535120437257) (lf 9371909876321398472788) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105595) (lf 7674512142180183867400) (lf 2105595) (lf 2105595))) (node (node (lf 1543675923) (lf 123154631426144) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 918833285130944564) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 1130480481410842632) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293463) (lf 828755799320117260) (lf 3293463) (lf 3293463))) (node (node (lf 2214797321) (lf 83570937364504) (lf 2214797321) (lf 2214797321)) (node (lf 135802102669479) (lf 954863184614424630) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120868889) (lf 1130493676490096662) (lf 8120868889) (lf 8120868889)) (node (lf 3195211) (lf 828752501724708890) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 9329000476) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079184) (lf 139646433034268) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 117654455763016) (lf 5033746499) (lf 5033746499)) (node (lf 13503516619794991923246) (lf 1103496269726875696) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139271) (lf 1144019867797536832) (lf 139271) (lf 139271)) (node (lf 7181033515) (lf 918828889097732140) (lf 7181033515) (lf 7181033515)) (node (lf 8043708269824413548682) (lf 1144030862041235540) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153061709118619886) (lf 7305631303900850290696) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 46732801155093) (lf 774702701744455704) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686289) (lf 954862083760619572) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1130507969201946632) (lf 6107586627) (lf 6107586627)) (node (lf 3162407) (lf 7010438369321756573716) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 8265105198911463276568) (lf 1269787) (lf 1269787)) (node (lf 12416639129) (lf 1144014369366769718) (lf 12416639129) (lf 12416639129)) (node (lf 1126020867820241050) (lf 1130496975293464602) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3391835) (lf 7674755346455666966554) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 94567328989228) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 117654858416156) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 7114358856) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056437) (lf 138004682702958) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 981901276328181844) (lf 1433739) (lf 1433739)) (node (lf 3288703013) (lf 9371927868729675431980) (lf 3288703013) (lf 3288703013)) (node (lf 112713566560397) (lf 1144031961552830550) (lf 112713566560397) (lf 112713566560397)) (node (lf 3285391) (lf 5534689831825006821388) (lf 3285391) (lf 3285391))) (node (node (lf 7822230218758660702340) (lf 8264916047727113371672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 98963160858676) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364884) (lf 1130493675819008012) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3424565) (lf 7305658332095684329492) (lf 3424565) (lf 3424565))) (node (node (lf 10477894764999764770828) (lf 83570937643032) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362592311) (lf 7896125303430559924288) (lf 4362592311) (lf 4362592311)) (node (lf 69825364451407) (lf 1130507970812559392) (lf 69825364451407) (lf 69825364451407)) (node (lf 3391859) (lf 7010555471708161441828) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205138888510980100) (lf 98964099989511) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 810742495758942252) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98531217785703672605851654) (lf 9371927886321861476428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023543) (lf 1130517868967493702) (lf 2023543) (lf 2023543))) (node (node (lf 5435957257) (lf 1144031962157006934) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 819754093060210740) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1144034160576233562) (lf 5302214727) (lf 5302214727)) (node (lf 3293453) (lf 7305586270103599759372) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 819738701776470040) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424759956) (lf 981884780365283382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1103472078591655956) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3440961) (lf 6272586621870053474326) (lf 3440961) (lf 3440961))) (node (node (lf 10805829787) (lf 918833285130780700) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 8265123235300205346880) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709823778976) (lf 1130517866685792292) (lf 123709823778976) (lf 123709823778976)) (node (lf 3539327) (lf 828759099868315690) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 810731505138958360) (lf 101166881685552) (lf 286725)) (node (lf 12819095703) (lf 98963160465436) (lf 12819095703) (lf 12819095703)) (node (lf 1144019320927797406) (lf 1008911876358930496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483))) (node (node (lf 10268844169) (lf 864791193341919286) (lf 10268844169) (lf 10268844169)) (node (lf 12282355879) (lf 810742498980167724) (lf 12282355879) (lf 12282355879)) (node (lf 113263053914246) (lf 112157300392012) (lf 113263053914246) (lf 113263053914246)) (node (lf 8523800679) (lf 138002266046538) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 119853881704455) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 819754096281436212) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 1144037459110969440) (lf 7449862223) (lf 7449862223)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 7896026205551422750854) (lf 864774698050256920) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 1144014369366540342) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272585) (lf 1130500273425743892) (lf 6510272585) (lf 6510272585)) (node (lf 3195205) (lf 7305703369191469744150) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 9060286492) (lf 7674737355146901635140) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 105560230330396) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197695649) (lf 112158239719496) (lf 141300197695649) (lf 141300197695649)) (node (lf 876589) (lf 1130514568553513002) (lf 876589) (lf 876589))) (node (node (lf 81000834017453136398098442) (lf 963875882433953856) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1515685) (lf 981879282807144492) (lf 1515685) (lf 1515685)) (node (lf 50032947060803) (lf 981901275053113428) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105533) (lf 7305586267904576503816) (lf 2105533) (lf 2105533))) (node (node (lf 12013707411) (lf 8053882891) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 98963160629300) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027448525) (lf 1130488177992351752) (lf 14027448525) (lf 14027448525)) (node (lf 3375389) (lf 936849886958714892) (lf 3375389) (lf 3375389))) (node (node (lf 101715631349911) (lf 918817893981454360) (lf 101715631349911) (lf 101715631349911)) (node (lf 7010591510958326464662) (lf 9371909859828724056118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792315561036808216) (lf 1130507970141470742) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211601) (lf 7010528444612839030810) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 864785695783780396) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 112158239719452) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 1008926169741606984) (lf 14161584323) (lf 14161584323)) (node (lf 139654017433774) (lf 138001461477438) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 385035) (lf 117653516124171) (lf 385035) (lf 385035)) (node (lf 95669055742090) (lf 954857686116761644) (lf 95669055742090) (lf 95669055742090)) (node (lf 1679437) (lf 981902373625217110) (lf 1679437) (lf 1679437)) (node (lf 17249067233) (lf 855785093397463048) (lf 17249067233) (lf 17249067233))) (node (node (lf 83418980840614172431630340) (lf 981868287690506264) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460881) (lf 963869283015376948) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1130514566271811592) (lf 14295916691) (lf 14295916691)) (node (lf 3326247) (lf 828747003763834900) (lf 3326247) (lf 3326247))) (node (node (lf 6107160603) (lf 981868288362102808) (lf 6107160603) (lf 6107160603)) (node (lf 864792845495992472) (lf 1144014369366933558) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832853205) (lf 1130511268944838682) (lf 14832853205) (lf 14832853205)) (node (lf 3277151) (lf 855785095008075808) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 819754097556504628) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 123152013983772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289283) (lf 139646433312840) (lf 117111747289283) (lf 117111747289283)) (node (lf 2023635) (lf 1130517868430622782) (lf 2023635) (lf 2023635))) (node (node (lf 1433759) (lf 116557293224020) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 9371954890327439704108) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793800333) (lf 1008926170144309338) (lf 121509793800333) (lf 121509793800333)) (node (lf 3383707) (lf 6272559594774731063308) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 7084360455804573614104) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 1144013269855191092) (lf 1482805) (lf 1482805)) (node (lf 6376054855) (lf 138001058463756) (lf 6376054855) (lf 6376054855)) (node (lf 3424567) (lf 7305703368091958116372) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 954857684640038940) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 7896161332227578953792) (lf 69823350956079) (lf 69823350956079)) (node (lf 105785658228184424395685918) (lf 137999447474208) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408249) (lf 828759099599880230) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 954846693215076376) (lf 882809992917844030) (lf 286731)) (node (lf 53328528793629) (lf 954863182198259740) (lf 53328528793629) (lf 53328528793629)) (node (lf 175926223028272) (lf 105561170149440) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 1103490771497566246) (lf 6778560549) (lf 6778560549))) (node (node (lf 221195) (lf 963870384875814966) (lf 221195) (lf 221195)) (node (lf 11208532105) (lf 819749696892747820) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 112158239965260) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986667575) (lf 138004682096734) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 1144034161180262490) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 7822284277342989189172) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 139646433280100) (lf 13893198023) (lf 13893198023)) (node (lf 3195157) (lf 7010483400919983849484) (lf 3195157) (lf 3195157))) (node (node (lf 1677910037) (lf 918817891968155672) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544503578646) (lf 918834386253217846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839069209) (lf 1130512368053829652) (lf 5839069209) (lf 5839069209)) (node (lf 3162439) (lf 6051252716781923729434) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 117656804573212) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 116553870278684) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595545760) (lf 1008922871206674504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 134702523875376) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835717) (lf 105562445217856) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450121) (lf 94565114118188) (lf 1450121) (lf 1450121)) (node (lf 99739700883462732043010058) (lf 1008922872817385556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1153058959936684220) (lf 5903651732698609958920) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 14161207443) (lf 9329115238) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430800) (lf 8265060178308352278580) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14027432081) (lf 1130493675550572552) (lf 14027432081) (lf 14027432081)) (node (lf 3178785) (lf 7453376395475658784780) (lf 3178785) (lf 3178785))) (node (node (lf 101715631349897) (lf 8043735262827291246616) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 981884782378696758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909905947) (lf 1130514567211335702) (lf 52232909905947) (lf 52232909905947)) (node (lf 3391829) (lf 891813891624452122) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 963864887586111532) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 116554944118812) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 119854821228616) (lf 15235342531) (lf 15235342531)) (node (lf 2105553) (lf 134703731900490) (lf 2105553) (lf 2105553))) (node (node (lf 81605370723245044590002182) (lf 123151745351691) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 963864885103083564) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336231399437) (lf 1008923971121053782) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248821441) (lf 101164197330952) (lf 17248821441) (lf 17248821441))) (node (node (lf 99516071190661) (lf 6641602569237720039448) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 981883682867068980) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 137997836861448) (lf 14698569923) (lf 14698569923)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801))) (node (node (lf 119857371897994) (lf 1008889886126374936) (lf 119857371897994) (lf 119857371897994)) (node (lf 172627486654490) (lf 981890277923422272) (lf 172627486654490) (lf 172627486654490)) (node (lf 14832804045) (lf 137999044821018) (lf 14832804045) (lf 14832804045)) (node (lf 3490145) (lf 936849888300892192) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1237127) (lf 954862086377865268) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 7114358812) (lf 12148121765) (lf 12148121765)) (node (lf 112163408068740) (lf 8043744298613848326220) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056371) (lf 1103492972534120516) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 1008923973335646294) (lf 1187857) (lf 1187857)) (node (lf 846773498580123812) (lf 94565114363948) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990904631520952460) (lf 119853881786458) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260681) (lf 7231790286609372577804) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 8043591147639215128600) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347742228) (lf 8043645207327418089526) (lf 169328347742228) (lf 169328347742228)) (node (lf 118211661586583) (lf 1130514566540247052) (lf 118211661586583) (lf 118211661586583)) (node (lf 3506491) (lf 936849887495585812) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 94564711235612) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 954868681233039424) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338081) (lf 1130500274499485732) (lf 6510338081) (lf 6510338081)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548899) (lf 1008889888743620632) (lf 891820490707484740) (lf 548899)) (node (lf 53328528777233) (lf 100063611633692) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691421857) (lf 1144019866925072448) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449960523) (lf 137999850127398) (lf 7449960523) (lf 7449960523))) (node (node (lf 1269899) (lf 100064887078966) (lf 1269899) (lf 1269899)) (node (lf 1450151) (lf 7527136367765052981292) (lf 1450151) (lf 1450151)) (node (lf 44535120453641) (lf 963886875201421396) (lf 44535120453641) (lf 44535120453641)) (node (lf 25233924214) (lf 828743704423596040) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027202705) (lf 123154631311456) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 864790091615698996) (lf 11745452199) (lf 11745452199)) (node (lf 1712209) (lf 8053932134) (lf 1712209) (lf 1712209)) (node (lf 3211543) (lf 7305658327697637818380) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 1008889885857742872) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015777091751) (lf 8265096208204882935862) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510256153) (lf 1130534358286712852) (lf 6510256153) (lf 6510256153)) (node (lf 3293511) (lf 7010483408616565243930) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 123154631229468) (lf 1597603) (lf 1597603)) (node (lf 864779649745617040) (lf 6711476252) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1597507) (lf 1144030862041055304) (lf 1597507) (lf 1597507)) (node (lf 69826438324271) (lf 1103490772168654896) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891648401546) (lf 105562176946240) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3154485291) (lf 8043699245025388494892) (lf 3154485291) (lf 3154485291)) (node (lf 113813212455107) (lf 1144030862041186388) (lf 113813212455107) (lf 113813212455107)) (node (lf 1720444884563640382) (lf 7453178234893030866952) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 9329115242) (lf 1220629) (lf 1220629)) (node (lf 1450159) (lf 7896161325630509187124) (lf 1450159) (lf 1450159)) (node (lf 5839167571) (lf 1130500272620437512) (lf 5839167571) (lf 5839167571)) (node (lf 3178789) (lf 5903633724897170210836) (lf 3178789) (lf 3178789))) (node (node (lf 828746454143238280) (lf 954846691940007960) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 1008906380142968886) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 1130491477735243802) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277145) (lf 855768597904474138) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 1008900883859898412) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 981902372551442460) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 123152416637000) (lf 1613893) (lf 1613893)) (node (lf 679987) (lf 16443179102) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 112159515033676) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 981879283612598316) (lf 3020251173) (lf 3020251173)) (node (lf 5167947789) (lf 117655798054998) (lf 5167947789) (lf 5167947789)) (node (lf 3219847) (lf 7674737322161552801800) (lf 3219847) (lf 3219847))) (node (node (lf 810731505810817156) (lf 7822194189957278826520) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 417827) (lf 1008905279691817012) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 1130485979237498892) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309873) (lf 6493992585651732906004) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 83570937593880) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 105560230395968) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701911) (lf 1130496975696117792) (lf 69825498701911) (lf 69825498701911)) (node (lf 3285391) (lf 828755800930730020) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209157) (lf 1008905281906409524) (lf 40133852209157) (lf 40133852209157)) (node (lf 810742502000967812) (lf 8053899292) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 56630687899719) (lf 981896875664425036) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224480056518695862450) (lf 138001863393348) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 117656804704342) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580074636) (lf 1144008871808679980) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465223) (lf 1144034160576086106) (lf 5436465223) (lf 5436465223)) (node (lf 3195149) (lf 666609716973174796) (lf 3195149) (lf 3195149))) (node (node (lf 118208171548823) (lf 810731503863889944) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 918834384642572342) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254360342678) (lf 1130485979774369812) (lf 135254360342678) (lf 135254360342678)) (node (lf 3350935) (lf 7674737328758622568468) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 819754091852234780) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 8265105220901695832128) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709890896033) (lf 1130511269615927332) (lf 123709890896033) (lf 123709890896033)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 94567328481308) (lf 936857586492899398) (lf 1204357)) (node (lf 53330676293649) (lf 954868679756480540) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744801) (lf 1008918473160097864) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076801067) (lf 138001058709546) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 42334217805837) (lf 100064887242806) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 9371810775139363586092) (lf 12416589989) (lf 12416589989)) (node (lf 4899512329) (lf 8265123246295321624660) (lf 4899512329) (lf 4899512329)) (node (lf 2056413) (lf 666607517949919240) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 1144037459715145824) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 954862082686779444) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 1103463281693196296) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326231) (lf 7305703363693911605260) (lf 3326231) (lf 3326231))) (node (node (lf 88520954929301) (lf 1143997876692123672) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802102669463) (lf 9371900852629469298742) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120967241) (lf 1130494776001740822) (lf 8120967241) (lf 8120967241)) (node (lf 3244363) (lf 6272640667264605274138) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 9329115164) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 954875276826345500) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5570650179) (lf 117654589980744) (lf 5570650179) (lf 5570650179)) (node (lf 13503584176538449985582) (lf 1130517867491098672) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253969) (lf 112155286896647) (lf 253969) (lf 253969)) (node (lf 7181000739) (lf 918828890037256236) (lf 7181000739) (lf 7181000739)) (node (lf 927853687049044106) (lf 1144030862041350228) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9445881521099734106302) (lf 7674566185375712411656) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 29139004465157) (lf 810731499300290584) (lf 29139004465157) (lf 29139004465157)) (node (lf 1450157) (lf 954862084163272756) (lf 1450157) (lf 1450157)) (node (lf 6107586579) (lf 1103489669972656136) (lf 6107586579) (lf 6107586579)) (node (lf 3211559) (lf 7305586274501646270484) (lf 3211559) (lf 3211559))) (node (node (lf 50029859676187) (lf 963853889852588056) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953526453) (lf 100062672502838) (lf 12953526453) (lf 12953526453)) (node (lf 1126020867820175514) (lf 1130500273828397082) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3490139) (lf 828752502127362080) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 94567329103916) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 117655797940252) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 8053882952) (lf 55531042054213) (lf 55531042054213)) (node (lf 2007251) (lf 1103489673596534846) (lf 2007251) (lf 2007251))) (node (node (lf 1695883) (lf 1008922873824018516) (lf 1695883) (lf 1695883)) (node (lf 3288702989) (lf 1008900881242652716) (lf 3288702989) (lf 3288702989)) (node (lf 121509793849485) (lf 117655798104150) (lf 121509793849485) (lf 121509793849485)) (node (lf 3293443) (lf 5682263784414951669772) (lf 3293443) (lf 3293443))) (node (node (lf 954862087049461892) (lf 774702705502683160) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170899) (lf 98964100382772) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 1130494775330652172) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3506485) (lf 6494019607249497178132) (lf 3506485) (lf 3506485))) (node (node (lf 1279039888305635348) (lf 1143997876692402200) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4362592303) (lf 8043699256020504772672) (lf 4362592303) (lf 4362592303)) (node (lf 69825364451359) (lf 1130511269347491872) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424627) (lf 7305703376888051138596) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205143286557491204) (lf 98965107179572) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144907794593103878) (lf 7527082324569524437036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821732469624815622) (lf 1008918473428697164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523817079) (lf 134703462727750) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 1008926172627337306) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 7822239241346715402292) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 123152148234336) (lf 6375989323) (lf 6375989323)) (node (lf 3326221) (lf 5903651734897633214476) (lf 3326221) (lf 3326221))) (node (node (lf 6715326495144419672198) (lf 819738702179123224) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 1008906378532159542) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 1130493676355878932) (lf 6510272597) (lf 6510272597)) (node (lf 3506497) (lf 828747003898052630) (lf 3506497) (lf 3506497))) (node (node (lf 10805829783) (lf 954862082686615580) (lf 10805829783) (lf 10805829783)) (node (lf 1144019871287656622) (lf 981890278594658368) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140752589652128) (lf 137999715909668) (lf 140752589652128) (lf 140752589652128)) (node (lf 105562444922887) (lf 855785095679164458) (lf 105562444922887) (lf 105562444922887)))))))
set_option maxRecDepth 524288 in
private def p40141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432288cc121019e445e38087030e0a1b4c36b86db0e5e1c8c38c82230396174c0b55115840a431a886c6e713d238b406b80dd0626390c16782d11c0235d4885c0590161439e8738189032e06446cb8db521ff048c0bf50e781fe43e411087350dba1d5419750e180d209f439e86d30dd203ec87c90c90322001403c50c980d206440b4896584fa256e38d87d70e85218e0b4807910c31c54429c7ef0dd121463f8870e8dcf1a64373885310a20ffc86486990d361b9c429885108060c741ff90ff13d238b433786631b6a0eb488483bd15b616444ad48538d362154336866301aa081c10282011d1e36d48708e8920fa218a428c40913d238b434d86e715b20af4429885121fe0244430910b01ae0c4c72190e71bd23a3c86d911521d92186350869d0d32218420383b912ca2b2e1a4843492cb36d4430840913d238b434d86e715b20af4429885510a243fc048866d0cc6107472190e91d1a045474780ed0a16218e741857d0ada2b2a430c40913d238b434d86e715b20af442890ff01224432373d0ff13d238b404886990dce218457b82bd12ca1024431910d8626390c87391059bd22b4e20d8e5c92cb1a641ff90c913d238b43738ad30d32100c18e83ff21fe19bc3318db5075a44241de8af90b222592569c69b0d3219b43318207040a3a3c6da8dd10b623a2483e8ad31d05218e4f48e2d0dce218c881c4191cb9218e20489e91c5a1a6457b82bd10c243fc0488e4310c608047478de921b603fc8764863881227a4716869915ee0af4430809121fe390c8748e8d10ca218c350869d0cda198c20383b9086a045474780ed21b6142c8768e83222e36d4569c57d0ada2b4a4f4c09922051b9e7478091220a1024373806f13d243fc34c90db221a101c1c28399074638640348249060609f43a086db0e0a033c0779117083a37a407981011aea3a3404a90ef01da374428485b11d11445e077806f0d421a747218435222b03d407d8d751aa2444e0279111834a0222886d0db0d36037407582f9063a0c4c8778e191c86374403490ed0b6243a407a910d1d11443e26d84c0a20b4414373510d89823a3426d8d748dcf1b9c7475109a212433608d81212199442e34c910a8dcf27a437385b121fa3742885c40707723972884c0670d320ffc201838505f20c740b78e190e3a092413e90df8dc21d12373c5db0dce1a6c33686631d1241f42be862315a127a634d866d0cc6035406d8207040a08047478dd11bd2176c2d890df1d1241f42be89e8a20f1d1406786e10e11441634c90c907fd43be34d90eea2070c6416350ffa1f237a487f8dd103e236d472e91018d320e6420d83fea1ff079c87ec69b21f7025c0e750f983ce1a6c0f481eb1ba236d487bc09721dd43d6124827ca1e743246da50f18d36073a877c12b03a543b619380cf0e9e43ae3f78700a1d31a6c08183270e9e1b4c38080cf09ea13dc86c50e781fe4396193874f0da61c0406790e3a1b63a3a870cdd11bd2437c34d85b113d5437e0ea81d71b2e35d486ec0570161436e34d850309fe4366741907d1d11435e34c80e101c6101a86ac69921a7035406b8406a1a3035c08790cf886a100a866cdd1218f1a6c81ac09703a52bb633f90348dcf1a641ed8aed15d619fc35b87f50dce1f9486350cb872e3972864c3991cb9431e34c8aed080319fc34b43ff8802039c1ff509f8d320c8432380e90805096684f876884af095c12c8676a18b021c0dc50c3879a195c2da50c182f20eb285fc1c503bd42f633f86b8a12b42543b450bb86da42e63f3875b8fe61d6a85ac67b21691b963f486e50efa103a85bc6d30f4a147a85ac35b06f942ce32b836ca163094401c47798dce1de2857c5390b6942b634586b8a157087420850a98dce1de420850a788220e3c852c7790ec71fdc3b150a384321042850c53b0b691d763ae84110dca1df284fc7f70eb142761a8836ca137059c1c747df8fbe196284cc52f0ca51eee3dd87f70e4d425e3fb87baa12b1fdc3f250938a621812848c6e50ece0e3a847d0890ced4236395908b8fd61d7219cc34d067203b2844c033006a182a161c319058514fe29c853f08c600643c287ef0da1421e34583e50719421600f803508d9420635286ad0b964202841c6a50d5a1734840c23b04720804216507f86ea049c0ab457b889615ea83ec09b0a1e112c262507b8cf60efc1e9837aa0f3067c83bc12302ad41d619590738e7a41c63f7874ea0df1a64364906d87aa1aba835c0d901d208e2834c073090d419e036810d03560222832c79520c71f5c38d425381be039401c425184a2094c33b506180e6143c243448580e6143c242505f821a07fc0d28236a0bb1734276505b8cca19c42bb505989ea148282bc10d03fe069411c4379835a0de40b047c38fde1f0a82ac19f20a7048c0ac42418b9a13c211dc24101aa08ea828c7ef0f49413e0a4826d007115ee04d850f097915d62bd86670ae941362fc85f70d5d412e6a385b11a9d41268238574a07f026c222903ea08f142c822c0730886121a821c06d0a16121a820c06d0222022281fc4d90a1212f281ec50b090940ee18d82c68fa71fcc3e950398cda197c81bc5cd0d5d40d634b86b70fca40ce3fb87f4a06315142a38038a05f0d541ee83caa05b095418b82888b67174c29d85b297ef2fdc2c4858d17a12fde5e6859f17ed) (ReplayFast.packedGroup 6 0x418c0b442538522094a8a4c6e10ead450687c8dcf03f2366287cc1f103ea36ca870c00908f9002e180869b064e43b43a7800b00ce01ac3698da11b5a1d2483e82c10c4236ba335c08f012236f222ac10301f6352a129c31d012a440c03886d10d421a64337866d05de438487c8403080e10241cb83a31bee03b487e913f026a450470f8da51c62370c18381f1011e13cc04a866d0cd6019c876810301f6395469d804f0a12142c05a825309c611528a1d143228a0b3c8a3cdbf03e2368a8a2cdbd03e236828a1cd9d03e236e28a0ce31227b44f46f9513f812a437289ec2cf1c3d44663f78714a1f31a8418e809522060bbc36880d503ce081c10282012212024418390f91bde36746dc8dd31bfe03fc283913d223206446f982991a5d44f604a81d50162015c6bf50f98da20c7404a910322120c1c0488201040e079c87c8dd91b463904283913b227a34da88cc067223144f614c8e30a277019c02080f9032244e603c9129819e43ae87586e8a1f31b4418e80952206438488482470402081410381e701d21a841778071059e43e41cb8288a1f344a404a869b017a03fc08190f91bca443c6f151358ada05ba894c307012244a43a786d30e02369472c80670a0e033a894c307065544261008205040e079c70d8dbd1b4238ac6eb8301011e019c28380ff019e1c04369874f1c3e0c0434c8397220b0ffc204832ea1f30c1c048869b0a02188456c82c10e961b5c38180cf01fe36dc2d88de6a1c31a8418e869d0d320a141ff840704020a6c21a4df78d421a7434c80d5020e433a390cdf71a5e124c6fc46e7860e024471d8dfb1bc63a1c16780ff0a0e43b2368c6a10dce1c8404a86d121c20c7487c82ef2207095416550f9a1c23974874c6990832439e1cb83fea1c31b447008e19048a01a437382cd0d421a6487080bf0196079c87c8de9223e390c1778319080e100c871c385081241ca870ce1921c2390c87186e70e420b8c7168303012201a434c8e8f21b6033c38286db0e8243d41c290e8a1c71b9c8708e43223e37a434c80f91aa2438c10390e721d3440c1ff50e78cde198c15583aca1c70c4c34c833b080543863688e011c32091439080950dce0b34350832505de0c641658033222a374404790e315a603fc6f490c91cb943362b9818095a70bf40348699019e43b438284090db60ffc3a0838504f91b4639086e7059a1a6417282e91c5a390c04882fb0da2079c10382011d1e36d46f490db00ce03fc06787050db61d045698e1921da432e87a8409070a0ffa569c6d103ce1c8437382e51c5a02441748e4305f63a3c86d82071b6a019c1008de901fe033c38086d30e9e0b3419386990812432c1ff46d18e421b9c1748e4305ca38b417d8091059a1a6487e8dd10da20c742038403074610246da828f00ce07c46a880fb21c91b4687e8dd10e421b9c1728e2d1cba1b446f4841b220236d40f891090ad23a3a368c7210dce0ba472191391aa203ec1728e2d1c3209240348ad321fa374402c9129012a02cc17d8091059a1a6487c90e107fe102419390e90e9e3a3436984e309b61b4473c8e89008610ec0e0801890a7214c39e4ad3a20a062439090fd1ba22b4c1c291391aa2019437382e91c860b9471682fb21ce1b4c38a873d21ea38641d18db5219a43ce0f88168a1cf44140c48ad30e421b9c1748e432272354407d806521ce37a41728e2d05f60b3434c866f0cc61ba43a7807921e60c9c01f84091b2e100c0d6831d075944168738de9225208dc873910495a7439c6f4869915a60ffa879c0650312067c03c803f1b2d439e87391391aa1439e39086e705ca38b489a831d1c32038c1748e4305f61a6487083ff0812439a870c7210dce0ba472182e51c5a092417d838521c243ca89cc2a51cb941ce193907304f944de3f7873ca26b082c39086e705d21a8434e8699080e100c1dc84348e431c8406d91348e4335d43739131223e37a4079808d0d421c8471682f5226a081c1028e8f1b6a37440eb9139032244da89cc06721b643e488b80cf06060a2c70c51358dce44c41898699226944de1508d50a26b440c20151338fe21c8a390cd750dce44c488f8de901e643e4189808d059a1a6c34c82e1059638040198037008e44546e881d701421bd436987212266100c0748207098a3a3c6da8e89024216c40e551338dce440c898c6a1225f0bcc17b8099063244aa894c6e70d421a6406880d501ae100c1a0912905e644b617b912b849e0b2a894c6e701aa1a6406b84030682390c20490d501b2034416686a10d3a1a6c056810b020e04142608e8d1bd210d46a88e8921f20e5c03280931c320bf48745127898e1a6c83e84dd09b63a0c73c8e8d0872123c8918e8ea24b1fbc3c7512389ee01ac0fa80cf0e021c1436986db0f4a1e4c28e85d308f544863f88702a23f080434c8313083a100a373c6e71cb944763978222a22f04840339116a1a31a8434e869921a14436350869d0d320ffc20383130869435e337866300de01c41d690d68dcf27a47168699221a43246f486e71c8610641ff838507320e5c6da8e1900ce0924181829f055609f47008d510e7a010407c819122371b4c3748078a1931a64100841b08051b9e4f48e2d0dce0b3c70082d11aea016404a82fb0d3637a487c82a51aa202c406a90d5039e0e141cc83971ba236d470c81210492)) (q (ReplayFast.packedGroup 6 0x45ac10390ef0da21b74180869d0d3644c45568af1159e0b4407a8ad715de44444f882bf01d6194c0e2885b1b7636dc570820f15a52b3e0488d5f1ab2356c43280ff03d2441a42dc69b10b62b5c57789f10c4214ac0e284c11b952ab610386dd0da22b3c5568af18a0e14147404acf80de19b433180ef01f603d468e81a50112007c8664aada262464406486dd0da245ac10390ef060219b4331918f05a22ab42b98af10b1a2b3a8c7c0911abe35646b9918f10c94446180869b22222b5a8c8c0c922d61b4436e8301233e461c7018e251a66141407d91911ac212648cc51a583d2075c06780a323431c043f786f4a32346848cf80c9230e34cc71280952322125c2498e291c46042c27191a380b602d28d0d19f0192461c6998e25226212648c8518781320c6416391872261467e103806f0d421a7434c919f01320c6416382cb0806101c89880210732041404481a50869467e064916b0da21b7418086a11c06094c08882a905de37b4122827f0e7a1b4c3a7919b1ac2467607a82db0655466e04a804f0161466601e90e100fa09fc37480170da61e3c23e510f8a12443a8cbc5010a0a39ea8cac7992327033c371870aa1c31cf43a286d30dc21ba43cb90e0a32303248c3916b0da21b741808e031c4a34cc28280fb04a64644075910f1c4e10f423e878f0f2e1b4c37086e90e8a01f4003827ea323081c8778dbd0cd61a642038385050238ac8c7c74103ea463636d91898e0a033a8c3c095040e1a6418c82c7080e0b941cc82b2a307033c38087050da61b6c374879321c3438403e517f8fc61e4a8bec3191c3d444610390ef0d32100c2038409070a0cbc3a786d30e021cf40678281222145d63a287c90f2d45ce8a4832aa2d701a40358e10a223071c6dd510984860b2a880cde722023962432c24904fd1b7606486d11c0a442443280bb01de1b740378207230e386c8b9804f056245ac71f8101222237628b5c04f0492081c8778dbf012a0c2c8ba873f0dae45ac7205175840e01bc1859177070a444488651739c0a081c8c38e1b049243bc6df80ef01760c2c034869b1a6e03e407e8dd91c7e44041598e4100b245ac36b873f04fe184c71c907d208e38ec71a86210b62127c626516b812a45ec3a5879d22ea443c71d86210b620b0425982cd098e02d2887c0950d36443a36ec86501de02fc88486d10192381418580691b4645ac8c38e1b049245f469b80f91bb243f48b98dbf04fa04843a186dd0e3605a40c48e31083608da8bec2b11c6145ae43280bf01761b448bd80c91c0a0c2c100916b22e31a8434e86990cde198c1d6843507fd451e21e856d09052196368917b01923814185886503ce081c10282011b7e023c8be4865a21202540648e050da2460c8c38e1b2312038c075914710ca45fa8a3c24922f60c2c034869b21de36fc8a3827f0c2638e483e91711c76033c31087030dae1e7472085b1096a462e21b8486a28f43bc6df917b061601a48a38740a313032470286d12212461c70d8249012a460c8bd830b00d21a6433786630806101c1dc8385075a09f487787411b7e451e36d8705228e033a8c3c0950d421a7434c866f0cc60c6416382e50806101c16583b9004200a46fb83ad086a444415951858c2611f28c1c08f012236fc70d90c70632460601982caa2ff45ec1858069019e1c1436d874122ee45cc8bece3122d70a9c158916aa2ef01a413e90f50486386c18c82caa2e71a641c2917d07fd4426368917b0192381418580692262358c4f4808d1c3645cc8bf91772212033a8bfc249011a0c2c034869b0e061c1436b86db0e961d0413f86131c7241f471d862105820b546f782a71c6145ce8b9869907fe358c0798dd922fb106c71851738192381489889e91c3609246b186d122f60c2c034838504fa1d0436d870522e645de04681e70402033c0798dd8a2e745cc71f8e05226227a470d8249061601a41c2827d0e821b6c382873f0dae1e746b1808d22f619bc3319109019e03cc0788dd91a6e45dc15883aca2f71a6c280850522f338ec83e8e38a2ef43bc6df806f226227a470d8d63011a19b433181151c82141c06780f11a6e06948ba905f07de03b401680310302410c2b951758a0e14242858e3b1c72188421e85b1096945ce702913113d2386c124830b00d20e1413e87410db61c146b1808d01ee13ec06781e7221344248b8d0ef1b7e451e0fa8e40a1df025c877510983ce219687e914681931a6418e80c903ce101c1d181e721fa4502129c69d0ca50326368910904a644c44f4831d00e21a6406482012192100c20383a31c62359c20482d10dce13cc27d850710b603b408a8e8a90b71a64432885d0c62216a064c6a10d3a1a64064843507fe0e8c71883070122359c16880f51cb23694283806722df033c38086d322db1d3c19540c9860e024489889e9063a1a64146839705320ffc2038409040e03248b586e71ab6355c6ae913b1a3945ae6ec8def1a6e44ec6d146e781220b4407a800a81931a6c06485010a0e14143739169a0fa3a02884c253226227a418e86d10d32387c1cb9109080d459e38c8168a2cb141c71551638236048488a8dbca2c301e40028168a2bf0284193915d8dee1d463f88750a2b7026c8acc50901d9455e8a880cea29b453406751558fc61c628a9c56d1b49454638c914f8fc61c128a6c7072297) (q (ReplayFast.packedGroup 6 0x461a8c7c69b013641f42608d6d09b639f28c3c091189a027c36886dd0602032434d91871c26367c6ea907d219e141470851878dba0ac48a282a70122313404f86d106021a6c86582cf1b3a37ec8d7907d03d637e428290cca28b03fc07d8d2a989b1b748c3918f01fe03ec626841b233d3136626914504921b44310806901261b74180869907fe0e1487a873f0dae1d2c8d8c2d30581463e36891450c42463c8c38c4d0a02024c36e8301219a079c0f890cb059e0a9c87e8db8a35f0a9c6e950cb849201a434c82c10e921d2c36986d70e9e1cfc8658326a35b1a641e283bd07fd433603483010d32033c38087050da61b6c3a78741219a43d28d5c36b235342e434b5145a31e461c368850101261b74180914513d246a46eb91ab056234ca8d5c1eb22760a9c6f651a9a30e1a6410090c90836035c1ff83bd046d469e10290fca28b461c62680690da21404049809f0dba0c0435082cd234e0bbc1528d3301f645bc0f390fd2289469e8988095059a463c8c38c4d0da21404049809f0dba032418c82cb0dc600cc121911523222b4c07f80fb233f0ac4695519183d607c46db518fa30e313436885010126027c36e80c9231e368404c8319058e0b2c37182cd0066090c6cd911501fe36640f48ad2a31f024c180862104920ac41538d251b3a03ec16782c10ea31d2c3a8832aa30f027c6d280c9013e45c437183190cc60804368869b0cda387c31090fd1b8639642d8914f8aee15a46635113859e3572833c05120cd31360648c4d1c11444601f8078a20b07c487e8dba989b1b4406486dd013e313470186211b3e1a8434c91051baa106c1ff83bd076a0ac41538d3105de37ac1678af715ea2584542867f031a0d4c85dd0bb0d2d441636880c90dba027c6cf85010126435618090cf83d60ac41538d31227637aa626cd9f00ce1404049830101320c6416382cb059a00cc88a8dbb03e21b8c6ea8acf81fe45ba371c6990cde198c10090c9075a101a04fc0c9159e027a107ce130c2639ea04fc20721de1b4436e830101921a7434d866b013e1b8c1078e1301362b74329910f0a1240fc6af84c11c1a0b4402484c70656457405246f78fe21bda556c0c90dba2ab456ec10301ea38548878d5e955b1b44064869b20fa3844282916b0dba0c0434e8aad06561d3c369911115b2216c8984aad859e37ac1538e08841f1b44064820721de083c3718907013e19ac36e869b15ba41f455682cf1bf60a9c7284add8da2184c12480690dba0c0434c8e7b189a433c319c6d10c261b7434d86990c6618c4129910f226235b456e80f5038e2b4a626c6d10c261b7434e82d110b635b2495c38521e9241e34d8dbb1b96184c83e8dc88dc7027c10390ef0cd6083c36e80c90da21a742808621120e36ec03486131b9224ac16682cf05a236e46ac82a900b2349c07d8653012a01bc085850b208e121c05a8dc7086e131c02184b1093e1e8c03e86e30de524ae124806921a9241e368809f0c42081c877866b041e1b7406491051c2e1404180869f0d3a1a6c336865d03ea16c43298cef189a241c70890471c1a117c49549078d363134483843d08ee12d43ce86d70e061f1406785e301fe03ec2f58dd520ae34c2888c7010e920b0412381c71bd6033c15480fb1a614416368809f040e43bc33586dd05a60924034862121ab0c0434c90cf85821d243a586d30dae1d3c39f90f5070a0ffc20483289257156c652409f840e43bc335820f0da21b7418080c90d361a647018dbd00d2184c712907d219e389c715850103ea16c406787010e061c1436986d70db61d3c391879d0e8224ac04f827d219b0e14882409f859a1a6c3098e2520fa389c280869d0d32004c00b8245039612d42578ded0c62027c4888d610ca6042c885492b80d21404180916e841f081c87786d10dba0c04064869b041e41f44958acf1c0638ac6de8e270a0e024c86780691c561a640fa90cd019e43b438284090db60ffc3a083850501433e03780ef01fe03ec07a8dd71a66444c6b050cd840e38ac2d881f5012601a416690cd019e03bc07d80f51a66466c6b050cd859a024c03486990e061c1436b86db0e461e743a0828104fe0e14009801721aa101c0e584af01ba131c04f80b71ac12b3e04c8319058e461c898820700de1a8434e8699009e041415482b101120bbc0d28319219d24ae103820f21de1b4436e8301019224ac556862119ea36ec5678e1699eb0244034824910ca2bc61608ad78e7e1fc43a54acf8da2032436e820f040e24ac55686210d3616c467a4aad8122081c34d907d21de01bc6e58e131d0e07d4124850715a603bc07f80fb01ea378c6a391131add29d6027808893e3453c3a0492ba1de0c044f885010c4218f43ea86db0e8224ac70b806910c924ae34d892b19ea21942d88dba93e30b4416782cd01221a6c83e90ef060235bc6e58e131bf63a1c034886500b2141c0fa87410db61c1406781031d0a0afe04a810b0161083e36e919105a6083c8c88091019245ac10390ef0da21b74180869d057e36ec12488650e7e1b5c3a582c10c42372c42dd10f0ca50afe34e865323220afc10780c922d61b4436e910f0d420ad417783010d360aa442d862119ea071453a485b9c26351c43280fb20e90afe1079191040e43bc368869d0d362b5c57786210ca6443c6e581c513e1083e8c880910192) (ReplayFast.packedGroup 6 0x100c2049141236f144c3235141a1de19ac8b1916b228203bc06180f5020646dc8dc80df0a22143422a8e151ae237347458e851cfa43d402780b5087a16c43a284c70f921e8425751b98d32191a8dbcd611c5202548dac50d01d9458e17d82fd1c0545068b590ef064e1d4c3f187412282458c87a8e08a2c745ac701827d048a0aa46f65141864e1d4c3f187410dda45ac335914121ea09f46998e25000e01f432484971c5145068b58dbb1c2245043248e14a28313dc8b781f51c2d0ca6192809f06421a8434c869d213e102421a8201080e0e141d186470c92144c148829d08aa0ca419887530fc61b6438c913505f6450289ac0671c5638948b181f92269450603383210d32191c2898511012245c48a081f9222a3a046a78dff1d0e046c1238041236710f400c432988aa368417d83291b6236b43a98d9d1a4a125c03587e300821bb403e46d78a0613fc36b51af8d32081c1cc8406a33f04148cd50dd81aa036c86e5199a296464619086990c7a461e07486468c7b1a6431e514380de081c8a151718d32191c27990eca2970c9404f5143873205fa4edc35313b5444e8c88d9903d2366a888d14b00d21c1c3a180cf0c720a0a882c2c1019e44843a54add95ba444c6b050d58d3641f48c78dad007a433e0c88078a19b1a6c713907d1c492b4e04c8319058e0b2c166824315a539d634d84c1231e131c01e80a29ad701a487a82810c2638926aec9f121e935063f1874099eb36846c28d3319b706340b44c4d81f603d468e4add85b60b446f64aad8e661b9e3f186ec8dbb01a488846db8d36140428286d79c2641f4708463380ce033c8a8816e813f0324368869b0d321b74180809f189a18cc7098d9f15ba026c83e80671c22141437386d71c06024455683ff070a336c6ea90c901d6131401a91151b7607c409080cf0e0a1b6c38c816f0ada385a66dc0910a0a4352556c6330192313470986d10dba027c37386d71c06024434d907d1c2214146cf83010836433c6ea46e78d3641f470885051b3e019c56e83010d3219bc33183ad22e20ffc10086e308120c648828e0301221b8606787010da71b4c3a7832e8c67027c36886dd0602032434d86990cde198c0348633075a45c41ff86e301ba03ac18c8aad20fa131401a8437088a44543738dad1b523684282861310ca1d143708797092211f2373c66b0d3641f420480690602387c7268dc30492141430981f104fe1b9c3a08d670db6443c3828e550206033a556c633189a3942319c2a70c65276e1b5825907991f563fb87688daf026c34d869906320b2c01b84c501d218f620183b9080d18ce626809f0da21b74180869b056218cc83e8daf1bf6351c12280fb008218f419580690d321d3c3a986d30db61cf4376827d00f20e140c883ff0836378a31ec2cd059e27a471346338562313436886dd06021a743198dfb1bf2276c28286130ca634bc6fc80690d36443c81f8d5d0e424662319c6d10dba31340348301019209143198d47041e465c73d80fb04fe12648704633848a1b4436e809f189a1b5c064863d0d3a1a6c04d87d50c26194c28b8509231e131404682db006a18cc88a89068fab1b744ed824500d21b44180827f0e7a1b4c37487d51a8a01040ca807893b703ec07a8455221e34723eac6d10a0a1cf436986f501361b7434d89db04a6443c284903f1a3a13046a0808d05b601243ea49db8e7a1b4c37a86e901361a6c02090e100f2125c249819113b6379473a90c9088a03ac26249db81361a6c8878509207e35ac260808d05b61f5626380a48daf01a4180869b1b5e36746928dad048a03ec282861304fe438424b84931b6240fc6d4463d989a027c36886dd0602032434d86990cde198c4ed83ff075a18f436b8d9f1b5e41f41538dad1b3a184c1678cf48daf032436e809f189a276c31e80910cc619bc34c83ff075a0e14368869b00ce1f5404d86d7230e432407584c5006a2ab488a8dba8daf0324331869b0da21b74626869913b60ffc1c2866f013e0eb431e80670faa41f415a80910602092487a873f0dae1d2c16082cf230e0ac415382011bf234bc87e850501f6450c86647d581220c04709824921ea1cfc36b874b05820b3c1538dfa8c7b1b4434c919f0c7a389c709809906320b1c16586e308060b341218de303ce081407f91ae8c7b019c34c83ff070a1b44180869b20fa336c18c8e031c4a141430982810e821b6c3ea863c99b71a6c83e809b0d3219b4331840301d213142be80370596336c701519f8d361a646d78da101360c641658403006e03a426249db989a027c064869b0d32467c4ed8daf1b42026c8da49dba33e313404f86dd01921b4434d86992366026c4ed8e03236b0c6416586e3006e45c426283b922fb03a420349db8cde198c4ed83ad22fa46d24edc69b20fa026c0338301235a0ee420d91b501d60c642628e251bae00d421b85050c2603fc0f59115177e276c0b384830f2619ac8c651b58d3641f404d86990cda198c20380e9098a15f401b82cb19b7389471586130ada336a8d9ce271c26026418c82c705961b8c16680330486378c88a80ff03d646be6e5808f15a6141c743519f989a467c72880c9013e467c8b886e301d6037420486d10dba1a6c2628035222a1a6c83e82b50d3a194c28b910f228246bc8c78e810a0e1b9a8d7c2b50a0a1b9c6b3519f8836)))) (q (q (ReplayFast.packedGroup 6 0x1a641f5838915ee24e46cc817f00660b2c15382ee8c7b041c11b46398c7236dc31e83291b7627246df8dc5066a19bc3318b7307520ef449d80ef046d24ee5b9838505fe1a6460083e3127641d4459c0691165300603488b5064e1d4c3f18741116743d413e91091b7918e61948dbb00d227246df8dc505fe0cd434c81ed081603fc4598c15064e43b41f5875309e61f8c3a08281237218e46e8463d8652300431e81ff1b6d30066e2866f0cc60ec45b9463d83ce36ec03489c91b7e0ca46e282ff066a1a6c34c840b01fe22cc6008c1521da17746e743299392027c84f89c9066a18f46df83291b760bf403491412262025404f91c70d421a6434e84092322435c6fb84350402101c07683850a2214346e58dcd0126040c86583271b7a1d4c16587e304861e863a0827c865345048988095238e1a848818329051a0bba31ed1c70cde198c04b90ef0f42081488a863d00660eb416583291c61272619a869923aa471c4e4833523aa1a648ed83ff23bb10646e151db86920cd48ea911f1b6e471c33786630d32100c1038d9923b60eb48d682ab1a4e064419f8960a3b7471c34c84031b9e081c6cc81e701b6447c6db828b052a427c8818db91a4e1b446de866b0a0e0c1c89d51d5867e47546e2869915ee0f8c1a48a9ca3af2bdc1f58a9096e71a645b983dd07d630525b9c699178a0f8c5b951d5855a47523bcc7790ed14756877866f0cc61a641d591d506762bdc8eb8a90a3ab19bc33183ab0d3247545b98c1523af0fac72351d58cde198c1d586991c8e0f8c1ee8bc4939308144e451cb85160ea28d3cdd121ab1acc6e7507b8a56194a1abc20707590cd619a91a706ad2c5e34c89c98692100a1abc3571b850d6634485d70d710d5e19a91c7059a27a41ac83570ed21fdc3ac869b0d3218f48d690c9235e079c1028db71b3236f43358dcf056e476c693819113be25fc4e483b50bba25d489d8b04866b0cd458b8e33055a0cd47234b1786b20cd46e290ef1b4e0b342588e21056e0d5c3b487f70eb20b3c8e98d8b023a4354582c35306d50d6619a82cd070a0d643d084b11c420adc1c287a1059a12c4710809121de369c7238b05059e0b5471982ab1a7a43f407481e703fa39a46ee913b09fe140c27c918f1cc912c604b84b0960b391c04b82cd1bea0a7c71991d51ad20b44710824f05911e8634c91c7040a101a1acc355070a0cd41ab87690fee1d6416686991b8a27a48e383ff080e36f410382011b3236dc6e191ad077e10648ed8dbf1a4e0b3c0c8836b12e90cd616686a10d321a741ed91d7066a0e141f583dd127624e460a83591b7a0b24163803304aa039c1878dbb085a0e241e2817f1b310d6634c893b07b60b3433791e520f62d9c1ac84b185920b1c01980e7218d0d6634c91e91bd90cd68eb83db06ae1da43fb87e5059a1a8433786630d3a2c141f183590962025c87783ab16e610b419a82c71c3d12c61668dbd096202643d04b05a3ae0f6c1668699127647748778dbd09621e8612182c886b31a641ac83b9182a100460943598d322f142008bc286af19bc331835907b6475c1e8835706aa0d4c25890ef23ba0f8c3d08b05051a472c1d88b72960b43bc04b86a10cba1a6c33786630d3a0eac5b98b05085e0df40fe812503a51e8633786630f42472c83d83ab16091e86350865d0cde2c5c5b983b506f512c6166869b0d3a36f404c82c9058e008401b824f04aa035c07582f9061e0c6c2628db91b7636fc6e88dcb05b601a413e80930a0235643a280b50f92131c3d084b10876371c2718652a3af0adc8eb91eb23de0f8c8f98dc323b60a3414f8d271b7636fc03280fb0da743d4369873ca3e736e41678dbf23e30ab46e151ef87b61a645e291ed1b720b3c6df82ad0cde198c14b83a8a3d7475c34c83eb07ba30548f591ed854e370a8f5c66f0d3236e483d8b6723d3098c68951d787b61a8434c869d23ae0fac1ee8c1521fa07f48f3c34908614796350869d23c6025c350869b0d3a0a7c8f251d7a1de0f6c8ee83e323ad479621881cf83fa073a8ebd0ef0d4219bc331869d23ae0eac5b991e3869210b28ebd0ef23ae2dcc1e28bc323bf477c4bf51e1a3b210c28efc5a51705475e337866323ad477633786630d322f141d591d785360ec21acc3cd079e0d641aa8353056e435686a91d7234e349c6e191db85560a946df82cf1b71475e1668d3d23ae467c6b451d785aa0b446fa82a11c65435686a8dc523ae37748ecc1fd21f9475e8778da701f206448eb50ef840643ba8ebd1cf00ca0b3403c86e90fde1cf487a8e0b23aa35a416a82d11bea0a2c71951d5812e1a6c0e781d101aa007c05851d3812e474634d91cca39f025c34d803f1b16473609281d0a1ab01940488699238e469c8e6840301d2079c10382011b32373c6db80f9032205a438a871b0fde1f5c3748707019e140c27f84f921aa372a8e6cdc323970ee41df8b04a393025c10281cea38f0c848e2c313013d470e1aa83eb07994706083913e8feb1fdc3fa90bc8e1f1c3c3f886eaa37f0d4c1e691bd8ed21fdc3f28696a37736f43108dcaa1a3035408690d0a097412c693519989e61444286919921da040c7458e850b6237328ccc1c70bbe373a8a0d199064a1a8434c869d013e0c848a083ff080e080421a514193d246641948325013e0c8486b866f0cc61a641c283ad040e) (q (ReplayFast.packedGroup 6 0x15b4390847aa443475470f828d1bd9486e1028385242648748ea921b243f0a6c70f521d81d2039c07080db0d36483c732521b812247440fe81e7060a44ec14d8ddaa42747548e881bd039e07f410281e70126484c3108e211bae0c3470f828d227637b2909c3852426486a72ece01051a397290dc0e901ce038434c82890c8e09347005213812647548e881fd040a079c07480e70d32191c7358de91c5a0c1489d51d184f206f40e790ef1b3e47546d091d1070a484c6d78621110a36d2909c0e901ce038406d869b241f131401b8288a407124c23e51d1a1de36cc8ff82051b4e09e46cf91d51b420c140fe8d9b01f2079c0328091019e1c1c3eb8775110a36d435983ed081636941498da2a39b17c4291488581d2039c8dc427983fa081487781e701ce01948e891cd1b36369c6d980f9061247fc13c9203019e1c143f1874101ce036c87a827d2212368213cd0ef040a47346d3830903fa366c07c91d10cde198c13c83b100ca1a8434e84311b46102c4429206a39b07f403a920f239a03e48a28dd8a39b47440fe90ef03ce036c34d92130612218c8658191239a35ea8b0c0e701b643d413e91091bad218e03291610f921d1413e8013000e218a907d1d103fa079c07380db00ca484c184921b241e379c0c891610f921d1487a827d221238aa8b0c0650de21c748b0521ba4260c248e881fd03ce039c03280f901e2356c8e991e91af6375c0c6811d21ea256c0b4520fa4260c248e881e701d2039c0328699241e1f5c383874304fa003c06792198c8e485e28390daa41f484c8e890ef040a19bc3318279076206f40e781fd241e485c19f921893e327c414052198d3212c454982bb1bad485e0fe80e901ce1a6435992158c8e37a2909d1d1040a07f40f380db00ca1a6c8e78ddd01f20644902c0790dd21fbc38a9204a4231a6c34c83e31761483e38d9208a41b033c1f687070fae1dd2905cdd705c2374a904c1e701b6019434d8191240b05a408d81d0a3a347440fe820521de019435086990d3a366c6d380f90612481421891f90816481c1f588baa40f43bc0fe8d9b040a369c2058db323fe079c370511ba2361c02902d0ef1b6647fc1028da7061207f46cd80f903ce01940739203019e1c043f786e923a635dc01f819700f1480e048808d1b4248068f48d56a3ff1a6c27f85031b5e41f46d651d183fa081407380db00ca1a6c1c491cf1bba03e40c880790dd21fbc380871523a20c0c71091fd859600cc0e851d1840a07f46ee819101f239a40f380650d3647446c5811d02d615b4731907d1cca024c8fdc4ff019d474606d91d0a3f338cc1c48da2a3ef455439251218032033c89086d4a3eb37bc70d91f3813244aa8f7d1ef1ba10b8612782e0a3df0f2471647898fc61e228f5c30f1c05450e09191428f331ddc3cc51e9812a0b8c16351e5a342033a828c0cf0a46414438051e181f247646ea51db9c36475e1e48e32a1cf1a6487351d581320c5a6b3c1d71af2359a170c09905c20b22865c18d2195469e55682209aff00f401f8d7f1aaa35e46c351998dce1be28c9c12102d1464629d85d30b6944562e98d04a2070f8c20750f18d420bdc17a830f059543ae2718e8a8ed71fcc3b550d580ca03e40f5822102d2455439950cb832e366a854c7ad0eee1bfa838c7c90df935e604a810905d2442a60ad11f1b7d30061198604967f1fa43be4a07a3261eb218bc255062e0b2a4bacb7312ea2cfc09d8a0696e72dcc09c813d14a12dce4da814312952d9e06790eb00f52bc63eb8706959f2b3c6cd819d1a492b3e0ca81931a55272634c841907fd24ee3fc87bd8fe61ef23b4d0a90ed11fa63f587e891371c2406747af9b8a43bc6d34639a1de370a19ac7f30f5d0ca61a9836c839f1a6c19a89c9065224ec31c90ef113638cc6d38067039e377407f81eb15e2039c0748e69159e38841659103006e382c26282fd1cca024c27f916e959f1a6456786471cd52b3e2838ace95e324ec8784acf85f6024456741cf92761a6c0e749df851a391a49cc2cb1c41226e87786a10d3a226c8f08b72913724ec350866f0cc60ec41d5828722060a341dc82ef127118e61948dc5113618e43a4c40916e518e619a83291b8a226c60089c91b7e0bfc350869d16e610b431c8dbd0cd644541778dbb054a092469382c101f61d2483883268c731a7435089c90652371444d8b73085a0f141df863901ce038c34f865d0d3219b418b831b1b76374486a8b6713be2f141c48d9902fe048c5788d78913718e44e48dbf0652371417f83350cde198c1c282871b760ea41dc83b5077a226c15a831b1ba21a6486590d51829432e34f865d0d3219b41f18b6713be0d4c1e887690fee1d641b6813715e304f42ae8cbc92731a6457b83e31539226e0348dbd0cd6092457890f48c730ca46e289c9066a1a8434e90cb1b7618e444d842d08620ee449c50cb9b8a24ec35086990d3a440c88a90cb15ee0f8c54e83b90859432e35090caa22b37143508c0121970bbc1468dc298031a648eb489b866a272449d83290d421a7413c8639081210b41dc83c5113524ee3508099012a0bcc42e49398d361a640ff822d1b32373c1c48bc5175a17545da489b80d227246df83291b8a0bfc19a869b0d3224e444c8bc511362eb4459873d0fde1d3c19380ef01da46648d3493993920ca46e283350d42) (ReplayFast.packedGroup 6 0x1a6437183ff070a1c6c17e83031bb2375c19f89e88e3701940b181e700ea1c6a2ecce690dc6379a140c51902c609e4032866f0cc61a641ed830907120ec490887490bb2373c04787a11c8203ec39081e701d2039c3ab82810e8a1f2438480cf0c6a46e4747475781d2039c34c87568f430e243a147578c6247f23a1c08f0612039c06d80650792071471582cb058e47a412182cd1ae609f4078803d014241c43a2471b959e464c38d87d70e8645822ecc74907124844184875707c609e40f380e701b6019434c88a10f4215b42ec8dc911e2033c38287e30e8222ca3d0c6991142058c13c81e700ca1a6c331866d174e15f483e8dcb09fe23c406786330e0a004c3f187a091e31a6c83e827901ce03ec07880fd1b7e35646e691e9237619346e84757a4221a641f18721838a286228cc22102c609e407480e701b61a6c33786631b76375437183b11c16385c28c86d70b62384c262803705961c561e48e028daf0f7490845198442375470b86d701ce058c3718e0b0cde198c1d882791b76023c0f380e901b6019434d85191c060b2c1638037059a131470985b10df60d0c70280fb23c11bee34d869916de0fac60245198442375407381630dc6382c13c83c91b75088690992050442146447883851392382228cd20501d2039c34c8647013d08860c880f900ca1bec11087330e6a1f8c3eb86ed0e321d5403c819103ce0194002816b0aca03a407085191c8215b42458e388a3303e439042218df6064407c81e700ca089c11087150fde1ba43a78079007600f402187211c8217c428c472185fa0cba28cc0d501b6358c71a91671c7d08860f380f90322088411391170d3a1a64390838507fe1a8410586fb086a09e406a80db00ca46b4047812103ae43740b587530eae359c3f187c91c8235cc6ff86ed0e120bf402c80b300f2020406780430a3243ac73b51ad8bde373a88bc69d0d321c841c283ff0d42082c37d8435032203e413c81e701ce036c032913b0dd21bb43f787e30e2a1ccc3a98227044243746df82fd064e0b3416782c71b7943760f3812103aa075c0b58d671c8235cc6ca82fd064e0b3486e4d678d361a642e985d7235a273237dc721070a064407c827903ce01944e48dc31cb2048437d8df322761ba43f787150ad205aa37dc2791b86023c0c880f903ce03a406d806505c2359c70f8221222e0c0c39a80cf0fae13e427f85030df639d4728513b80ca44ea911c6e70ea5484e34c840911e20e141ff920584f2082c0b18208a3a3035406d803b007a010c6b491671cc124e607380db0486092449c516789c602ca8abc0f92237019404048f1832203e413c81e700ca1c846dd808f23261c5438d87ef0fae1ba438388f1019e446c6f5913b808201e288dc0f901aa036c0328079007600f46af8d79016238141729162a19700f486548f181d2039c34c86db0c8e3862390c721032203e413c81e701d2039c34c88630616191c6e8472183ce433c390819101f201948c987150fde1ba44788d63007a01e2867c19101f20bf443148f180ca06440f391930e2a1fbc37480f901d2039c34c88f110c601e418580410c8e37a2865c1d7014137a671682e11c0123c60c881e701f20c0c431472180ca06440f3872123261c543f786e9032203e40f380e901ce019434c886300f20bf4181830b008247d48f4911a8e43064407c827903ce039c43182fd060636fc8f48dbc84f3039c06d869b04f21c848678e168e4347440fe90ef01d2039c34c91d5227623c490c872091e31a7c34d86630d3a19b4048808d0126375c6b08e27219a41f4887856d0afa180471485f111e11c868ea872123a207f410281e700ca37a47108dd701f206448ab80cf0e0a432c3f1800522cd455e8ea80e901ce1a64186911b8c8e38b2865d1d103fa47546eb819101f2446a6f4d1d103fa43bc6f490cb032235ea6f4cde90e42474410281e700ca481400291cf02d20c148ab52059bd21c848e881e701b6019434d92049bd307f403a80f9228a03c46f48dd8a41f019489c5209860a0bec719511b80ca446a6bdd1d31af537a60de81cf03fa03e407e8de51ab6443c6f48de2a277475439091d103fa08140f380651cd2379c71580f901220c1489d80cf0e0a1f8c38c9208a27703a406d869b2446484c7434721a3a209e40fe820503ce03a407380e101b61a6c1c287211c2e39a46f391d51c5639640488305051a37fc89d9223241e3a1a911c0e901ce1a6428091fd8c8e3a3a390c27901ce036c34d8721219f433c8fe8e02a3c30bfc87650cf84f2433c36b91d103fa37540c882051c1647840f3806501220c1489c50cf807e474c6c046d78d361b5a390c0e901ce1a6490c91d103fa081403287210f1e1fbc3749223008248948678ddca44b488c02087210f1e1fbc37491d523a207f403292251bae433e07c90cea44f0c3471652258e421e4c3f1870503fa079c032807501220c1491380cf01f245141498dd89bd318843268de8a4471c843c987e30e0a07f410281e700ca488c14692211bea374c04883052449488e39087930fc61c148ea81fd040a079c70f92230122489c6fa5223870a039c0709222a44f01941828ddb244b03e4067521b88160cba909c4c5006a0742390c38523a2039c070921324361c84911c24d05111c8607480db00ca01d434d8dfb20fa13146fc8437088a))) (q (ReplayFast.packedGroup 6 0x1c143f187410e3638b416580370486131474485b104fa0e1436b91e70df51c6e13c83c91ba11b8e1408209040e09e43718e171cd2373c38d88f0914314143a1d1691d0d1c6e13c8dcf011e079c07480e701c2036c032869b059600dc12184c51d0e140428c8613090e3a02371c281041207fc10381e700ca1a8434d86990d3a141c45084310dc622ec04780cf0e0a1f8c3c987430e3637547058e131c0a1acc4e449398816301238dc71b0d3a1a8410381ff0862039c06d869b0d32090c1228939059647d43598dd71c4e272620585b118091c6e28381e700ca023c06787050fc61d0438087ef0e9e1a74350820703fe10c413e8385159e1acc4e4871b1bc616c436b4acf81ce036c7108e33058e282e166832a93931acc38d840b13921b5a38dc08f0a0e1a6c34c8c050e3627262d88e3a91771a743508209040e07fc218850704f2079c34c8dbb1b8a36dc6df86b3081622ec38d46e38412081c0ff88a10a0e09e40f380910dc636ec6e28db71b7e102c38d48a18a0e0a0413c81e701d2036c032869b1142073c6dd89c90cd636f48dd80cf0c4241f42628705120e372421b84450fc6371c3c99202939309e40f380e901ce038406d8065059647a401b82431ab2023428c8613090e3722450c507050208240ff820703ce039c07080db00ca023c06787010e0a1c1c3f787e30fae1ba43c987410f8e1b8c3a188a11baa37746f18dd724161acc2d882cb227617a40199161031215941c281829143141c14081e700ca023c06787050fc61e4c37187430e0e1f5c3e387010fde1bd4104820701ce036c4e486b3114216c471382c723d20b348658d6e9393023c07380db1c420b1c8f482cd219635a2450c1e70bde17923d0c69b0d32388471386b30b6233da3a1c0e901ce036c032869b0946131401b8437088a0b2c7118e030ee64332371c5070502079c032808f019e1c143f187410f261c0c3f8879d0e961c043f786f5041207fc10380e901b61a6c371907d0982131426384370e86111428b910f0f4227244508d6d03ae39d24e4c08f1c1a357c02181d70145228603288658c2621923d0c0651baa37846ef87738c26480a3a1c0db01d21a6c104820703fe141c0f38065011e033c38187f10e961e7437184c5086e41f438287e30f261d0c6ea8de51bc2125c8c247438412036c34d80e9040e141c0f38065011e033c38187f10e961e7437184c1098e41f438087ef0f4a0f247338e630be2125c28e46e3811e141c1e48e0b127239942d885d98c4217622f0c3c91bb90a0610481ff040e09e407380f901f603c46db8ddd1bb2356c8f482218792375a104c20904f2079c07380db00ca36646cf8db3011e0a048ff82211b420b2c01b88851b6a0c2c2f0851901f603c49008da28bc303a407086630cda184c6d6857709191466883827e8443082407480e70d3208841048d9f060636cc8ff828104f2366404781e701ce019434d86990a3236bc2d8862119f61acc6d386e31b3603e406787030fe21d2c3ce85d9858218b42594519850209e46cc808f03ce03a406d80650d3641f426084c51b5a131c01a8023086e11143098da90086124c23e878f0f221e4c3f787f10fc61e1436a870508c600640678551023e03e46bb8d9b1b4a10360d681588503039c06d824304920b2c6d042218c8e36d2104c66f0cc6058c28c828104420f6c1c483b10bb21e8420680f107120f6c0b1827904121d0c09083890612039c06d80650792178413e8243048a0b2c8fa8ded1af235822f0c1e70d361d143a087c90fc61c743b9816f07da175c2ed86fb045a2ea2206c3890bb20484047830907b6058c13c81e700ca08243a1840d048a09f43a287410f921f8c384871d0ee6033c0b785e107d91d0e1ed82790412396472084250e861bea3d0c519050208841c485d900ca03ec44287a11d1e023c18488a111e30f2471548a183ce03a407380db0d360b2c1638037059a131487685011d0d1e860328309071203ec44285d9011e09e40f380e701b61e84359850724191e8687291ef059a0b1a2ecc30904f2079c07380db1b9e22cc39e87410fde1f8c3a7877307da1acc6e8864b1b7e03ec197440d81ce0f248fa840d084a1bec0e28a0a881b387c1708df2844309e42068dc5044214640b180e70bb20a043d088a1110a39aa450ce4704f23714047816303ce141c38d82ad23f11d5e3108e208e370c2c03280fb0dc111061678d69221637d2206c0e702c6088413c86e31b6e1c6c07480e70d32376c20c840d242910fe1658dd6881b18bc04f42818442058c13c80e7050210346e286e31b6d1036073816304420a042ec84090a32036c38d87a1081a0bf4181875723f1103649c8121011e079c07480e701c2019434d8699081a399c07e84f9019e1c0c38287f10fc61b543ce874104fe191c73586131cc641f473285b12316035406d8065003212bc01d803d098e02cc6b4440d8f420e2c1c389390242058c032843f04fe1d143e487970882399427f840c888303a406d869b20fa131473184370ada140c241443f81d2039c07086630d3219b43238e6b0c26398c2bb848a881b023c0f380650e121b7c06780fb23a2103400c877b087e11043eec7f30fba19623d0c93903ce01943d0827d0e8a1f2438e819523251e8607380db05fa0c0c71987579c421c8619f82c68e371464110816301ce) (q (ReplayFast.packedGroup 6 0x7246fb85e1004a038c19090511cd100966d9800b0d320094734840708060e142048acf1bce432472c4025879241447158029004a0b2a2f0c1c5038e023c03285e11aee145c8d982f9062a0c8418d89df1c420a0471980f1007a0b448f280a0a20f00ac0764d778bc2023c34f869b1aee026c28884c1098a131c21b844509e202748d982f90642277c8839184a367479c6bbc5e10b6237dc0e481c500161a648d68e650642101c201838508122b3c6f190c91ca117862d8869b0792178401480250056038c07282cb1aed37de0e481c700de37dc8288e69064246bc72c5051811e002c35083c91c56026418b831b058e46941658e171d0e090c12783091bfe01048288e8b0a1a46da828c0650d3203f427a80cf0e06191c3f885130daa46cc7404df78c9201bc2f09201230a0c840058699080646bc2d8869f0d36414404d8511098213140768445069a37dc27852018c9216c403785e10d3e1a6c828809b0a22130426284c7086e1114278809d24020be4190912313bd48062d8905123cf14448dc50519cca0c848d78e508bc316c41e485e123060c6c8d29050a36f03b432691b182160bda8d2c09906360b2c01b869b0a221312828c699236e39ea2f0c3c90b6207140e3808f0016019434d85030bc2414428b81150a1a463c71391d101361304078803d01da131c05182f923c9414628185b1011e002c34f869b04f2026c28884c1098a131c01b8437088a13c48288107224603b418d8e2884f301947138e8501320c5c18d80fd04f1178628185b1011e019434d85e10a2e14348c78e271bae474404d84c101f200f426391a505fe46c28c7c50d22d31a648a7c31b0c8d178628185b1011e002c34f869b0bc2026c28884c1098a131c01b8437088a13c404e90512246474418d82caa247023c883c0fd092e448a828c2f905fe03b416581091c3517860328de31c4e3a1407c8099062e0c6c13cc2cb092e384c12783091bf608260678041220d002e13c800b01f603c407e82091b7e35646e6910f0c9a4142104c5e1040208248a783c91cd1453e10480e701d2002c07e91692372479c078918f0bc208040ff869b0cc619b41e48da71cd63994310914e8413039c07482092372479c2f0820103fe475434d86991c4236847158e2d0d6648042b48ccaa40317840ff86630cda15da8b4c5e1040207fc00580fd01e208248ea888523ce47f41e49168a3ff3a3c2b68db4a2d319b433184750afa1a6c7348da71cd6399c6b4856d221e45a466351fd8cda198c23a857d0d361a647108da11c5638b42b686b31995479e2f08201001603f4078820923aa47441e489dea3c335cc8878e8a93bf39a47338d690b62277a8e8ce2b1ac238a42d8910f1c4d46c670d864d1c51178600580fb01f208246ec85e121d2376a2f0c00b01f208248ea85e11bad1c2e38580cea35b36cc2d88daea32f465c1828307237239aa8cbd1d51c4246e46f946d98fc61b628b3cdf322cd436634d90d8a30b1a6c7318e6920fa16c47325183a19a16c471551698c4239928b3ce21060e39aa8b2c4c51bda11147305117a3de0f246d08e2b0d6615b42f4510b819e441e38087ef0dd201f2875c4c7098143966eb81d51b094376263851ca1b701940c8816a8017082414b800aa197019401d807ca0e315b46d750518412475413c8e5d839e46ec6e84e0d8c4212d2532c69b0d321acc2d88a649be70c149134ded8e021fbc37480651b53010c249807c9aef131471348bb8be24142450d0e91cb11d2637387a88017002c104829b1c61002e07480e70d32191c005422180ca460a005c8bb04f208248ea866b03ce019406489c91aee1d2410491d50192272445d82791b52228400582211b6d228628088a0801709e410491d503fe002c6d083c91b31002e13c820923aa19ac06489c903ce019406787490e021fbc3a786e903fe36a4350800b1c3e4884146804105de0c9c03c8add031a47046c2400b84f208248ea866b03ce0f240e782bb001536a613c820923aa19ac0f380651c5a3a3c86d80cf0e021fbc3a78e5d059e0c9a3a4c20923aa03244e488bb04f201946d491ef00ca09e410488bb019247544e48da90e9218646f648a18d36141c4504ded8cd6079c6eb8dbd22ca07fc0678da11c561c1409087e30e32185c866856d07ba05ba3a4c66b03ce1a6c34c81cf0e920e141e48dd722ca07fc6d08e2b024218cc359856d19f616c48664ddfa0fa3a1a6d4d1d50cd6079c6bbcddd1b8a39ac7108e6903fe0a046d380cf02421c0c3f8874b0f3a35dc31085b1096a005c8d84d7783ce0a0434d8e65243a41f41c28e631acf15b43194acf8322435245dc20923aa22ec44280c913922b3a6adc19123252ea68cb8e8309fa3a22567c19d041247545678065008201e437687e30ea60cac90d82cf1c412dbe38080ce959f37fc1468e5893bf443c73248bb81d2039c34c921904f208248ea866b03ce019444280c91392033c45d87010fde1d3c90d89de9393482417f8e209177033c8b787010fde1d3c90d8e21059e37d2104c0e901ce1a6432382088e3719ac6de82490a3110fe07380db0486092421f42818d3613fc2818e6520fa398a104c209040e0a04371c6e306160c3470546e39c320c247354281850208240ff820704f2079c07480e701b60194350869b0d3a1b8c70c8dd11cd63a3c86d808f019e) (ReplayFast.packedGroup 6 0xc3c8f482c7059635cc1668243007a485405084a703860062053c025001639c40538641079236a407c80f101fa277c18e8acf019136a605380251ce219041e48df7060e026c90b81f5011e019434d80cf0e021c143f787e30dea1e943c99107019238cc8c290dd1cce36a44ef477385a21dca883c025242e029c73886410792441c6fb50dd8136019486e4e75892e026c032869b1ce9441e00583111aee023c0fa8307038a441c73390e91ca9441e1888065019e1c043f7872f0d3641f4005910700ca43ae06787010fde1e9438287e30f26026c86ec69b092e148c28f85d3098e11ec21b84c29ceb479c24084370ba639ae86e84c29b530b442848773a1d64852320c0a71ce200943208e6b0ee603ec07880fd13be0c4c6d44773804a39c405386411cd6026c34d80eb098a111421b82f9242e07d40478065019e1c143f18793238a00946fb8065230a382c3b98e609cd70ad41ed833706451906738800b1cd6190407c80fb01e203f44ef8da9159f35dc88f8de48c83029c0128e6b0d3639c483e8641159e485c04781f51bee0c1c03280cf0e0a1f8c3a08865013e382a567c09f1cc519060129217011e07d40538e6b1bee0c1c03280cf0e0a1f8c3a087930e021fbc3d2869b1ce241f40058d7722462b3c04781f5060e019406781c50c8239d2567c69b20fa002c34c8acf1cc6100c20c8e4ca247448c73e46418e021fbc397800b0c82441e7319107223e17c46f04e7580161a647058e750805190638487c90fb20c1c3204d7781361a6c6bb5123860e002c03286991c2a399c1248613080e0e1414151078d32398c201911f081208946f04e6b8792029a6f6c445021213c26bbc509022e441c2624acf80ca125c04d869b0bb6175423d851d086e131c26140a7804a002c34c80a71aee4754710831d080e100c06483850746102488f8da11bae04840e28ace9aef00940538df71ce2026c90b81f5011e1a6c6f68e6b01d60be418c830f098a46147058e33088a184c07d8d771cc139ae6f68025014e37dc738800b0d32486473586e306020c2c2018e051ceb10647044e6b8d36026c16580370986131c2628509058e0b3483e921703ea023c032869d019e1c043f786f5242537de3688e6a9bdb029c34d8e7120fa009490b81f5011e01947168e031c420c2c6fb9219231a37b26fbc0251c5a380c18591831ce2026c34d80eb098213142638437088a448c6fb4ded8e32002c34c8407070a44d46d091af1c3d029e738809b004a485c0fa808f00ca1a6c6f680eb05f2131422280a723aa0c448c18e231c36010c24980fb2215029e738809b0d3637b407584c5006e0be4893830f0592029c07d80fd1b5341448878e3e814f0b34012869b1ce241f404d84c5088a485c0fa808f00ca033c38087ef0dd236a435982530a2e443c0478065019e1c043f786f501361a6c26084c7038a029c73a8d5f0c2648326d4c0651d0636a473c51279ce2026c34d8ded01d6131421b84c1098e0be401291831c5a448c90080f123a137b67388025242e07d404780650d36486489391d5230637cc067921d207e37b4711521d8d3a0a5e14b8652a433026c00580ef01f603c407e91d1059600a407685091c7e47a46b85127804a0f6c371869b1ce241f404d921703ea023c032869d019e1c043f786f5224e480416382cb059a00dc26284c30a12131c909c65323d2484c90ac03d0149484e6b88d5f1ada125c3098220a4031acc0129217011e07d41ed86e300ca033c38487c90fb2460c70186418c261902893c09b011e1a6c71682c705960b3401b824f098638042639127008202946ba4e718b62480490985b11ce2482a902c565030939c60129217011e07d490082f900ca16c41878e3b01f6033c38087ef0dd2037418b8e89063239943599205241a083c8238e712423010c24f807ca41b033c38487c90fb21902905c3c91c4d480601285b11d1248047138307240a485c0fa808f00ca482c06780fb0ca238ea905c0250b623a249008e27060e07d400580650d321c143f187190e820f247328407070a480c70992110191480601285b11d12485c0fa808f241a4804905520d81f603c471d91e91add481601285b1240a483471383c92427471c732520da42e023c0fa8e8501fa019417c80cf0e121f243ec8e8906320c3c7328e3b0d6618fc313916ea40b16c474280fd004a3a2490b81f5011e002c0328699240a482c7138307019e1c143f187190e8248341e48e65080e03241c292118746447c8d68d5b1bc54836183800b0d32384c1e48e65080e0e14901520b80ca026418b82cb1c2600a401b824306161464243820ea40b16c474280fd004a3a2490b81f5011e002c03286990a2a11d49008e27060e033c38287e30e820f248c28407070a480c70983971ca1480e03290f4a403039406f80250b623a2490b81f5011e002c0328699062e0b2c70980330486093c1858dfb019e010438087050fde1f8c374874100f209f40c4838502fe101c8d683891cc946de27a8065087a46da8f3c065236f125c23e51b3883239628d1c2cd234546c603283170596385c1278309041237fa828c0fb01e2358a6fbc5b103ea023c03291d1219a388c078803d0a06124c8854d77892608822f0c50d0c8d072604c82cb00521a8404c82c7059603b412791b0838f11ec03d856503120602012c1c7038a))))) (q (q (q (ReplayFast.packedGroup 6 0x364a884c1f3011e019406787070fae1f1c012910923cf385c70c85671afd44260f9808f00ca033c38287e30e8203ac06f80250d361a648c5861319ee0f241f586b31c564424141518b83e6023c03291ff019d441e3f8879c9adb026418780ec8bb3026c260420f804a023c032869b041e17647358d6d1cd2398c0fa807320fa39940e186e31bee033c38187f10f3a462c8f34e6b8d3613e427a87429adb176410780250016070c37192210d3641f404781f300ca033c6b68e6b07921c1c3eb87c70e061fc43ce81f3004a023c8838de89cd701cc8c54d6d9ada0f2434d907d0e0e1f5c3e387030fe21e740f98025011e37a473586b30bda1792910c69b0d323a0474186b3121e0f24712921d861e484a90cc065019e1c043f786e900fa001c28c521381320b1c906c34501d91c8e08982388bb3083c012808f00ca1a6c06f80eb09e61c8c7348e6303ea41f42898e650dc637dc06787010e061fbc3f886f50e961e748f38009002e48342ec8e20a41b2b3c1638d69059a133405251e79c1a12bc71084cd159e35a2883c5170d3e1a6c34c8e6b0d66179428d84af18fa433456784ec9cd73a1c71584af159e13346b94723841e0194012872309e6023c0f986e3019e357c250869b20fa1c0c3f8879d004a1a646b691071cd61acc6284e6b83e613cc07580df004a023c73551078e061fc43ce84f301b2037c012808f21b212bc26384c9099a39e46ba805b016539ae8d88e871c1a38aa6bfc6b30bd135b638087ef0dd2441a6afc0eb01be0f243908e248e4707cc27980eb01be023c28885131cf6384418480cf0e021c0c3f787f10dea1e7439184af00120f247128acf058e35b416680a48e4713346b68acf08f30f24712420f804a023c032869b0d3213dc24b8d7f03861b8c1078e691c1637dc0fa8613019e33dc38087050fde1f8c3d287930a46175c735420f9afe070c371849709ee009404781bd0016019434d866f0cc607cc06787050e0e1f8c3eb87930f8e39ac2b287230226083c04d84c5005600d4076830f222e061c0c081a70751083e38287e30f261c0c3f8879d08ea13dc012808f08f2479c906820f0c2612bc70684cd1c062b3c6af520d8ace3a3a23cc69b0d3210f423c8e871d1243963598cf68e47019427b849703861c143f187931cd61c0c3f887230e021fbc3d286e903e61a6c8ff90e501361304263851ea1cb145c34e869f0c02125c27b90e523ce184c70b91cd1ba947fe1e48de8a1cb009404780650d36002400a843d08f201ec0e58de30426339a735c47508f6120421b843d2366083c7444d7f892e13dc012808f00ca1a6c34c8d7f1cd2382c0fa864b1bee1b8c30980cf19ee1c0438287ef0fc61e943c985230bae12026c0cd69159e38826bfc49709ee11d428b8325011e002c03281f30c961b8c28a80cf0e021c0c38287ef0fe21f8c37487a50e461e4c909856523fe35fc7358189033e01ec004803f23ce365c3098d809cd7039406f869b0302483401a85eb1cd535fe072802500160194337866321ca061c0c083a90312068c03d80411afd47fe04781f300ca033c38387d70f8e03ac06f8025037a445c8ff91b1059615b41218da91b3d484e38287e30f261c0c3f887230e021fbc3d286e903e6036406f849709ee0094047800b00ca1a6c23d8481086e002400a84c300f6072c2638189079214746f485eb0426184c11c8dd4a41b0364072866f0cc6061411f84250751088603287050fc61e4c110847aa1cb07cc07580df011e00cc08d81230596072c1e490e4844307cc047843d07920882900c0cf22a205aa8f4c69923c30c843235101819e1c0438287ef0fc61ba43c9910108f5444e0de869903d2444c6ee91c58746101a8d9c69b231b026c26250d7a1ae03b28c2c7a50a45449e038831101d935c66b88acf1c51448e24e851c83871a640e14aad81022ab411350dd8d324372053c1f3011e029a883c0652203002403e4a0b94160b226fcc0990e0a1f8c3a087010fde1d3c374830d0016019471c9101059a0b240198243049e09f46fc8385071244ec6d6818902fd4406186832a9b5301946d44de98e0a1f8c3a087010fde1ba47168099062e38641ed86e3001601946f4830f048a44ec165827d031200a40198385071205fc6da50dd863e191a73bc38910c539c67388e7b1c4a13d48c78e7c9ce313f427b8e27231e3a12384c2ff06123812110ce27231e09e20e1c3150c8d029e09083890c65009634d8025014e070c83e8e8104421c241e48e69114243e40f4910091433a3c45083070a0a023c03282491b53184c28c470981e203f48f04221804a029c747869b038641f474085050136023c71583171c2e0c2c3098da90e1239a40f982209b53029c71581c301f648641878e40844336a434d907d04423a026d4c69b20fa3a0424984971cee40fc74541c3814e070c07d8e4101fa19447454acf861e47a20e1c0a71d0e070c5678e689143385c45080c8959f0094053809f00161a6418991b308051c26047800b00ca1a6404c8317063227a470b82cb080e100c166830b04860e14204827d0e8a1cf43e487ef0e121d3c067832703d2390488f8de693bf475447841c3814e23c405380251d1e140404781f300ca0c3406781c31c82190604c830d22de0b34164824f05ba37fa0e1c0990e061fc436a87010fde1bd4053808f00ca) (q (ReplayFast.packedGroup 6 0x385c7208403080e10241c286350da638aa31ac0eb01be0b2c1638243059a41ca104c0eb041e023c00580650d32082420383850c6a385c72082fd019e357431b4635841e18d415a86d122c60c0c70246d18c6a002c34c80eb0412101c1c284030812144424b820f011e019406787050fc61e4c3a086d10f1e480c709478f811e019406787030fe21e74012843d096a0aec8b846d181d6019471d843d08f638c42b691af1b4518d6075800b0d32082420184090a22037c24b820f011e019431a82cb058e093c16686370da20bf46f5804100fa1bb43f1875306611b46075820f00ca38ec8fa843d008201f437487ef0f1e159c23d463781d6037c00586990806102431a82c7059a019406787050fc61d04876800b0d3203ac203838501be45dc702463580ca386c70182fd0dc1082607580df092e023c1048e69236223c2104c51101d6037c24b820f011e019431b86350596093c13c8e0b1c6637d417e820884f3145c1078025011e01943848279019e10f438187f10f3a12d431284ae8c6f144406c80df092e083c04780652412033c38087ef0f4a147c1e484c71cca38cc26684c922de35a48d18e608c6b1444107808f00ca386c710822185fe033c2b38220841f0094005869b0d32083c03891d5062218dc27986d12372485c4ef8df71d16045c07689110c6a24224efd21711e11b4627984f709f613d486e90d88c6f083c188800b19822c5c107831123aa01c4012808f0016019434d86990c6e277c88f8403080e10241c283a31bbe46e43688de1060e033c38287e30e32356c08b8d7701da02544848621106a378c0eb8d6e9bc3002c7148dd71b42045c0c8812101da435404a81d71ac1377e047806513e237a418380cf0e0a1f8c38c8d5b0a1637826adc0651bca356c6d849df8c6e2c5c107831123aa01c4012800b1c9a46e46ef89df079243a26efce671bee045c6bb8ddf01d943a634d86991c5a388471486b3022e24440764e4d93e20f24733850b1cc537a64508e8d0a163a0a4f8ce290a163892450c50d0a2639f231bcb17041e0c448ea802500161a646f4840721d20e141d189f10da2393445084750cc619b42be86369c9b37a4107800b0d320c4420383a3162e4754012808f00ca36c46d08d77060e36bc0678e55220e1c0a31bc08f0d361a64090856d198e332c31b86329bd32c5c107831123aa0094047800b00ca39348dc9167019e1c0c3f8879d222645940478065041e47541888e4d2372459c6f44e4d9c9a462a884c50d1d15393658b820f06224754012808f001601947269167019e1c0c3f8879d2212444e7108e671bee35dc72a8e64a213023c0328de9819e0f2458b820f06224754012800b0d361a646f48e290d6635dc67d86171c4d39362868e67079238a258bc20f0622002c58b8cc183e6444c88f8d6c962f3304107800b0d320c4420383a3070a43a488f83db162e475472690dd1bed33061078cc113be39a26efc7371cc933060478065162e083c1889153232e033c38187f10f3a4754012869b198244246ef5153a2a6462e734916593be083a8a9cb17041e4754012808f00ca1a6c6609167019e1c0c3f8879d221238846fb8e551cca026c8b25109962e083c18891d500e200940de800b0d361a64884811301da244435991eea2131c1c3eb87c7041e475401291ff0d6617941e485f11bad3306107831123722c5e107831123aa002c34c8b1707b6447c20390e922260e141d18cc11bfa39343684de19b5a356c6f04e4d811e019470f8307019e1c143f187191b4a464c0c88dda9bfb144c7264cc1962e083c00586990622101c1d183db223e444c87491d51bfa1b4466088a09cab10f47064d9388f6005421e816f1b5d22864508e2a9983125c23a8025011e0194331866d198215f418380cf0e0a1f8c3c991530d361a646c94dfd962e083c8748e590cda2c5c107800b0d320c4420383a30cc611d42be8517223e1a7434f860107b6444c8ea8025011e019434d8cc11bfa033c15e8cfb19d2175c6634dfd8a222c5c107800b0d320c4420383a307b6447c88980650e0a1f8c38c8dfd1bc636bc0c881210ada05aa6fec7050fc61e4c38187f10f3a1c043f786e9092e2c5c107800b0d320c4420383a30806036406f8025011e019421e847b095e15b426384cd2196355c1a180b4998319b433184750afa145c34e869f0c021a6c6eb8da10be215b46604ddf9c42398c6fb907d1cca188426584b29b27331c2408631199511e623c8e629adb07cc0fa8e68962f2c5c10791d51c3e0f247234b178526083a4f8c64d1ca9083e107831300162c5a487c00b0d320c4c2018419223e376a481c9f1019d1d5e18190f48e6f1a6c04c87571211083e10787370ca2399a39bc02500161cdc279869b1206485c74785050a02377c910490389e6070a39bc20f004a002c34d86990e6e070c4818e171c2a38643598117121e244407683c923d5240e0f9808f00ca083c39b81c30dc6033c38387d70f8e240c8c583c900e6002c6c98e8b1c56045c6b64d9380e607cc0128d5f9afe15942454a6583ae2992481c02500161a6c34c922123fe184c4818cf707921acc90e8e2a8e6f07cc107808f00ca037c075864b0dc6033c38087ef0dea1ba439b91091abe142c1e48e291ae20b8416582c7007a37f4010803304860b3489d8265014206241b3813902ae) (ReplayFast.packedGroup 6 0x1940499195236d0096005808101de03e407d80fd004a07248288dd91c7e025404f83210a1a432486b41c9804a020407c890e804b020407d8025057a475a012c025010203ec07880fd0392083c34d8699057a41447198e431c36025472083170d66088471c90471c6a127c62846d3866e03b215ec08101f603c407e8651041f38fc73383c91ae1072604080fd01f6002c107850d0c9a475c0e44281834e08da107c08101fa03ec3258e3e8103083c140809f0502020427991e88503020415e82811cd10af61e482bc8da308dc2ff46358dae1bea15ec081057a485c74785050a0218d231bc40b0df518d634d87428bc345ec72142bd8102094c15e90cd09fe38aa15ec5031c55094e2799168839338fc70d831b0391020610782530102027a13cc0650c69020612982bd0102002c34c8321080e09e417d86370bc20e140478e15074643746d888a1221204840f88d668c6f0af413c82fb00161a6412984418642101c1c2840308120194369427984a60c8415e80810c92002c34c8407070a100c20480651c52026418b89e905963854166824305fa41ca129c2bd0102083c012808f00ca1a6c6b6825323aa272406787030fe21d2c3ce8279088218dc1e48e671bee398c83e8e650e6e188470684b3002e131c16082cd05a235a408580b68c6f110413c80811ada023c03282bd041e094c8ea89c9019e1c0c3f8879d0e021fbc37a80250d3618dc7338df71caa399404d910f0a121dcc6b446378792110613c80811ada023c03282bd041e094c8ea89c9019e1c1c3eb87c71c42387c2208e4d1c4a18dc038848a8c6f38b401285651afe23c2220c25323aa388413c8e2d1ada023c03282bd041e272406787070fae1f1c0388025037a002c350869d08821b5c37d8431222e23c40d392051afd11068ea839b23f909e604082530d320c7c13c83c90bc2399a13cc31f23aa1a642f08e2884a702046b68025011e019434d86370dc6033c38187f10f3a1b4412983c91cce398c6fb907d1cca383421d90471cc1094e36880811ada023c03286370dc6033c38087ef0dd2094c7338e63208e484473042538da202046b6808f00ca18dc37180cf0e0e1f5c3e3802504a638647088e1500e6142c6af8e1684a71b446b6808f00ca18dc37180cf057a083c1298865013209e407180eb088237e48b782cd090e00dc1644441857a023c03280cf0e021fbc37490d91d061104823807d093e39e2432c6d10c6e0af4040820f004a002c350869b0d321a741918e2d1c4a393403988f10d6624440768115086224e46eb4279813209e415e46d19ada023c03286370dc6033c38287e30e821b441e48e0b10ca37da368c6370dc635b415e808f00ca1b447058e211bee026430985190f1f090c16482cd22dd1b4601286371ada023c03286e3019e1c1c3eb87c723ce009431b8d6d011e019437180cf0e0a1f8c3a087010fde1d3c15e86d1013245bc19782cd0dae0b241c2824304f91b4623a869b0d3238b46b5861307d633da13cc2cb04f20b1a31bc6370c9202041e48e668c6f192415e80811c2a38a4733830901320c6c16582c703e609e612182cd04f10af610782bd013e0af4040820f1c7e1a6428691e0857b02041078e3f011e019471981f30c6e390c18680cf0e0e1f5c3e382bd1c72142c0398e331c8607cc0128d5f1c810af61078637004a08848ea82bc8c6f083c0408e3f231e0af615e8e1a8103020427b8e6a88f31a6c8bc40818a2e083c34e80810ca511060478065019e1c0c3f8879d004a00ec0048007007a12bc13c8d75098e0b3405c4279811e019406787050fc61d0401290ed04fa0e1436b40818102002c34c82790642101c22090dd072e37f2220c20f088247a400586990642101c1c2808f00ca144c7088e8105fa07d456980cf1aba3892220ce390a2647a213cc08104f2475486e851308f109e66b680810c6e1b4404780650d3209e4705916905fa388432380dd01ae45bc16682d1088109e61e480810c6e0bfc36891691c4a09e4039849d090e110c71146d1804a023c03280df01d6144c6b68e111cc60c2406787010e0a1fbc3f1874f0e8245bc19782cd0dae0b1c1c290f51c4918de1078e390a2645a48ed40818a2e083c34e80810ca5088634d86991c6638147218e4104131acc3098cf68103082434c91e1041243746b68209092e083c047800b00ca1a641109209019e1c0438287ef0fc61ba43c987410792382c87a807d01020e1400481890c8e11ec071856502ce06146d342bd841e475a110c20f04420af438482fd1c150af61108209092e1a648a78279811e019406787050fc61d0438087ef0e9e1ba47018e2100fa001c13e83dd065d08861078e331c36469413c42098a2e083c34e8653041203ac0058699044235b48e290f88443144410491d501d6125c23a820f004a002c032869b0cc61a6433682210806101c2048385072e0e8c2be86370f1e0bec36882bd198d1e3e24b820f011e019406787050fc61e4c38c8d930da239643c790708da339042b68da28c6f11d47158e271b4210f489a856d0e3e1e6423d42218a22036406f8497041e023c03282212412033c38087ef0dd21e9486585230a3e131c2f68e87099a02cc6b942218a2208248ea8497041e023c0328e211c56088470d42098a2e083c34e865301d6083c00580650d32082406581f51ada))) (q (ReplayFast.packedGroup 6 0x2c01d81d30ee6071c040803b004a36ec6df82fd057a027a0e3c00b21fa00ec0e3830d8016074e34c831d080e0e5c0128dc2838f071c3b980fb01f200ec0128c151b6d071e00581c721fa00ec005869905f2100c0128dbb05fa47746df41c78ee602040128dbf1b9636ec0e384ff1b9d071e0128dcb012600ec00580650d32033c56987050e0636f43f183210e8224ac203408180760094005866f0cc61a641898403080e106431c83ac8077009401d87731b8900ee040802500760c3403891d5062211e4107869b20fa026c012800b0d3a071c6e481d3006a130426241c78016071c87e802500ca36fc6cc866b1ba203ec28280cf0e0a1f8c3c986e3236610dc2228dc7092611ec2b68dce838f0094005806521de36fc3358dd101f6141406787010e0a1fbc3f186e90f261b8c8d98035086e11146e380430926071a371c69d0983142432944798a224372186c025041e0204384869b007641f404d84a3004a002c18684791b92384407d90ef03a60494260430d810200ec38482bd0d3641f404d800b0cde198c34c866d061a43bc0e983b1006a13143a585091b6238547468e8b0afa0e24359856d174d0c3638482bd094600940328dd11b7e36ec483850501f61c6c18691b3088a371c249921921c2003c13f430d804a374428284a3120e36ec34d85090e6e37341868904857b1a6c83e80250016019428891a5236600d422290c71b8e36fc6e4866b0086124c07d807d0dd21fbc38080cf09ee19246e6403b857a228415e86e301021d0c3b980251ba21c0c6df8dcb1b9236ec0498501041e03ec04c802500ca033c38087050e0e1fbc3f187d70dd21d3c3a087c7007636641c4878f04f900ee07d8099004a373c359803b0066282a01dc07301320094032890f227601e46dc803b0086093c01c84431b8d243e012800b1b9e01cc032818902fe06041c2856504fa179c00385a100f91d0e15e8743114347543b987028f5f243c6da4743857a0204371877308ea2ea40128dd11b9636ec1078613012600946df80fb00ca146412291ed1b711cde04c802500ca03ac1658243041e146215ec2bd001643f439b44c19b5a13046c74737804a372c01291690daf36f430e81ce89830e240c68862862348244e48e1a857b020400590fd004a083c28686d70a2613cc0328dbf1b9637346e78dc905fe024c24b80cf0e021fbc3d282218bda148a040c025039e002c032869b0c9602046e287af1bee025c0e991cf006a04946c5818d0442024418386211cca41f42628e6309e6142436b8e671cd2125c0fc8b6684430204110830f1c410206325800b0d3e1a6c15e808123aa0c4487e87430e06145c04d84c1098a37b48934081857a0094005869b01021cdc04d907d098a372401a81d28e6f020432582bd001643f4012800b1b921c0c039921c8103192c37182bd004a002c032869b0d32083c04084a30136131401a8437088a431c6e38dd11b9e241c24985050d6611f449987930fc61c1406780f10dae443c6ac40818c960af4005808121fa1cda3b9c00b21f91cde012800b0d3237346e88dbb1b9e1c0c08b86b30c260264187893101d902063258025041e1b8c00590fd01fa11d45d480251ba236ec6e5861301011c0e0128e5c857b1c0c15e80eb01ca192c8ea874321de1a6c06f800b0e6d1d0e01281cf001637346e88d7723750af60128703041e03ac06f864b039e002c34d86e30e8637a43b990ef03a600cc08d8125059627c431082bd20fa35dc73e42bd857a1b5c2858e7a8ee737342858dc88e87198c32584750e0603ac012800b0d3219b43a18d771d1a373470a8e8b0c2643bc3598db10afa15b466e4743804a083c32586e3001643f427980eb01be00940e78dd11b76372c8dd8093159e0b2c6ac824301e236a2381c0eb01ca037c325802500161a6c381820f114247546f987430ee522860128703041e192c37180fd09e603ac06f800b00ca1a6c3b990ef03a600cc08d812505960af4251907d219a38446d68d8f01220e240c6914c857b13cc01281cf00ca0af404880cf0e0a1f8c38c89390c42384c6d788a11b2124e60328db51b2e228470c42bd89e603ac06f806500ea0af47018da101260e24067915119e91dce07e84f301d6037c01281cf00ca1a6c6e48dd120fa46ec6e582e1159e0b1c0498db91ab20b340678041099a468405247038c961dcc877874b01ca1a6c06f800b03a600cc0758702921f18846d048a18712336a3a5d0ef0cde198c1d8847501d6037c34d800b03a600cc1658df3024a046c01a849701fa145c279802500ca083c28a84c3098e22843a591fd01220722450c025041e37cc03286991d1e38ac70b8db31b2a02443098249071206348888bc08e9737cc07e80650e96219404890ea90cb38b43098e028e9737cc07e806510ca02443a548658d3238b47018da10d660e245e04773804a073c6e8877323aa18646de4773804a374434d86991b76184c6e790e5061b00946e88dbb0c2611d418680fd0a2e13cc0328699041e14546e786b312661d2e06787010e0a1fbc3f187a50f2639d23a1d0ef0e6f074c01987038cde198c144829307551bee1848e028daf009400580fd21fa373218bd1250dd10886012800b0d363714710809704410af6012800b0d36372c7138221a302074a107c1f703f636cc8778dce8393033c85b87008103) (q (ReplayFast.packedGroup 6 0x1acc2208635180a0ec40d489cd043a086c2f280cf15e21f1a040c00b041e0204121cd4705623942107c20f06361a648c340818d420094107809906360b1c165824f05ee090c08380290e1207cc047825301da1434289916b0bd2115415880810881115618d8099058e0b3422a916e8bd3002c2f48d368487083c18d8099058e0b34012870903e6023c1218e131c76378c034840b01fe094c8764243804a083c18d8699230e1a8404c831b058e0b2c12782f700520b34129869d0d4210c438481f3011e18e4335810501da1434289916b011e07cc38482430e021fbc3a784c51bce03fc90d466b801634c4695914500d2102c876463980161a7c34d86990d3a34dc6ec8e41020a16c4076850d0c0238fc2f88bfd07c633b2107c699041e185e0739186898300941e486a105e619bc33183b100161a6c6998e1b1c0638ac6d085b10712110454682a515b9083e9058025041e02fc1e481150e1207cc0058d331c36380c715806d00d213fc2d88441035e29d40058d33035e01b47158115011e358407a80cf0e0e1f5c3e382390bd6178c2b285690ace36847128181006a40f205fc0bf041d11e638380ce817f1a743508025086202fc23c83c9098117a672084c58b620ac422044c1809e0274088806d0d3a1a8421885170cde198c70d8dd723a218dc22083b10352022223cc3c90d36386c6b08dd71c56075c20585b11441083e01280bf041e0c3618683c9009e04340368e2b0b6211040d78088861b1a7c27683c906191106350866f0cc61a741d4842d0c690c3635082f30d3619bc33186991c3635847158e290b62133455b8c7d15ba0fac15283a91719083e01286a10d3a10c41e4820e857b0b348cd4243848638fc6f28e8b01fe47ea121c4f5019e040c0808dd8841f1a7434f86010d36386c6eb8e2b1c52102c2d885f117f902fe00583c91a65009601280db01ce02fc44287211cb902fe05f820f0016351c1558e50841f19bc331820f0762192c15781d380161a6c34c8d311a4a35448258d4f0712074a107c64b004a07fc157800b1aa2353c69583c91a662b3c5328d1c817f002c0e3403b817e38aa012d1f10016071c047803b004a026418782cb00520b1c1668acf05c207cc12182bd055e002c1078d46857b045c28580ec841f002c6a885011a6201a4107424380760abc104c00b0d361a646988d511a8a412c1048d4e8077009404c830f05962b3c005869f0cde198c336864d09da090c289803b1b9e37246e28dcb1a4e36ec6e68d59057a13341d88d990afa0e242b68b8a8077009412185130d3e2b3c32684ed01320c3c16582b500161a6c331866d007634f47328e671b0239a473182bd099a16c46d3857d0ada31ba121c099061e0b2c01492128077023c01d864d004a026418782c7059a0b2c56782e1056a45ac738830d057a090c7098daf1cf63a146b78e8706120e24090856d01ee18ca121c6630cde0ec48b5808f159e193404c830f0596090c16382cd05c2110409084790b620cec31a44799d163a046ff8d73087a011c26680f7014a006436c86f888831a7c276869b0d3246b46d88d57099a31f41f58b8c861b002c1078d46857b00cc014866f0cc619b415583a90ae6061a107c00b1a62352c6978d1d0612011c26680f7038747940524025804a00ee6b6820f1b890096005803b1cba00941e481c6804b00ec72e866f0cc600941d88e211c4e380c6d08e2d0712070c23a869b0d3238ac8c181d38d662ec20e1ce2d1c4a219430b8bbe807700ec36b8dca8077009401d864d062a19bc33183b100161a7c34d8d331c42389c7018da100da043c1c481c30a2603b404a889d112213b4254888a8387368434d86630cda38942be8e2b0ada16c45d0402583a6009472e803b855e00ea012c1c3004a002c331866d0a260af41868d26857b144c012800b0cc619b422082bd061a353a220c00b0cc619b46a3830d8ae60c3215ec4f3004a044c0e9866b0b620af43f887c50076069418685650bc617ac1a4823e861b0694037866f0cc6061415583a8857b16c428984f301be044c326869f0d3a1e7401d81a50792399c731843d095e131c2668d69009e02d419d85fb047d00ee00583c91a790096326803b057a37346db8101004a070a15ec1c30c9a074c01d80250792399c0808ddc84f31c1c3eb87c71c56002c69981a51c4e38b42808dbd1c421a6c34c86b30b6217942f4858b1399074e0058d330556387a05fce2d1c4a21943d0403b80760c141818e0a80771bec71040258a2645ac279864d0cd6002c0678025069200ec05f8d270556370a05fc00b017e071e1578d3c817f0e14005863520960aac72880818b62396201dc4f30a2645ac06787050fc61d0406f8315007622cc6dd403b89e6144c8b580cf0e0a1f8c3a0866f0cc600ec1d490f51c16384c70b85b10c6900ee1e4800b055634f2012c7070fae1f1c2798e271b7a38947148e2b1bae16c42f885670bc5002e3b9803b061a1dcc0e9809b0102071c05f80cb00760094005869b0d3236ec6df82bd1b7a0c642018407059610241c2803704f2131215ec081004a36fc6dd803b013e071c05f80cb0076002c34c844083a71dcc04081c7017e032c01d80250016019434c8dbb1b7e074c04c89e906320b2c1668403080e090c87141d3804a071c05f80cb0076002c34c8703088236f20e3c00b21fa) (ReplayFast.packedGroup 6 0x3e4032842a8c7301a43ab46378242019c87942c381320b0a31ac05d20fd17a6039903c897b026c25e40b9812a02e205ac09501690dfe33d837e870319ec1c044bf813612fa261c09b09850a2603882888597026416542c581320b12164c0990591179634c86c28bc31a6435f45c38d321af22e0c6990d81157633c855c8b7b1a6c2de45bf8d3616fa2ddc69b0b81158e34d85ba82ff01bc0bf418580de06120c3c06f030d02ce04a80b28163025405840b7812a02da0c1c06f0305060603781808ac319e42b1455f8cf2157a2adc6790ab5131633c856086fb19ec1be43838cf60e0a1bdc67b06f5073604b81cc83a3025c0e844c18d36170a244c0730911122e039848a8963068c8a1448588961212256c071205912ae0058d36891b002c69944878016347222ac00b1a4d11060058d3c887f0c848da443380de07fc0d3817e8857469c03c442783fe01bc0cf90fe87db17cc2508aac865b1bb43f18753065d0c4607d86dc861b01bc0ff81a502fd0b1e1eb82ee857b109c35742998532075c0ea8ef285333c440ec8f5284ff0bfc07f840b065909e601b8276847f1e942904209804e00d424341d380e612320e3c6a50d5a10b20d7c4330d4e10aa067c7770f4500961048e51019e476401240cf8412391c01281c70412083c04981bd0cde198c87783ab039e1a74350842d0c6a12ac06791d5051e0c440d783111c62376c0fb806701fe102c89e90ec835f024c8778d9b1b460c3420581ae819f00940de866f0cc643bc10483ab039e1a740e386a1085a18d42558093012e08fc13c870903a643f407381e704fe38c414c8ddb225603fc20590ed019e1c1415d87e31b0a1c6415e4299a3a6009213fd0ef1b36368c07f9206841300948ec82088437023407a82db008e0282104c025038e08240058d470532384c1528dfb048a399438490ef1b5e019c1c4827d0e7a1fbc3a78e3b037a073c6f180ff08160c9c15d82cd0962389a104c2b1058d074e34e86a1086243bc11f866f0cc60ec41638093037a073c3848635095612b4254830d21fa039c06a81d31baa374c1c4843f22c21d143e486df1af6047413f41d383ee1c24877823f0412474c1f680ff0816074a104c209043611042058add21d911066b18def1c360b5402381c287db08fc7028d871bde47e4122896505790c368778d9b1b4636740f680ff081643b416682cf09623682163c00b0d421a7469e8d3723b20bfc21882c6835f475403588b11b5a06bc3d742c7812643bc0058d37228a3494695806703ee102c8e98d21023a062c6a784ff019e1c0438287ef0fc61cbc38c822702d205ac1c285d30c690af608e818b02d1071e00581c705260a5469d427f809600620e3c02523b2071a13cc2791b49083e0058d3a838f002c0e3802521de19bc33183b1055e083a13cc3891c1108fe03380691b3d083e0de81cf21de002c34d86991a62351c6958d2500d20c2404981ed0712192c6a885010c4234cc25882e1159e0b346978d1d01e6011c0e184a917621acc6a74025801600941078d270532370a107c0250016083c1e4823e848701c40ff839b02fd08fe01291d5243d08960ff80ec841f34f414c8e46841303fc0798d6283a70af487641af8a264372012c025017f370c00582b11a4d020604c903a807701548204025804a002c69e82b11c8d0096005824303a602fc0408025001608240d7803b041e353c1588e58841f140438481f30cde198c2d886b3088218d41d881ff034e0ac4047863d0d361a64486821b189a035c067823f0e0e17ac3eb87c70bc900ee4788025017e074c33786630b620f2422086351c0600ec0ff83b0835f390410785b1035e1102104c00b0cde198c6a88e8f0b6218d482f83b083a7009400586a10d3a10b40e982b11a8d074e34e80250d4210b405f8081001608940e982b11a61074e13c840900d209fc158800b0412412c6a786b30772074c0d381ff0d321a6c4e680730132002c350869f0cba19bc336817f0066048c1648d210aba0b946548381027a2d4213fc501035e1c240f9808f0436038c07382b10016412c6a78c4d0d66033c38387d70eea1f1c1f68d7f070a15940e981a7030909e600582b11aa106be04c800b1a6e04340d782a504f2008402790f1059109e60058d37011301b404442258d3a0094350842d044a00ec38a42258d3a0094350842d017e0204337866301aa07fc1d884c103a60a94177919a807702048f7866f0cc600ec1d882b103a500ee05f8501044a041c04a8081004a0c8c03780ed0792002c699803b0a160c32112c069004a02fc10780810e1207cc04784c10792358407a8279019d083e1e48e1a817f1a7435080250862020438480bf1c2638ec6f18069081603fc7438de31d1207cc047869b0d32485c35980cf180a1c040e287ef0e5e17bc11240bf804a020405f827f0d3a1a84012843101021a6c16384c50816115470c86db1c2e16c4454820e898b13146f344558d3a1a84218845501fe01a4280869d0d4210c4107850100d207cc047864088ab03fc034870903e6023c74792170b62033c22086370e0a0e143f18741054a09f41228e00858f002c34d86991aa234ac8258d4f08161acc602427f8d3a1a84218800b1a6e38146ec85e11c8601a41078e4084a701a413f421b81321a8489682c6841f1c240f9808f0d3619bc33186990b62)))) (q (q (ReplayFast.packedGroup 6 0xf741f48df307923c74762842b1f8537ce04d80950132025c7ca8fb11e0a3e9475884d101e60b6401e807b23321c6a48bc68506aa0db43bb838e91bb23742ca88fe91cb23942ca89169bdf22342ca88949bdb22942ca88ac9bd737a42ca88a507ba22326f4c8ad07ba22526f3c68506aa0f748534de587aa362a326c7810c0617fc3268de38d5a10d26f0cf4903b63c1a6efc1d503ae3bb26eec5490981376e7d68f2103b23da26ebc0951bae0f746eccf2103ae3f1a6ebc09707ba3eb26eac6910b8102d602d80b49ba705e412ec5410aed096e12d825d0ced374604882fb1135373e25f918d1b9b17242394dcb812613fc3824dc9861207ec8c44dc78bde17cc76d4265848a09926e2c14f0705370e2f685e69b7f08040764dbd8a26122a6ddc05301111fd63fa87e49b731b1c2fd4db380de36ca6dbc4cd09923bba6dac1951db924ee49d85b48b5716ac36c86f29b6701cc2ba4db18a26170a6d7c115020e3bd26d6c5b1095d36a602e815c9b4f0c4c1fe4da58e92147a6d1c79b0df11f2e02687ca9b43026418c80ec9b3f154c2d3470f893e154c387807a9b3b04740908ede8e1f1c3c0a24d9b8ef610426ccc0672401365e03080389b2b1b1c2e1434186820f5405682f29b27081418c83fc9b23042405a4d8fa1161df26c5c33b0869361e137837a9b0b054c1e0837c9b03172c3574d7f8b96156a239c5490b79058609281cc82b7058400f815a88d711ac01184729af7171c2a1855c9aef150c2624d7587c60f3a6b9c3c1070535c60bc86950af935be1a481ae9adb15042af4d6b8d9e17ea6b4c35107ca0e3a6b3c5cb1ac715042ae4d6187a61aba6afc35b06fd35761e9837c9ab71db48458328925b1a540bc83aa92432484311892c9ab31a540bc857695971b345654d578632100a6a8c66b0f4d353e2a185629a970ccc9064d47841617fa6a2c205039934f632280ec9a772cfc2084d378a5617ea699d0470ab534c61ed84109a5f1f543934d2b86a60f42162c24f0589349e19d842c9a4b08640f04d2180d21e5c8bf90df2312003c1294d1d812a041c0764cf58d5a13a266dc05b0165331e2ec918d088a0902660c1331f6d11f623e831700f91cb6033856d0e5a41940b74c7d8932127c8054c6f9f6a3dc40ec8f2c989b013c0594c1582560c325dfc02720692ea6101812b03992e9e82b81a517160602301c6030d4a17f2398c0a10e62088a5d0c13103992e361de818682d307dc1c48168971715242e2856296df04945b3c1fd039904ce0e690fb0266158a5a8d1730e3922ce459905e962f182c33b4af1822608da56ec0e7046d2b4e34985c2959f113c2268676956f1e6423d4aad80a20222546c5cd09d1108e21484230d5d29d6285906894cb15042ad4a0b8ad205aa4f8c6c713bf190c2e149c9848a44ec429827c92cb0d6c1bd493989f21c12499c06f040e03b2498c69112571b1c2e0490f80f624368cc80a2920f068c0ab490588320ff2481c207062610641cc83fc8f7f0c0c124809100d246246a087be91e3067c11b48b38676467a112c06f044922c6078803d00f122a607585329143173c357488b82b20584093837a910b17cc28e4865887211ea3fbc123030d10fe103806f087d1fce0c0803503a51cc637b8730885700f40eb842a8fe30e941d086768fdf1c1c37c47eb86a60f2a3f1c4d301451f862e7855c8fbf17cc11147db8a1614ca327c64f0d5d1f6627280b28faf00dc237470d82d6446438647d18ada05ba3e7c70522391f2e2a981448f9305ac8fb81ca8f5b1eb41fe47c78886074a3dfc27d070a0ff23dcc6e700f91ede28990448f6b19043ac47af87fe0ff434887ad8642170a11fc705047d1e8e16680b08f43048c0bf42ed80b2041c17680b08f3b10241fe479b8dce01e23c9c10b09c602d23c7c44308e11e368b986f08f0f045411c475185f61d42223c449088e19da3c1c1f50e091e0636386910b851dde3b187588ea3091c3a882c08eaf03d402382db0ead1dd608a8532875f0ebc0c0477381ea0bf412282db04fa44dc3a783270812417a3b8c1910c6d0ebe34a83a8874f0e9c33483ae8ecf45d423e4761809e041404443ed80ca0fb213cc02304f11d5e046915e838702340e1451980d214623a5c06912051d1634291be8a7f14f429f474380d643823a0c44b20c11cf60a7904e8e7703f4891473989f2473239bc2ff24351cd60498e0c814f0c24053472d89fe451a394c1eb21b51c860f590ce8e37023490a437980ba0de203ec06500f901e6032807880ff019403f407b80ca01ea13ec06904f9029604680a48583024416041cb811e072a23fc06b08fd11f6035847c81430234050447b80d611ea241c06b090512060358480850701a4141416f80ce05ba0b5c06702d505b6033816c82d3019c0b444af812612ba259c0930965028e04680a2896b024c25a4243834e090a38cc7eb0fbd1c563f587668e231fcc39447098fc61ed2383c7e30e211c163f78b6e8e071fbc3cd47018f061e0237dc7830ee11bb63c187608dc71f443e746df8fa21efa36ec7d10e5919063fb86408db71ddc3e546d98eee1ee236bc7770f591b563bb878c8d871f243ec46c18f921cea35fc7d70f8d1af63eb87b68cdb1f5c39a463d8fe218f2335c7f10f0d19763f887388cb31f8432c46418fb6196200cc6df003118f636a80188857) (q (ReplayFast.packedGroup 6 0x238604a80971dbe0b4416a8f45053e3d0246ec3eb15d9193632685c90c5a235a464c09501323c6c0ec8f5e917b1f9c3ad8b04916b3c4c1688fdc9157026c04a852b09d91ffe04c87ff1156075c0ec8f4c91571ffc04a80991dce075478548a381ba036c04d8699080e0092326c64d1079227e31588d487d3026c04b85c707d12226444889f08363cf2416c82d1146201c0a1880e914704ec09c886e905b200c410813d1059227e79a8edd03ae3cda444cf3907923cd2443c68f21350c36186883f038a242c44385c50b8e2474474809b012e15fc6ee88fa910f0c3441f81c51216206e04d80970b7d0c36186883e885f025404c82f287d3150c2dd430d861a0fa404a802d003a026404b83c5077e206c0ab888102723b7c7a082d51e850fa604a802d003a026404b83c5053e0efc40d8157110204e476f8f4505a23d0a186c85f012a0264443885f07aa025404c829f05e50a6614c889f061a1a34497430d861a0a6406d802d030e20fc44f8355085e0fa4485488786760bc2441c1c51f590c3614c830d113e0f7445c430d85320c321c8c3d511050c3604a8099126e0d24313885f07aa0bca14cc0db005a0c3414c83db02fe0e441a486ad0d4a071c0d38430908f215c2cf88488fff025404c80971e063e440ed8f428723222406d802d030e0c3414c87ff07b60344446842f12620e4411e8de9038a221c1ee88b50c4e211a443c099012e2114443889d04320aec7c8488d911a228c1f18886911b0f741f588bc9113025418686ad0132209619f82f28fff1ab404a809910460f74412889511190a6618687ff05322222446c88d103d2226444881f112b18ac41c48898d5a220e04a809911190a663ff830d0d5a1a9401680db02fe061c0b1842f0532068c21384350686220c44a8df51089220e484862710a921761aa8685110519360e28908885f026c04b8ddc85330c343568299012a0264179842f10ba18ac491442f8c46189c42c4299861a037406d87ff085e101c455802d030e058c481841d06aa1a9404d8095111223843b281c505321dac32683cb0c3a23942e3890891571ab404a80991bea2114446c33b05e510be01680db02fe223435686a50346109c217488d805a20d42198095012e376a444c685071d1ffe18687ff110e1ab404a80991bea211417982f5064a097c207877b0eb62c1413788668fff0c343568163012a02641aa86850ffe20941c787650e2a1dac3be902f081e0c9416982f3103d1ffe06d80dd07fa00b40bf818701a2026c04a87ff07222e2c11e88350346376404b8fac906b025404b842b915610aa1c8c88d07211ffe342835507d3058c444430d81b600b40c38cc102fe03741f48d63061a20d41c887ff080e237436487fa8fff036c0168187198222446b1817f0ffe0fac488893111b91ffe04a87ff115608cc46e48ab9bbe3d440ec8f0e8fff025404b8f491e0e23740ed82331f2d0e4641a88910d0a0d540b180dd01b602541fe88ab07ba379c1c78ddf079a1dac3b2430d81b600b40c383e91ac6037404a8097061a0ff41c88823110e07146f7893111460f8c7a48f0703b63e5c2198fac872300b406d817f0312061c1c883dd07d637cc6f5439182c623240e2868506aa026c04a808b0132025c63783cd1e923e9c783876d0ede01140ed87150dbe379c7cb8391114a1ffc6f6905f060614e42cc89311d6616d445e80f100f613fc2ef912891931a141aa882d104a14e41ee838f0eca1dac3ee902f0c3620f2186c0db005a05fc18688ad8d9e1fee11985fe88ab42443fd442b9bc23e5a186c0db005a061c1f48d63115a37bc04b802d061a036c0c38d63086610ac0e2845511d6232404b80991f4a025478283d3070619ec137885705a2108c7d448eb8d0a0d540e28163110600b406d81871ac60f6c1f5859511d61a4441bc6c90b8110ae2158836915b036c016818707d2358c6f786cd01b600b40c38d6302fe058c1e288ad07b610bc1e988c908560714470c095012e3e5478281db1e8d232604b883711c221dc0e281431e8d22b63428355115a222441b48ad88562256342835511130714441c3cd21221db2436c67b1ac10fa606d802d02fe058c06e81370346109c1f483db080e0ff488686c90bfe220c0a9886d112a167c444486d922e21dc2cf886c9107220c016801d1ac2057a1f4c02d01b604dc0c38cc102c60fa44568891111a0f4c439891707d6244449888ff0b3e2322456c8ad1bae208a6fac62b112d22b61f4802d01b605fc0d1818702c622b46ebc1c51bad37ce49888bc9baf036c016817f0346109c0d0818901be00c404b8df31d6212648348fae915b04dc456882507a6208448b83eb108224c441b859f105122b604a809907ba245c7ff8f2110420f5c16c881e87d30fa404d802511061aba446c427005a036c0bf81a31122223441a4883805a007433d867902bd0fa61f48882911b375c4554883884e00b406d817f0346220c44686cb106d22366eb86cd0d9622b2441c6cb11290fa601680db02fe109c0d183e902a6220c2ca888c910717ac4414cc18136025c2a485ba9107220c3668dec9107375c215c59510590fa604d8427005a036c0bf81a3030e007404b815f0a8216ec1f4886710e620846eb81c510d61b2444183eb0baa33021f4c0db005a05fc0d08427034604dc0c481630b3e025404c8889122e) (ReplayFast.packedGroup 6 0x237c0ca82fd11be03ec40a81f901c636cc431838b070e15a440883c311f242ec438491b9b66246a48fc0fb05fa1c146cc86e9000a01e248dce030b0e163448d40e391be20546d9807300de038c24c8f890ad2380a071c8df1c2601cc40a8db301c60384038806f00da12648028f891fde03ec0fc81950ad20bf44318e7710220e1480881b904660ff246fc8151b6601cc03688df1d96159c248891f1d91237e70c88151b66237c40581ad1c2a159c7014e1580e601bc0368e1491bf38647098e1101ca01b401586cb0c9217fc0d688df0c9e46cc012914b095538463538e110bfd386640a8db300e601bc0368e9b1d2a15b42488e99123f247c701c8ef0b3e23e2210c6cf0d5e10842ff4dfb80e637ec24c8e029bf701cc0368dfb1d35385e2f78ebe9c2b3a9c75e85690bde23ba709c2ad0ca238360398e0d1b8f1264250901e920736cc039806f00da3af46e38ea70ad223ba40ac903093220526ffc2490a31247e2958de6902b240c40a891f1bfd374e34a8dd291cf16342c088e69b4703ec03980711faa3c5c02082db1b461c6a48fc6cb001601cc8108e7f093e1284814902b123e384c2ff4903902a240c6ff47f58fea1002709c6af1c2306b4013801b06ee055a706c07300da382e76584951d99381616d916e9bf31a146ebd1a92139240e039806d1d9e3b6424a84911db63b5448f86cb1205247e015801b09c215642364903920636cc2ff8909835a20442d288f891bf009c00d867b0cf20572449cfcf092e3f2a43acdf910ea246a40acdf91236205443ac59911bd20566fc891b1bfe16942c6881511de054c6eb890910ea247c34a840111261f9c3ad909c925f01cc038892f1ff5380e2508f769bff01cc6ff8f789c03138c0594dff893201b474f4ddb9ace376a6fec6410fc937ee24a8e9c9bf301cc037859f0b0e15d447c4df7861239da6fac3eb215923960d688e49be71d6c1b74def8b9e358a6f6c49320351fbe0ed87ee9bd735ec2384de98d8a1aba6f3c02b003611ba45ac245116937861f190bc9bbf10f42574bbf81c22efa6edc02b003611c26ecc2ad0ca5375e34889089b071d6c1b547ef81461fbc0a24d6198de3b2a699c75d065111f600b800708f933062e4886c98df125c24e901693bf125c810492f80e601c4036849509423b0a48ec91d0afe164c462491d919a1604477490b8f6a0daa405c80b121623bc2d088c49217162c2c788cc90172054405858710212426039806f0a8215e2481c07300de01b4756856b1db123ee0c98ea291d7062c75148e991d206440cb8f3a91d33d3c0c68f8082df0a0c4ad816e91cb0384069823891c31c043fe48c98dde1e5424b847b001201ea45ac2fd0a311d0e3a1825283e707c40f990a6915b429420848ab8872124423d48a38616094a3dcc51d0f721ea244fc51320d1225636289de91230c748e248898d261782439c30101ea4622433c1070161217e2a5845388a619da42cc19f0301215e181828290ab16b40e290fb1d71213e0fb816e8f9307c409081d503161f22426c51108a612fa425c6c70bf6150469985728b6b16d43b748499092212c4a4813d149d212e09c8143136521264b98a0502762cf2423c6050a5611ba36fc06f00da08cc0d945b58dbe16d23ddc5b503c31eec0f048458a82210e34a867690831b3c83648378d2a15da418c69307e620da411c5430b7a2dbc6bd48218402368240fc6950ae520661f28410901b3b047f684931fdd201e7f28ff10c423fda402c08b012a026419d87ff84de0bc2326c26f0705022e045885f0c5624a2253c3d306f5129616d8f1c8837173445542bd846610d215cc62d113d022e045862b0c4e248a045c08b11460ae4426881f012a00b400e80970b2a215c367813f057a0f4c421841b02be050c11984259e9e3d1c0eb8eea861b171440d42bd90ae173415e42b9857220142d2884885730ae445688468573173c09fc2b91095022e14c830d01160e4409f88448837106c402413f878a201409f841b8b3a213209fc3e910aa0efc42183c5100a025c40f813f0272071479a8167109e168c6b38856857b026c04a8031003a0ae4357884b0cf211c427742b98c52216215bc35102720db209fc02d003a0f141df815681170efc1e2830d11460a6406d80d1005a00740ab808b084a106c2108239027e0adc15c88e1105a19e42e582bc857300b400e8157012a07141e484a51dda0b447b242b781b6034411c842108361094016801d02ae026404b82b710ce202409c8d831e86071444885c505790ade016801d02ae025404c8097056e071446484a51dce0b6c15c44a5905a0fa4409813910e50ae64448f631eaa0e241468f58856f3c0c7be8fa31f4e0e2416d8f9f051a3e6a09fc8231006036c0688239027e1644418413f926221041f58821059a025400e8099005e09dc41c8263116a3f62045c895005a0f1400e83bf02ae0b3414c8095005e025c3ff808b11c2239477d8eff0316201c13b881904c63c02045c3c5077e022c0e2881b10e60714016801d02ae0b3404a802f102604e413b890104c63d2c0eb8ee2811700b400e81570ffe0ae415b82bb05321934016801d02ae1ffc04d80950116025c470882d0b96173c4728f091df63bfc6ce806703d6062c40b880d100e085c09f84a507d2204a252c4a5094e4482472c2d105aa076c7c9829f1f1d))) (q (ReplayFast.packedGroup 6 0x34da738c3e3080242543f54e6b8fce1002734c3291ccf42e42004e6582f215d2731c5950b32315a3dac3510f6a4272730c20321ed39763ae909c9cab217c8c641e584320792708c5971c2139462c4859f185539362a686769c8f01842384e419c823422721c5d50fe939062ea8cf89c7f188c5f64c078c46301a71dc65b0d5d38e63118b529c6f149c28888a69c6b1b142f24e3386760bda718c7e9080138b60fe80ec9c570d0c4534e298ed640ba713c3e313b538962c985951475388e2c9859518bd38862c9859518c9387e10989869c3742341b74e1993ae188c4ee48278016209a70bc21903bd385606b80d5059600cc0e64e138b2616542bf8c429c23164c2bf89929c1f188c4244e0d83fa08f2701ccab0c4632b2700cb5f0c462d926fec5930b2a2ca23dcc0fd0f711cc6079873087db03f41f648c981fa23226fdc5491ab121ce04688729bcf040c1974dc980d237226e1c4f91b851cb60fc872c974f07fc5d345fd808e17f2411c5cb1045211633c884484cb010413247e381ee1f8a6edc6c70bfd36ae08087388e6f03fc39b47358a021cd2451c4f5114520be084882e91df01144774da38d9a379242cc1ff10b1212e348884a9123081c4484d8587a636126a8c3e5215931f608580b28fb3041c3ec471b81e21c6a626c69b03a200d487d80e9231a08140124bbf8c2611f2569c08f012234aa505d08d06d924be40f8426923b19d41d6491b90c201ea3a1c10b016d09fe167827e88fb11f43a148578492215a484c05d02bd240e0a189690b3225da47ec943128216644a648f98b96157247bcb251862050c51b48f1848a0c2413e48ed820a3132472c051024606840ac48df8b8a236e2a185bc91b3110c2f448a78d9a194a451c43b099212ba447c1ff020e23c243ac40315a60ff242ac24d051120be171882b80b602c2161c49b09a6012407b84f708720b0c455879122fe19ac3d484630b2e1472161c49b09a6012407b85850b16118c6a8851c81cb015404440e18472210411b406d8c0e37f434b401b8c26228a005c00b0036039424c806f00da04dc24a84911d563a941618ea91b663ab42b388f900de01b407080270b32239447685b1206a3a8240ac5cf09891cfe39f827c902307ac07f8d988f470e146c9470d811a024c78c40e58036126407246df87c61042072c01b0ad603946d98e0281cb006c2b5882b0036124424a806d01ca3b4c005856b026e16644728ddb01c201b44768855105d0396005818f003615ac09b807100de1c3410587a301ca17e42fb86df1b66229c47c859911b215743338675102210441ed83b10b82223c1f288fc90231df43f486970d0223da072c0e501a614cc7018def10e91e8e039806f11b51c360c7856b026e01cc037806d11bd0c468aa816a831b09dc159402b83f200a62b6816a80371c34005806f00e6006c7c4818d00da04dc0db8db31022408200dc70d001601cc015801b055a240c014819b09424034237807312363c7c078803f098e0c443758078862303c4039806f1f0e01c47f4803f004e1bdc05182a703b23f7c7d58815139235141c490088053240c005870d01f624740c68029123624bc17e83110de245243d142c38056006c031c4d9207e35ec2364029923a063407d803f00e6018c49783110dd21bac88c86f7054e00a42508f30805300ac00d8029098e11ba031c02b003611bc26c84c7031a03ec01f80790dd21bac88c86f7054e368c17e8063005301cc01480a50bfa0b34168890905863f6a031c07300c63ccc79781f91b95247607d803f00e601bc250819b1f1a01e437586f712363bf46f384c7014a0b6c1538f829237034c00d8e00921301cc0378f831fc604740b449038e1a002c156807318fa01cc038806f0336127c7c58ff9023a0c44374911900e601bc7c5887120523ee40fa8a0a8f47034c00d87a2902b01cc01382fd0612351480444e589ca193a3d1c7a3065520462b488108e1b002c40a870c91df076c07980a291cf1a541d8470d8e1a166441548df8366236e2ba8810905736cc47c470d80da01cc09b80e1004e239438690351d691c36036807300de3a9c0c7813711ca1c3474980d3003602cc41588db038a23b246dcdef038a236a415c82f1bde20aa386c06d00e601bc753811d177e3ad40f8870d11bd2396039806f1af615d446c48df808a07640a247258e0e1c92438c0e1004e07323f7c04501e61fba40ac06d00e601bc75385691db1202e2e7854109891c861c487208bfb0b6c052440d8d9618021c5c5e30db61c7a1c3ce971eda125c7b740e381c63b2c24f901681c712642488ec88017002c6d980e30b96239c46c859911f1038e00580e301ca034c29985cf10e9038e00588151b6638346fd80e311ca0e1c481807300de247424f84a1204e3e342ac856911b10e1e0718db300da247424c84950ace124446c85591da5038e013801b0c06172c206400b902a002c7068dfb01c60e2c6d9806d092a159c1c3880b11de06b470b43879b660e1a1c5c07300da36cc0378ed71d4e17b42b488ef070f24242fe40e39c1a36cc039806f093212847c681950ad220440d688f90c06167c477400b91be126446f80e31236002c0398071070e3d74707838a870f237c071891b001601cc03783871b560e2c79f43879c26237c071891b001601cc1c38f671c6e0e2e708864e870f) (q (ReplayFast.packedGroup 6 0x3f5a421c54910853ee606a8fb8a1bb080c0c0448d93d24504168848c8fc701243f150db840604ac0bf50d9840a40d263accc918ea337a86bc11d02d543566578c8308b631627ecc31905952f066348bc108022e5c3f283511fb1433e8598a86a19b46cc01250a7875a0ea41038180972f2e5c2cf8b788ebb1d741b545af8ed61f742d783cc95f3429c57c50cb8d1635a2864c3dd178d0ebe1d783a69127224c75d453782e606ca296c52d0a6e329a863c12110211dde22987771ad12dfe76585d896f32de45bf859517092dd61f18b749f1f110c8524f8d9f1e3e32860c3ad217304bc33b50b781ae035420150b385762d92853c2bb1a31393634a8e4c95472aa42ca8aa2a14b0d741af80389f9f0d847e7479380b61e4a558cab115ca164c564509f81ae03643234fcf86c600e27d5d09f00493e7e7cf89910b4630ba7cfc59d0b2a265a48fc069123d2dd61f58b749ca33e7c7288fcf195d32c634a854d06c619da634cc691f5632c284dc1791ab215d42a59068a12b1a54860509182f20e9a7eec81f0d2a19d41d44f9b9f362e725f5cbeb17b22fc42c98c0a97d72fac2cc859517a131a66348cbf0b26342a7d5c5990b2a316a4e2c3e30d6d26f67ee89c50bb626f2708ce111f5541fe1f58b6ca0e7049c0948676a0c322f420050518baa329c2c98c4e992711dc81049bb9926160c2ce89ba992726bc2c88c928b0b4184828859b0b0a310a838c96d0b4a2c7a836d06d0b3216744a9506d954616944ab4ebd9d7a16642ce899a9d7b30cc2d289b4935b16642d289ac92b33af455285a512b13af62c6859112a52f9e75e8c330b1a32622aacbcb0b1a2f9a1b4c3690aa9418664d89b70b1e30d2828c99d0b02270a827c0d701aa1012825c285075940f626487b8a077110c2444c75895231d2816c3bf159540ae367886ca0533ffc1bd501787ca103a808c2910759403647086b68a5b14e429d8c9a8a4b14b429280eca01718a45964ac18c522b02804c4670989401636691e29fff09ac13980389ff70f145654fa78d2a3e9a7fcc62718193fa657586271a213f8e84b90ae95eb18ac3118af49e7f18ac3118ad8927718ac79f46bf88f21afc2f1490b86a2242a35cc6890a76176c49d86b89fbf0d4434787189fbb17542eb89ba9fb742ac6c7cd8f06d93f663b1838e9fab2b3c0e9415d80ae05727d5cfab1856162c4c84faf9f5e30ec2c289969f9f168461a4fb981d214ca7dbc6c90bc93ec62a586769f5f16042cd89bc9f57161c2d089ac8d0f1a1c61f4fa7877a4302473c17911cd3e7e7cf8e509f4716542cc859d132d3e7e2cb859b18b132c6658859f186d3e6e5db859317093e5e1a8868507193e4e213904897d73e4c5f54f4d9e9a32ea6fecdfd16522d642c98b409bfb3e5c6fe859f163d3e5e591859916753e4e2cf8bca972f2e5c2cc8b7e9ca3274c4ce8593136d384e7cb8e131ca23e4a7cbcf9f1f363e5a7cfcc95195e16346174f9b8b06166461d4f9798b216046694f939936161c61a4bc18cfe1a143408bc09f2316245904f8f8b4616242cf89929f1b3e342c885a518753e364cb858d13793a0e83e85d91d0615f27c5c3db0b813a3674684ee9e27111425f4f0b9e263c2a7c4c44509853e1e33f868517893e0e639862919a93df654882b712c13de610981de9eef16242cf8c40953b18ac54e4cc38baa330a7b8c3e506b13dbe2ed8ccc9edb16346664a0b86a204e450581e29ecf171c2a1855b1af611147b2c05f08dd3d8e09b909c9ebb150c2e3855a9eb304dc6bd4b8f8c4a2e3a7a9c62518e13d46030805d09891b9637286969e9b189c5644f4b8c5e0c9432945378a6e33227a2cad90c5633ba35ac5091e8918c631886870d693d26311862715a93d1629585d89cbb086472e4b5d8c522d7269bc5cd1a6d3d0e1a8868d0c813d067a08f430c5632ca7a1c6271e832b1479fc623158d3cf62ca8a349e7329e431389f49e6f152440f4f2f9e5e3cce3118f329e5f3cbc5374f35827a2502799c62b13e53cc63118f2f8c4e27ba796c349114d3c862958600950b188c3138aea8da73c7c542862b16b90d2e1a586d29e3f188c3138a829e2f3c5c5644f1b8d021a5a78cc05901713c5e131845386a20daa228c45108a53c4e3128627157d3c46105840c9e1f188c5274c878a2203b255dcabb190e18ac3148abc990f2ba43168c869e172bd43168c8e95771894311862715753c2602c80b29e0731b43148cb29dff189477f4f018a0e45ba77fc62318d53bf619282ee9cbb0f9472e4efb8c4a188c63f4eb59d6a29ba75fcebf18193b6e312862319113b66312862317c53b5625f8ecb8a1214443294ec5966218945ae4ec3a166155275fc62917c93af62c1859918813ae63148c8e9d6b18a45224eb38c4a3222756cea516ba18a45994eab8896143c25f4ea98c463332753c6230c4a290a752c6250c462cc252cc58314b13a863118d029d3f0c843294e9d8c92170a497c92f0ae93a6e34c86910ced3a6610c8211139d38ce1ea8e329d2b071451b4e1f9c3e2892749ce8f18a616944e74e8f8b3e168c4cc4e8da31a149c278494b8432252a661c5d719853a2e1dc83a69d132dbc2ff4cd18b3e163466848d38016234a743c1c5039d3a160e28d2a9d0703a40bf4e81806a008c0ae4e7f8c4632d273ec33f05ed39ee34583e50d6d39e62e68e758d96) (ReplayFast.packedGroup 6 0x58c33d8dfd0cb61a8c2e18c690d1627b45f583e51ad22f0438a877d245e10424f6c6a91c3a1d0435186791c26196c2e18c690cbe158c0bc81630cf637f43558409078a40141ed8e5713da2f0473f8e4093db19ec33c8dfd028638944f64e7f8cf239fa70ec6791c26196c32f857288ab19e4709817702f2058c90b86ab1a7a0c848ca867908aa2e5a3b3ce1d0ece3922917c67b0cf237f491786790432389452944558cf22fac33d8dfd06a2115463452318cb6197c01880df20d215e40bc8298a45b488435486a3241b14c490652298cf619e46fe8ab104c6388e65a8e231a0548869108679245a48a4912c599244948b633d86791bfa48b4917ccaf028629b2916d2210b2619e465a8623197548869169229244148b633c922b98a6388c61852298cf2489e31190eca44b167c6554b1f93222c7c09c8a2ea44701543c752218cf219ec61a8b29028628ea90fc65b0cbe07fc2bb521d8cf219ec5a089b70272294a90dca53027a282222ac3e508a9485e32d865f00de01cc2bc52159936050c52f52138b3a26fa908c46b1a7d48361188604a2a301348a846e182061b82905c3bf200938a6714877a9dfb0f74817840f056a3bf2904c67907520eb410390c1108a0602903c6c907aa0fcc69347d780421f5a902c0fb2275480e02b80b8a403043411c51ff826e358a726ce4d00711d5e20582ff0ead46fe8df913aa3fb15046b851358cf21a6c89a51fb8b8a40d28fcc6ad05e547de86684450049241e2a08d630ab6017c48351f59ace172c8f6c05f0ab5476e1f5835507953c168f691db1e0941d616d80f520e947c609281290b7925961da8964a3df14ac54651ed83b63c125dfc505177d47ae078807ca3d30c6c16551e78a16122a8f2c6c921de17028f1c5cf0ac123864708818a3bb17ec08a85fe9e0b3c340ea8f048ecf124421c82490a0a1d9a8edc1d91f294766020807aa3af19b43aa48fb833a23ea8e9c03302ad4746018846ea39f00f405051cd824205aa8e2d07302ad46fe9118326a37715ac2d349078246241a8dcc03d00f546de0978186a36b142478951af803e46ba8d8c35507991b8618086e0a35f00d423751ad806e00d41b284468317062c77551a784161b3c2e585fe8dab1b5437f4a33947a28d42ea8a328fbf04043ef50dd8256437283bc05120ed146600880170a31468e17d8f00910b125444251a187aa0cec177519b8ec20aca8cbc3d5232b0f1480251938b8a16f28c7c1a32317048c0c15187840e06128c1c5c708e546060bc81b8a2f7054c1c1478d81f61e3403e517980c209da8bbd0a5007205241be51338cea19a42bb495da26625742ca895695cb2b24572859712c544ce2d1859d1585072e2f181cb22661f128bac3eb176545c6356855c944708a41f881ae94230f4c8b849ed94ce288c35891750fce1d6c31589ed22ee280c5088a4184be2c12508c6b122ea1f9c5368629148218ac4f6917714060f541a4876b119a38cc17780ad056a45e41dc8a1107d61faa8bcc3d50d9a368c21683db10422bb4293862f1c5545de1ea83490d9a0efc137902d058e10b44b282010632101a8bac40114d945ce1d990b4a2e30ecc4b2516b87aa0d0c36684309a4b0d5469283dd0e4e1f541e64cc18d3633023bbcb9718d22fac6fe868b0eed45a62d88fa088ab1a2c22a90aca2b307f404b811522b1459e11c82370b9a108a8b2c1fd039a009c68e451f8206147a885c0652215458e0fc856921ad458628188aaa2bf13f421e847aa2a7047c0f481ca921f127c267890e8e1f00fc387441f883e105c35747d183f21f428a8c4390922154c23144bd8216142426d80b3004612f28a3d1470ef5236e2e388daa29f03ec03e514d8d8a17028a5c8e10dbd451e3b59140a28b07148c85143828642728a0c353079944f62e7855a8c830d4c32048cd8016233289ac5c70d5d22263628888a25b0d541ee838ca2570ad4177512781660bda35ac6b5198d448e1eb835b076e0df2464c4f71191379e1808de6a23b062c88e502d87a640b22fec0f50bf944862e2847290b3048c42c484b8b96212a88fc067229907ce0f481f2920704ec48147678c261d9c00d511d83d6435a88bc49d008601ea889c5cb0c09444636385c50c01421602f908502b1361e1eb8d8691332f0c5c188990b322e6c2e58ddaa21f050c194510d87ae1aba884c3390ca543fe02f846ca11b0d7c1be4ba5822a46d24bfd0bf113b42341944899974a25fc363889d1132170c49588950642080407681150bf543f611a90eea1f304dc47c4ba597861a4487c8ba49a7734ec34b50f98b1a2e0a87ac6c70d321aba69ec6431a7925fe2e58b9b12fe43e444a8691174a160c5e1497f8bee172c5cd90f50d8e227444c85e5178616744bf822b0462190c07650f98bee172c5cd90f5113a226410080ed046225fc2ce8bc2a1eb1b1c87a90f786263a7a87ac6c721e719142f244b98972158a878c6c70d323602877c3f707ea03b26c7cd8f0dbd43b67318c330b3e32b2875c5d5215943a604a809b09dd43960bd8576a1c705ec1d64e4d9f9e3932870c17107594326333866902693f5e89986ea9f6316642c18c449f3714242994b97972e3e6a475d0c9182d23a634a8fb08aab427c329433385ea0bdc19982ca895715542c18599179912364748ebb11d63a5a243c4ab091a121a252cffd094a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb2940d27d24ff48d4748527d9b6a06740ff8ee0a4f715b424052798ee23b7a149c2931dd549de1038186a4eb044c11252739dd20ab47755271959e41a2141c321113e144c01880ec82df07dc033838902de46243198d4100260a0a0b7c00d001e05ba937cc651a12164c65d50b9825a42e2936c1171dea49ae27c8ef6a4d306240c891bf82fe3b723cec5651dc217cc77b84f903de179a167c2fb059e1e748df525f8aca15b492f5245a48a3a4245dc4f91175499e0ce911a920b24147755249a4923b8a6e4cef70ace3bdc9209125019a0624077847b00220024775807b07360e643738ee51b923bb20bac1ed05fe1c12066c0cd02ea214e0d38eea819b069442980cd1de948ce56785e890a705e427b84f51de21214779417582f213cc6aa8d5303760e7c1ca80cd1dea13dc92840cd82f205c40ba80cd022206ca066c17902ea01bc0c4838509e635546a992331d2206ec1cd839f072a3b9492880c3019a13cc24c84fd0a0a3bcc77c809b01da0c6c773824904fa214c88d5265889617a292dceeb07363b926cbc4471b2d305612282fd09ee01ac08185111dee3bcc0498c151dc207bc8c4917f092a499260ac09309ee01ac24a925b0f2e45fc86f918904fa07e40fa83851dba305476f5245892a3ba4081804100fa1ba489292451df2144477b8ef324cb159c8af5263821a36bc7489261892a010492c525f830e3b7292ec5031ded496e8af85671ded496607e807ca4af3ba41558eeaa4ab040c291525387363baa928cfd51de1493e1cb8eea9bff02446ff4d939dce364c76f524da4960c2e081830b092e2efa8dac4d92369492e7489249854a3baa73bcedd1b6a39da923d2391dd5491677483010206125c5df92439dca0a6e14d8eeaa4833bac0d4923f89323a4291cd2391dc210cc91ec12b24773b7c0fa8ef6a47307bc77b5237865e3ba291ac2b11dd548ce0d48eea9ab7356c8a04fa3912a03b2728ce511f3f3e7c7d185a50b3e26c24aac95512be18b44d24ac18c562b024aac62b0c522552782c59d0b4632aa70ec33f1c39109678284249f030f8c6074a9387c62fb24c6c98d152618ac54fcbbd07ba3042549c62b15130f8c1f58b70931b263454483eb153d26361f183dd1525260e4bd83dd131925ee4bd898295cb3aec0ca8f8093cf23ec7e348eb96ea23aa4f1cbf11452050c58c495d92ba2b924abc177036d24f649e895713ce04f44f14957827204ec540493d92ae24f40a1894ea46305f441b4f758d8a37526dbcdb71ee93dee9188f7b099e3bd2918c4d309923bca917c1eb0ad605b2916c4f70be61254291521f8a0e1c1290ec05702bd48567ab82f4a35303f425085230e9201ea8ccc44508e1465600a847aa22f17dc3ba497b87c625ea86ac111155941462a98491132140365cf83dd17e51a1e3448686954318ac3148aa090db21b40ad4b8d843242fa485c685121506ce0dd8b8d0365248e314862512453fee016801d02ad3d5e00e802f1ead3ec6366886c91c323846a843e987d200b400e81589eaf0cfc13b4e7f85aa0b447ab4e7387d63eb26c7c3531b1d39be06e80db01160ff2736c5c50b75397e15d84a49caf075c1114e4f8cea19a42b94e45867e0bc271ec3d51a4d0d9601b803506c9153e2a785629c4b0bd408480b29c3b0f5c13782ee9b830f8c80686de9b070f8c8a386de8e37466438d4d698722022a69fc7d31b0619543084ce381fa03ec71e424b848a092c1b54ba58d0a46a42294b7ba24a1ec218bc31722bd24fe3148c1892071aa449887811b72376c190921f17490cde19b867916f6338c481814311f9240e671867b120624fa671c67b0b3a04f409d8a0896f70cdc33c867b243a338c5bd907099c7487433c8943178316945174b7b866e487433c867b109204e433c89910b3e26c433c8b7b0c5226825bdc6a31a6d27b624f84a11ce5243e617814314692316892878490eb138c66d476781fa445a22ac4cd0f710cde3558455066e12ae1198ffa866f115491681890d52196c35186790cbe12ac90b92310ece34fc07683370aee17fc69b857302e6069c0d2846b039a4484834857b004602cc6b28dc11c9e392469c8e2f008a076407d890e8ecf1aa435185290bf512ae33d89ed0ece115432d84ab125621d2255c67909561d9c22a88c5077a0f8c72248c58cf212ac1f18aed1c8a18bc156865b0d4619e42f086530a56479c2358875118a2d2462148c5918a154c2cc8e5f07d62dea462c679169230aa43ac67919c63ec464e476788aa1a8c33c88c5077a2f0443a80eb066e0c6418e83210916194c7038e5b1c9614ac235876690eb34fc35486a30bf6192443a4bc18cbe3562462c4551a7e350c4628bc09a8703741fe4d3f8d521a8c641c22b0bfd2316005921711892f0622a922d0d52196c35185fb0a5203b419085c307fd2d265a48e6d1c9212641588d3e9693124424f8e4b0562350a4f6cb490cf2485222ac65b0cf2197c70984550aed1dde3428d3a88ab19e4709865b0d4619ec32f816302f2115444a89ed0ae6142c2898653067e0d24914877693db19e47098179172e19ec6fe81630d5631a45e083db07ca46545f544558cf2384c0bc8b9702ee48c490b922d0d52197c0768e1d0e8241142b189ed0c5e34f4324845518d2237435484e90cf239048288c8321aa33ac2548e6e93db19e47098179172e) (q (ReplayFast.packedGroup 6 0x90e1de81ae83db0a3477186f12292009c1678eed060a3b741cd824304fe07b477043058dd20b3c776828d1dc61bc48a4911901b235546a981f704fe0e141ce839302da15942b5925084ff03bc06b8305095a49ac7738daf04fe3b82167c0d7051a3b8c077800d072e12b41678ee68c670bf49438027001a1b9c6a0911b096a06246da8519870a05fa260d2870a450f263a08ef286273b740fb8e76861f126424f8ef1208e3bba182c065095a21547738ee301220c1402091388557351476f418b83de372a08dcdf71dc9009e2608ef124ba009c77b40cf863a0a22013d2430a323ba42608ef103163be4309811b019e3b7400682ab004e0e1438e411b89823bc40678edd02360c3c1898ee71dda0e241e487d085571304778818b1df2184c0678edd03f215b431b84828317146477480cf1dba07e42608ef10ada18dc08d800d062a1cdc1558d990c66062c0c483891dc23bb420e8af0855700cc04887288317146477483150e6e033c76e81f909823bc42b68637023636640c8818b05563a4228cd27f250e033c76e81f909823bc42b686370066120c3098ef90a3202448f48ee68a33033c76e863703f21304778856d023636d46cc44839a421464241471d87122414776402789823bc40678edd0236009c016800d01de05dc0768ef50a123bdc3968ef2898300d483480cf1dba18dc08d84f30a1e142c77b8ef31dea07e40498177098211e46cc44c1819e3b742b48ef6896712cc03e44b5a29e12ce003827c88f348d494443c992b6215a140c2931dc908261c4827c819f04ac76f80cf04123be4190831b0e723bb2104c12b1dbe033c1048ee906263bb4187873884130a041048ef085030f2477292351d2201940958edf019e0c747769287247a035c0478637001a141444d914908f210242058ee105023baa23cd28725050f26943923d019e03ac0958edf011e00d477b850707923a4423c90691de111e69438613116a49221e4d23d00d204ac76f808f0c6e46248bf889b21be00341048ef10c26006c3a58017000e0e1424191390aca06240c24209819e03ac1044339a216010c38e40cf805a009c00680cf01da03bc1e48eed0e423b94034812b1dbe023c0978637006a00cc77b81f510c23bcc27f8dcb11361d3c86f82cb1dce18e41c283fd08120ce491b439987323baa067c7211dca130423c8ee709e601a40958edf011e18dc25a8ef10a1e144c77b8ef31df207d42d886210e16033c25944b58e423b9426084791dce13cc034812b1dbe023c31b88bb1df2144477b8ef303ea16c421e870b019e187425a48bb89e604ac76f86371dee184c0fa8dfe89831c84772812b1dbe04bc0bb87371dea3be428585091de23bdc2608ef30c2616c491a8e910932312a259c4f3006a007c25a84b30876131c2378eee879304ac76f803307921ca2430d18d097e17242de473987923b9a39bc027005a0034077817701da143477a472985963b9a390d25300660a2231bc2f9006618dc144863705263ba417f924e8c6f3b941818ee705f211e601982ca83cf07ec91c83991dd905be3a4925482d317b427c91a8818f07bc45d402981f2067403d400da4fe003431b84a11de9003631b8ef524d618dc77a817703ce1c84770800d1dda081c1028edd1b3a3bdc0c9856902d61c7c36b8738801b18dc77a81770052003474880c70e423b8414d8ee500d2079c18484790cda3bdc2f881692502089a0b4c40b24ad031e31b8ef502ee0a6c772808f018e3b7c10182051dba3bb477b856902dd00363908ee10c6e3bd40bb829b1dca1ca40478003001a3b7c10182051dba3bb40c8891b02d11ca63908ee10c6e3bd40bb802905363b940f392191dee0c24776929122361bcc36b8daa8e4318dc77a817700520a6c77281e7246a07f41008e911dbe3bb40478309243105de07e927e805349fc014829b1dca0c2413d8eed2522218493c402980523bc407481770e3b4114777417780864a32053c48f10c900a631b8ef500523b740ff8ee11dee17c43019281092a159c4cb8177187500a631b8ef509ee0a6c772856b00523b8491a81fd04023a4476f8eed01fa029a014c6371dea0404014871f0dae48b2014c19305363b949178029251518de93f829b1dca01a40f386371dda0804103820525223b8476e8edf1b3a3bdc07c808f0e423bc438e873720c61ca47758565055a23647748eef05fa010c89c47378c6e3bb477b9291040a080477080f90e423bc438e8edf011e0a6c772806903ce1bbc89d8ee30e6e11e238ec50709fe3be438e8ef28e6f0a6c77282fd25251c8631b8eed040a3b7c04782011dc203e477b82071dba3674948829b1dca079c281856d0056247c8318ee90dde44ec94b46378c6e49ca38ec44b113d18de31b8edd03fe3b8407c82031dbe023c77b829b1dca0c2403481e70c921cdc77c921f0e9d18de93e829b1dca0e24184871d0c6e3b8407c872113924a5294bc2a31dc51c7638e90df05363b941c481e71bee23c407d92959dc64a4e1518ee890c3218488d52918402081c77081911db94a3693e829b1dca01a40f39139011e3b7c101820525194a3e12d82caa51b39dc776528b87123bb2944cdb51d214a1e07d927ea50b12b4773402983ce081c1028edd1b3a00a477b528386020cba31bc1ff03fa3b7431b8edea4f3080410382051dc249e476e524fa49e) (ReplayFast.packedGroup 6 0x19400780ef019a1c1437481771dde009c006913924d23b84775828d02ca3b8a0bbd2351d22010c00780ef246a3a44013800d061601e46d78396819b0024776800f01de48d474880cd06263b92066c0cb01224a12065ceed019603347724165801e03640b240cd819a023c76f8027001a0732066c38500123b740fb800f01de48d474880650e0a4624374915501a603341858eee81a7002476e800f246a3a44013800d1b5e3b843b882ce819b002476e81f7246a3a44032800f01de1c1437480d901a603440138d551aa6145c14981191dd60e4c1ce80cd1dc6059693190451de103361268d968197002476e8eed03ee003c07792351d2237dc037c4790013003c91a8e910012044c770819d001e00241a381771dca033489b8165070a18e477387c3001e00240898ee1022e3bd4037856501de48d474882e11dc62724478926d01963bb485b86b11dee061e2f885e682ef494c0b2c00905020034013817f019a1f0c007800902263b8408b8ef500de159407780d7246a3a440dd8ef703de370c35883c5053e10141f68ee31dda0f9c1f289c8819b1ba4007800902263b8408b8ef501de48d474880178942499a004d2351d223ba477b80090dd21e9400b8ef509f212842f684c0802f003c07792351d220454770819d061e446a004d2351d22005c25080091de9005e77b92351d223ba40668ee5001e03bc31987a900123bd427c8220801300247788ef71dd2033477282fd246a3a4400780ef00ca0454770818b0791002677480cd1dca0bf4037856500121ba4892913702ca061c0bb8253002e11fa0c3c06f0aca0024374912502ca3ba40668ee505fa48d40079137004e3bd408c84f708f6005c13e838508663baa0b2d235247d002691a8e91001e03bc013800d001205fc0c492412235002677480cd1dca01bc2b283851dee0bf491a8e91001e140c0b281ef1dc236bc24a839b096a002455b874682cb003c07792351d22019424181771dea125c0b240cd804e0034066925302fd05968808003073503360c48ee9001e03bc91a8e911dd60a3477181ed227501be013800d030e496c0378ef1004e00340c381810312003c07792351d2203340bb8ef5092e446c6e486e8819b059477482fd246a3a440378ef1004e00340c38181019a003c077924108f90596013800d030e05941cc8eec82cb003c013800d030e06040c4838501de48d474881651dca0c244e4929682cb009c0069253030d01be013800d030e060400780d9246a35546a9806f1b5e0592037c027001a061c0c0800f01b248d46aa8d5300de3ba4089816583760e7c1ca8fd480df48d428b8027001a0604007832510a60462007c00f03ce3bda007c1651dea059c0378ef100e649cc14d8ee505fa48d47489287004e003419c8ee701320cbc7778043093a0c2c88586e90de2024c00791370f864524779848504fa143c1c28da101da3bb418d83891df23bac76e8de708660f943ce432f80de3bc4221806f1de241a40378ef1091248d4748806524e64a1c14d8ee505fa01bc778850f1de63bdc6e5874f065e102419c8ee7001a159421b8eed09661ac46ab44b38aca49cc14d8ee505fa4a1c91a8e9100ca059c0378ef10a1e3bcc049870b0db6059477a8dc31ded10de939829b1dca0bf494392351d2201940b3806f1de2143c77980930e161b6c77b81651dea144c77c86b31b850ce60b28ef502ce01bc778927305363b9417e92351d224a1c032800d012237448c486c30dce0c2c77784430e82227c8348ef31df203ac31086e10c7e10241f187bf1dd90c2e021849d24b10596324806f1de2142c03992351d2249cc14d8ee5250e003419c84b31b423b9c8238eef00860c2c3cf86e71a8201e40b28638861701bc778850b20d210dc1858ef31df2003403983390966368477380270e6a16b477b81f5206a3b7a19cd27305363b9417e928706163bcc04992351d22059c0378ef10a160c3c19c44b39dda07ec77b430b80de1d0477841679dee13e428381671de905961c28027001a06240b291be82ef184c0b3406fa46a3a4424c806f1dea49cc14d8ee505fa48d47489287177e059e3248ef880df11d4939829b1dca0bf491a8e91250e00341858177092e13dc77c84b31dce026418d80ed00de3b7428c880100ca1c148c4910b22021ba46a080072236059c13e451983ee18dc77644b385363b9491a8e9124e60c2c77c847502ee12cc77683210a3218dc76e8933012e48ea31bc321001a07c476f809710e203b228cc29b1dca092404884f7246a3a4424b927305fa4a1c0328027001a1c148c491010dd235042b2911b04fa06240b3851889670a6c7728249012213dc91a8e91092e49cc17e928700ca009c00684b30e0a462488086e91a82159488d827d03120e2428cc1811db912ce27b92351d22125c939829b1dca0bf49438027001a07dc76e84b304fa1d1c89b86e9229e446c00481890302159455b44b383ee3b741c2924683cf3bac0f381f91db90e6e24b9258872f49a477043058d821bc2167c1cd1dbd09fe366910882ef3bc477281771dc609fc77c830b24fd05de17e806b02ee13cc013800d249a3be42888ef31dee024c21e8495059e226c382918921be1ba48bf847b24be0e14259924a859f009c00681f91dba48d42b38e9122be1e5c3cc90df0de6446c25981890a3109fe1928c152489))) (q (ReplayFast.packedGroup 6 0x475c113409b813626bc0a1896e992b15046bf4c87838a04e4641c89d03bd1b468ee86d098f315048248d7e8ee317046dc87711bb525de4bb921b027604e45a04977936e25340a189769497292c6b348e784ae239a625c32505e130ee1ee91b0985f086436f4ba19742423c0e64c159c46188c9374c07939e188c4e84bbf9332188c4cd4b658c4630ca4dac9b30c4626d25aecb53140a086458a4b578d5a2a72390c89d0e412cce6038c08964f082c6c74a9d8a922a742394af1a23a03fc17e8b5095cf0b2c1784ae59c2a0bc23efc7df181229ac10889d0909b21342b14add83aa1b7a54fc20517412a265448a9e956f385c69789c8955f152435684730ac62ea43a08574953b1a445d4857694973a248904a23837a16f24e4c3e32281198633486610cde19d49474405880a16ea098c13103a126c60a5815100712186672862319d107a60f488608e9f172c3a74771822a1dc219cc3c5067126b6281927a92070404916454fa42e240a25dc4bb0a9d147e27d851e932713f46ef47378d9e1cda189c6cd0625029e27b80a680830f5c02049898b9e4022243d131090d260e06d8d4292f7068483b495b8772481a4a5c0f1237124e601e91ea923f063c8b1491d8ace458248dc1d522a524161dd8a2291f7171c6a748f18d22225245dc54123e922d6085887491370d8c860406d8d0201b2421c69b1085161636a858487170e2c86b4887890a23642764871820e336a431c05d216121860798e5690af055c0ad805f1eb907c60f891cc90ab08a40d7485385a2473a427c05b088a1374237481581ea3812400c66712391fee3fd8499092a124476947fb8ff6127c24d8ed68ff7409c2508ed08fef358480f47df8fbe084c10e8a268fbf252c4c447d182a6358a3e3cb270e722d5c2cf8b648f7f1a646f447ad843223823d1c355110d1e7e8db87f70ab91e762e690f48f2f084436f47718a1a005a3abc931002e1e023a7cdd30e97359c2a0863f8c7e35fa3a3c72d0a561b2c11582311a7a170c71a86530d26369a39cc6cb16ba34dc59947378b961fea14dc67905351cd62e285fe8e5b1b2c2e68f208e530f543668d268e43050c0ef471d99fa071453d43af875e05fa387c62315391b865f98143145504ce09985be8dab1b542c689ac8dab1b542c8859d18551b564c8858313251b0e7088faf185e26c42c78c948d83024488246b38a86359c5c591b50c061d04497463f8bf63e4c2ff463786ca2b3a0c8cfc11f0a06447604633819e0aca310c1c504220f7485f8d2f2361184e3118aae8bcf08bc25a424d87b6093228cc3550fb90da619a83690fb9130630687dc8093012423186d501450d661f18358896b0d1c21a44b383d6088a258c1990fbd120e0cc87ca88ff04f430590890042055a23ec11322cd11e68778f7488ef1a048d54437a17a10663fc876b0f7a430a039c0731f1d10162b181d087db0084019815887cf035c56e40b7820e02da1e4c4f10b92463427543b38a0617bc2b3847b16f6169a1d5c7ad0b81030e3c886eb08f6030c03d439fa31e12c46ea439d87ba0fac5ed439b89fe17bc2f14399823e1c3a1cbc4ff1b590e4e06880db04790e261429094867308bc862432f8d960f5c1e082331b150cb631486251a250c4e1ea9134861f015c63e4309824a0b860fe9034859f041c155c05701650a7e365903685371b2c6c042938c52188c63c428d84e239f2140c469102909f61e98d7284eb0f4c508805d22e5094e1ad83b7029e0dfa126c2b50795088635386ad190508261ad83b72129062e340867f031633da0fdc3d704de25920fbc3d306b628441d991cb085907b627884ed088a46320f3c3f31261062e3408ce70d021a0c662884b19461664625413d806a008c0ab409b8136292c09c8b38813704ec09e8a0080e3026c038831f190d05de0bb8f3b03363a8a0bbc195031e3a5a0b3c6670cea0eaa0b2c6c713e24834076411b91f62b92069c69b0b92033633d910c81971a648e38402818b1c1c0a24077871e15a4856406f8c562b9a020c27502aa0e02013c4f903f61c1200bc3211b7d004e4bd83eb1305003e0ed8756801b040449c400987a645ca003c4dd016900169218eeb000a0bf41568ee8800b059c037800500123b740f88edf001a009c6a24005801a001c772801300123b7400780ef246a3a440329139000a010488f8ee3070a0592009c027011e0aaa003c009246a3a446da800f01de004c774801708120cb400780ef246a3a4403c80770006001a00bc00d00123b7400b800703f23bda03bc00f00123b740f58ee11b5e03bc91a8e910942446a003c0131dd2002476e800f01de036491a8e9100ca1c148c49139123e1ba46a080070aca446c129847709163bc200bc0091dba003c07792351d22024404780c51dce3b7c3d18862802700340048edd001e03bc91a8e9102263b840f588631dd60e1420c80130122023c6c9401380123b7400781131dc207ac08b8ef501de48d474880650e0a1ba400b400d80123b7400780ef246a3a4477681f700263ba40898ee10322003408d4013801e03bc91a8e9100ca002476e8eed03ee03348c48d4122aa1c1437480cb01b205dc777800d1dca0e246fb84b50412034c03b80130736213c77885650f8d003606592351d2200340208ee302cb093400780d70511003606580091dba3bb40fb92351d22) (q (ReplayFast.packedGroup 6 0x30bc5c683db16fa0da4628454b842e012c18283290ebe1b741328aaf0b2a152c5c68c2c8a9709942ca8a2e860b085c02583d506521bb43f6878084cb085c025814106521bb43f68f1b18a9095e2fe915d233908862a08d6323fa26c4221855a842f0f5c0a08dfd0bba050455783d7042e2d2c0e283d51626187435686ab0d4215046b1855b0442095c3f38f1b16a9095e3b591b11ab22c0a110c877119a0f6c1ee81511605085e30e85dd155e0f5c1ea8217162208641108dd313c62c02110caaf07ae085c0a0854a842f18742ee8141155e0f5c1ea804b0d4e088410c82170b2a2c3a10bc6a707aa0f5c02581410bba187455782210bde08644358869042e07140c486ad0d561a8416685411ac6052c2ad81d10cba0f6c0a88afb07d62c6c34891ad1362218c12b868b0af2241c4bd8f9d1f423ac42cf8265060a4762345c5410d221ab42ad83db0d4e1edc2f0415182a2150434a91fd0e8a110c33988e7136119762a086ad0c3a156c6b1815107aa0f5c43588690bba071435586a1086e2c6c348865d0af2110c4d882570d162bec7e78fa68d1717740e28685237a46c232ec16302f2217457d4221a17e1b743bf85950442167c5854221985e10441ed83dd0442374c6ea8b0884432bfc1b482208c3b17740a08aaf07ae0f5402586a70c3a25bc4b88967038a086470b86dd0efe30bc20889790c430f6c6ea461d8bba050455783d707aa012c35385a316262d2c1088621217e2c0c36e86950efe104436f83db0b822d6a2efc61d0f8d17760a083d71406167c4fd409184023752025c09102820f5c0258dfc826304c487d82051259152e5a58595167108865a183e3044210da29ec01d23a1012e04883d50282012c5f5444987c620fa1c6c77b1f1642aa025c6ad026e0e346b1804b02822abc5cb81790892243c2cc8c9f149a071429e854b075514f635681371ac605040258b970d2a0f6c1f1853d18d1152e10583bd036914f635385c08893012c0a086ad026e358c5cb8695155e1a9c2ca859f145e30b410c81c51b0631a47c583aba28e10421c6c13702821ab46b18e5086d31a542e042679a621702025c14107aa012c09b86ad1ac62faa0a2c5d5086d024635691fe80970f7409b81410aca0f5c35682cd1ac61ddc1aa868507ba0e343b591b103e6047c817875b03320754048838f0e2a1df420780ff05f60cac3a987550e0e19b4111859513fe05140258452812307540cc811f01221d6c033911d0f921c5c428865d0f9637f4229804b048e099c31e81450c1a14f41b4438d87ba0d5434287650ef60e341c7841115e2103a110cb3b0baa2ce20e1c1c5238638c43b64141955e0f5c1ea82cd0892152c393871d0e7204dc6b383dd0d4e1ab41d583ff12ee088487d876f16d22d3c504887d16821a2c0a081c50b6a154c8e185df0bba3ecc37d876b0bf617fc81f88b50ffa1dec1058fb51e0e271420984d101ea0c040e1476f8ede32fc0a18a7a8edf0f741aa868b1a8e1b7c6c18dc111c21dec45b8a630b5e185453c471d8e4e11241ee83550d4e1ab41ea854b07562abc2b283d7122e1dbc1b687590eb640cc3b187d50ef640bc8d88ad30e3a1a2c6c789c51aa2432c8818507060e064c863476f96d22d3c50481c523861dbc36e8d47108d245e39384490e731a9c35683dd0e71048634283dd06aa245c1b687590eb61d8c3ea877b1f2e46c4208840f05fa07cc090819301fe2d440b547398bfe082c3bb47278a96112455783d707aa1a9c35683ab13f21a9c35685ff04161c9c09b8d670e72286450b8a0f0b32283250cc143172a27de0e28d828e7304dc6b38b0715fe166457e472787c6363c58089f7160e071485f867f0e4e40cc3ea86b71aea186439c43ab8d220eaa4fccbb114322c244fc81c506521d7c36e8d4703bd0eae2e08ddb04020eaa4fcc1371ace2e7a4f1c3dd0eed152e2a581790d4e1ab41ea817d0da126162ce8bc08a971a542a58574917343dc201454b8d5a1a9c2fd85770a9629d245bc1c5194e050c5a7483f88222cfc2004835906a20fa452c2b51895211e5a790bf14111d3e0ad88bb02ad1b8601a802302bd04d60bd813488931a841ea86e10e9e11241a986a70d561ab41eb8aaf1ace04dc64a884b11760db43ac87d5114a28a460188b9108d22961b686ed0fda1d7c36e8401145630146a390be908f305c45b81c522822dd43a2ccb1108a055c3a28fce8f033c6c5ea444988921b823abc18b21751d3e1eb83d513f22abc58881c50d4e1a8435586e110962c6c6b388bb08921d3c0ab812519620f1c1ff8e7315f5112664a8d6711760f5c35686a708921d5c83c88468eaf199412e4745888647f2395c6230f8d1b861ea872b155e2fa450f81c507ae2c3c35686a70bfe47742fd8bf1179616944c2822121f61d142ba8179084e069c3c08fad1e8e24c483f86e08e8b0f543958bf10d4e1ab42fd91dd0bfe36cc5578be907ae2c3c50f8bcb0b4a26140e288a50a161d5c5f9909b20fe1d145b6472b87aa0f5c5578bcf0d5a1a9c2ff820b1946339c58c89e3217e1cac845910e99cf16645858cc5838a1c860a18720979f300c2cc8bce9947328c51445b5838a14e42da4ca38b32286a2dac5b5236110de0e28436863b059c18e8800973f2c2450c8143173d1e3e030878e8f0305e414c843f0f020ffa138c26904e200e24d7c0ff064e) (ReplayFast.packedGroup 6 0x2c0e31585a315512c0643586c50d3203342e7886911bd2bfe0c4821691bf062455b85b78b6e2bec4358aff17b22ca4108813911be320a57fcaff10d6212c3118591188116de43585cb0d8a1a640668b0083c307842db4b018c262bfe435884b031229da57ec86b0b961b1434c80cd0edd2bee51b86231471237e0de81c511be313a578c8e10ab916fe2df85c2956f317c7478c5290af47c442b4aaf81b203a411b4a95952a2abc26684c91e452abe80c84d31e492a567939023099e406a546c3f31cde25ea53dd0d91ba929de62f8a699332164461e4a2b8b22306a456cc4f132a164461c47a387ba087445687a294333d9c47d4a0f821e0222506cc550b1230fa501c3651fa927e64668f3487db0fb41c047278d921c9a23cc8f108f12796629858918791c9e49685e48017002c39345bf801616fa32bc00b0cad1936005864c8443002c11048638016218a138c00b04e126c600589b08e8f002c3a3434b80160d2a0b2c00b02c911e600584788507002c14149c58016456a00bc00b002d26de0058fa2933b002c8f2497b801643ba4bcc00b21f925be005915884ff002c13f4967801645da496c00b1a79245e00590a48a4b002c292490f80163f3a483c00b1ffd2086005882091d3002c6a548e78016347239ec00b0e7903b600580ec8073002c01c48e1801640c2469c629183d2346314898e919b050c09d8968916f18b455548698c5221a2415c82b18412286450910f1469228655480d3164522761eb8a9490ff18ac4f2487d84661cb2435c86b16ca30c2435c86b10fa188c43f4881859647a418c85e090ff398c60a487d98be165462948778ede184e315861290d739e4423406d86a601b2423c847184221a63118c2490bb188c63248478c5220ae3128c5c9053002c18685bf1b29087e0059028842f087c10b4827963a30640a18a2c900b0f140d747f988ce44f23e6c12303011f2685c81808f0704e485d47818cf243c23bfc67511f11df62e38d768ee31a94329475589ee11ea005c00b11a2188c46945e78cea0df21e0c5cb0bf509f61e285e680e70f4c0a983c1216a20140a9827d1b0a19d42af806100e60f041af866907a642d43aa476f98ba189c5554765863219823aad005055206dc2b992768ea7162c785474587f63dd215dc2bb1a011ce654688ec8e4f025c71647218d461aac21a471d838a1ae2383c0db080512062828480814b13d4266851d21520292345c5cb0ac1195e4748e4c8c9b26c42af462189f6148a2efc04b05e516fe3638770860714c432942c1850a0aca124c24906060b0211ec91b1fae08f22c5c3d70c990f8628884be811f023c3c143df8ad207c21c6cf6f1a090da633c88a0867b16642ca8aa8819f0e8c06743259cfe001213dc5c50b7d0996103817e84b341940f8423d807e03e40cb8078843f15947c68c590b16267210bcf8d1386310c2d08cd2828313b441584e882632bd47f4409194e2188c53c404b8d5a0b342b2814100960c942ef809114da29dc1a9813114a6358c09b83290eb21d6c3b187d50ef6085c10e821f129a374c50b868d07ba30ec1c7912d081e07c413d8b50842f04dc194875b0ef61a9c6c784110c4229ea098c04b012205045368593147502460a0804b155e177c19280910d5a04c4657823d026e085a11ecceb038a09641948bb70ebe1b7485f82111ba6274a098cceb038a1a9c0a1910f04b21d643af8bb70faa1b7434a826481232abc0258131189e164c0484131838a0c9404885df04321c82048c5df0432012c557832506d2329c0e2861d155e012c4db83d50bbe0e341de813102f20e1419281410aca1a9c1668d8307563e547bf8cbf07c20f7c048823d02da03bc19e911922da3ea21c6c15117390da62ef804b155e0c941eb86ad0d4e0e3432b83688cbb18a463d465786a604e430e8fdb07ba2eba1b4c21906d207145d78d6307ba04dc69943698a8208646b18137156e09645e38981170a1a440a5855b03a204842bc842712f60da21c6c5df00962abc19286ad0d2a374c1c689cb23fe0c121c6c2190d4e04e430e83291b1e1d6c1c68cfc8c631d6c1c6461d82720c122efc04b07aa177660786231825152e0e28cc5221e17bc7f18758882708641e7c1c502a10f360e28c3a86d33e6424c8eae864b050455783d700960f543568a0916b22c645a78219038a0da419287110f7a211c85781371ac62d02192c04b07ae2d8c35383690f8e1fe43188b690c42012c1eb83d5155e05041b48b630d4e2c645048b5904322d3c0e287c70ff218c45b488f10d221f342fa85170ef6220443f8413064a194c3228625166a37540f6809d015a34947d183fb160d07b635681ec86d30f5c1ea81410d4e012c5578b4f16b217545b486910b820f6c5048b190432366c1eb8a09038a1dac3de83cd079e195c2ef85b6860b22745c64259a13a096461d4265a282272470b83db0b82342a10bcd63195d05461ee87691875048634884431b6241a2025c121042e0d4c0258141155e1a9c19487590faa05442cf8e69217619f4340818b038a0f341ed85c11a0d054610b804b06a605040a890bb0d0229a20a8c59f0243085c0258aaf0aca0f5c35686ab0d420b3413283050242152c1b483290eb61dec50681512156374c4a04151904e0f6c41485410b46358c2ad815112810da6194875b0ef61d7c36e86a72146)))) (q (q (ReplayFast.packedGroup 6 0x20562cc85a513711c1e046881481bb03743834b5b9052241c1c14b5986ba20a41408916837700e4076822b03752d461e1891716a12d562a2821e96a3259c019821e9697054c6b342e985d2364259fc1832316151c47c4b39806a12fa594c6cf18012c6e1ea833b042906ee0dd812303711e3617e878c871b330c1c64b199f5a404c76390151f8e3da411ec5b104792c4e77d8d0084d30084134912692833c144a04b0b840e15d2547cb0b151e188c5484b0b8c4e18ac5dc484d80ba00e21f6c35d07d919962e2866510992c2608382f2960f359c09e870e953f2a7c4954b03819a38748d280249603042c7844aff9362358a4cac99515bd2bf633f86b695f71d643b1908695df189c8764a9b95360bba562c58d0b32325a55bc5a50b3226ca559c3f90d8a1a4c2e583fb02c92136338884d1b2922262a68aa687f30fe4322888895570f6414d4aa98a8248c2499c5310a5224ca52cca5914992a9e34a90e495373c241794a7d8a5e149c0764a69a11241ca1fdc69307f6170245bc8b718411cf639e9213192d292e562862d18d528f631289a4946718a43118c8c946342246584a2d8c56188c5774a1b9f16428a4cac62d18fd25064e78595136524fe2e286ae8b77165456f438d871a3392202c5430b8e101409285ba91a721fc01c43b180a213120d4c3a903520ec2460c32d191522fe02b82f685eb012c17a482982aa20a2456c5cf115a15742ad8467136122b62e7854511c226c42348560914330f42c18c30913714a4076487fa3da157242ec59d0b3225a2387c8bb08de325231fc70f0c7d20ae06590cc9053053401c4347846a0ee41a381ae8fd31714414473d8b22160c4d946b986c643822dfc6c70b7d18fe7fc8a9a8bab226c853443787e203b2129c27304a50ede1eb835b22460edc39e837a883339ec7a59016882708d425a4215878a0af20efc3eb21d617540e28418839f359c09b81de838718c40a2c2150d9a20ac46081c30c7e10dc35c87e9028a1b340368c470b46265431583c5154e1ca46d18201080e18a48e38412828b0fac36681c5028a18a4311862b183e073c554880587aa0da235cc3eb18a62adc0a2807318922c9446f8d7b0eb23d8a21bc63f042a20ac46081c30d9a1ae436684370fd30c4c46f8d7b0eb204dc3158aa1213a330453e44378d9a10dc39b832f115910de1f584370bb618a41978e7918351ae61f586b90b961cdc5258a688d73217462486b9065e30f231fc215105623040e1806d146e0fac31f887f062628cc3fa463f8d9a18fa197c5410b960cba3a5c3db041645aa31fc5cb0e6e25042c8874b14610cbe31f8d668387230441582150d9a1fa4197922b16ca16540e18c471cd61d6c31588a111a50cbe3f4832f100a18a473c8c18900b1674735875b100a450c311869b0b8a40ac3e348058ed6470c31481c5183a21f44ca432f986216742c18999187a08cc51e872d238630843b6908b228618b4592832f15551fa65178a37117e167447e823314591c563158ab283bf469c0ef439d87a6482a182c23310090856036839d042a20ac4608715060a01b449f883f04321fa40de81c511b6311a49fca35107e17bc3fa471580da0e7449f871517a524fe2e586cb1a8e20fa460c06d18c2188c633482b9702188c5c1421580da0e7457d882b042a2fac915883f117e08643118c56917f3cf4517421580da0e7450d8afd042a1c563148e791791085641f820b0e5a24fc41f820b0e5a085410686850b0618a431588c1117e306c57f91c30eda1bec3b587150ffa1dec8968e7b1bc2103c17e8f0095ff06f40e2912118392bf60368c310b0630f451e87e98fd2470a51ec1bd2242217250dca37143620fc1058a2d8e5a18a4516482b95f601b461b8a3d17b631a42c18c4515fa30ec3f4c76d0fd220aa57ec1bd038a44846284afb97022de473c862916ed254e15a91a091bf0fac3ea91b1037a236a44ec3bf0b1521ae0a190ba857b1b3c15e48698b9a033242ece95189120ae34b84010d0a2e1a1cec82b073a2daa415c3dd07c62e1a3b7c34d2131104e18983d506d23072036c4130c2601b4209869910d61b141ea836910d1104e3b7869910d61b1403683d506d220aa036c63100da0c165e9862317ad01b620986c510d61a64182806d113a2174550489d90d21b1434c83690096188c2dbcc410b12315a036c3050c4616dc209886b0f8e2344036889c91a3106c3a3489d8c52308a036c3530d0201b485d853521f10c16209869910d61b145928305155618b4610885d87b20da2182c6c510d628dc42e8c5313ca012c44e9135026e0c14624489d90d637bc415485d98ba189473c8c208b6f16dc5df44138d8a21ac34c841317a618ac44e885c8827234457d88df12a621ac209862b15422aa42e787d10b122a92209c1530d8a1a6406691230b8e173c3148c1d183e104c5bb495391a22bec46f8c530432254c555886b0c5a30842e787d113c9254e43581530d8a0f5c89a8c49038a448c0a88b8091a321ac2db899911a218ac4a948d18d8a1a641eb836911a1237e362869910d6172c066861315f921763148369179116de2db863190ba317a2dbcafb0b6e21ac46f863115fe168c5e84aff8d8a1a645818aff00960da489a8629163a307c30e8c1c8c6306242db8afb0d8a2f4c6298b2514ee04e434886310651237e2db88df1602) (q (ReplayFast.packedGroup 6 0x153e06987c70d0a0f4434b87e70eb6153c3bb86290b7618623bbc0d31902167c61245bb8d0a1a5c3f3875b213a04dc6b186a50fda1c043148a6f1a02086440c832d0d22286a2a7c0d30a9e16ea30cca6f228632ca2ddcc810b1231ca2a7c0d30c5234042c48cd487a3034c75f41458b9a24c44c18b6a81a71ebc0a2832f01a639e41e887d10c46189c2dd8f4087a31a1434b87e70eb60f443698f4122863cc21e8c6850d2e1f9c3ad85410b9e157409b909d1e3d034e3d7868507a21a5c3f68701028a0cbc069896d0a9e1cb410584110c462a22069c32f028a1ebc1e886850d2e1f9481987e70ed61e0c3e880d3144a188c5448777149208646828619205d289634b87ed0e02188c7018a4f185e32da069c6850d2e1f9c3b586c501a628943118a4d0b2a0f346724a4d8c4629262ca8a66944b1a1434b87e70ed6188c52783cd19411e0e02586850d2e1fb438087e70ed6188c1ee8efd0eee097c5d28b5c8c33186473d43d18c7e0cbc0a287af07a21e0a30dc35d14910f4634286970fce1dac52683d10c46304446e861923b50f4634286970fce1dac36280d30c4628945ff853906aa071430d83d0949b38fc3e8c5cf0fa11ace3598c9492d3150489e478392d205143d785cf0a821e0c2ae47af95761ebc4e8c599108d1ebe19787af028a27445a58efe8f5f1a1434b87e70eb61ebc77f86250c463a9c8a18b308a9f012c3ff86cb0a9d1ffe04c8095153d1ebe34286970fce27440a28c950ffe3e24526454f8d2227c449886990a9e1ebc5b1927116152a7e90a82f2949b012c365829b15521ebc01249d18c4618944cdcc7f0b3e211a3ffc75b1af604dc84e8ea4828b1ffc0a28e7913a1051655d8145065e266c4b6c3c312da19bc6c3461b8c361462524c66923d21d942f04a3f8b3e16346674a3d9446385a50fc53b1e8527fe31188a1958a22824ecc3dd2145051634287ff0d2e1f9c3b5875b028a16343118a5b168e42741ee8c3b03aa1dda4e8c6850d2e1f94819862313a233342cf8c3c93a316346298f711665266e311862518fe261e2c48c7092e32a7c33b496d8cf60f5c2c5826f067e361c14f814f05ee0d1405949698d0a1a5c3f3875b0c462c54512914317d91ffe5fb8e791db11e0e34286970fce1d6c3c1473d82a60f0c2c5432f8e7a477c39e8ebd12d21cf43ff832f13a2167c4cd49698e7a1ffc4e0899a8fff1cf42ce85a312d21ffc5f78a51195a08443bb83db07ca24c465e47ff92d2168c2d2873d0d0a25b434b87ed0e02315c4258a390ffe319a4b6c73d17ad25a62c8873d17622fea39ec73d1606169439e89f89283188c5c748778c462eca39ec73d10ee189c311895e90ef169439e88768f0704dc311909d16291cf64b4873d0f060f5c33d8685128225c434b87e50fda40cc380862310de14ac3ce86cb083227624a2c9430b0625124b4c96d12d125c639e898692d31cf43118e8f180d1cf64ff86850d2e1fb4380897112d2167478782110eee20641ed86230e7a24c465b49ff92e2167471f497192d225b642d878292d3168c2d289690d0a1a5c3f68701146a01b4108881918b525a62d185a517a11e0e3c1896912e227fc42e896c93ff1a1434b87e70eb6383c84e497197821a1434b87e706a242ec09b8d670c4625c24d1c9a30b1a263a4b8c75b16f2163453b49698f063e7c4b485cf10df188c51e47838d0a16744b88a4d143e1a5c3f3875b0f0617343128a3f056e2caa3c1c5910b3a1e0c34286970fda1c0452489ff10de08445b58819168529262c8859d0f061a1434b87e50ec61f9c3ad835121760adc0c7882d21962dac52a47838d0a2cdc3c18a48943f16743428b0f0f06287a526c9710b4a164434286970fce1d6c5268d67026e188c84e8b24949b1a1434b87e70eb6188c5bc49718b4616743428971149a1e0c59d49718b462ebc2e78efa8f070d443c149418c4625024b4cbb712e2167c4b44bc18c4625ca5dbc6850d2e1f9c3ad909d026e358c7c64bb18d0a1a5c3f2876306aa0f741c781930eed2ebe2d186850d2e1f9c3ad8baf1ac604dc84e8e38975f168c2c88ea8973f0ad48ed4b958cce24aa1a2c0d7068a19841774b8d91d20bba5c3d0891d350cbe365832e970329a40ac4b758d321b1406649fb867e2dd24fcc623170112b625682b2919b23344fc89fa970b01b461b49878c46261a5bec6231ea52de65a38a5b056e26fa5bac2ef05ee12b48cd4b038c4625f242dc26f067e0f5c17b86790d96172c14d90f507fe0094581885a96b319d45ac4b6d8d8e18025b5c6910b7d0c0e36583028c43040c3104b69824240ea429c0f110a5061e27c818690db1a8443648858202221254fc669153d2aa6554832e96cb14ac12044bb8b9212ea599c06d18c10fee36383fa931315144c440778d1201da558c2fd20e9072e0fa81ca873707bc1cd439983360e620bac0ff02e900360f7800c830f07bc0c3486d8d4e21b2442c4f711090cf619e8ab09587212431189748fbf1f7c311894992923a6470f8b32929328944a4821d14cd2a8e7be89f2867b2a8c19e859f1585296652c85950b122922146c0af051927062d2858d13812d8e36389310f5e081c899489d804602bc02f8e8c8fff084440c42c7867622741df815504de0b1c8ea8d8704de0acc3b080890ffe035c3304a9f8cea2a7c8c9437f8cea151c2a2890706fd) (ReplayFast.packedGroup 6 0xaf441f87fb0ba22abc83445d18c06149a213c1ff13f1101634d893e857b022c293885b0a4e0af41e9c77f06f90af629385cb011605340aa85d90ab6174423784050886111415e842701a60ffc0e183d311d6163c63a9012884f109c63c877703850af629385cb029a17642ad85d101160af459f811b01a60f4a2ecc67516a90af60a68527011632542e885d90236034c15e45d98f421b2c55445d188ce1e0a297c4931f95149e045823b0a4e034406e825d08560fa414c823b0a5e22344f3452f9012205c40e880303be204a215c299012a025c24680130856200a293c4b50a4d10167b384048a4f3944293838306fa179c13986750cd2245c2218573042d149e0aa814d0a5e09ac48388e10a4d14be0aa837b0cea245c293c7f91575101e0698406896b09bc4fd44ab821e0bda203c81913b90f4e4ee862513510efe68485d719bd0e7625d85c9103600e2163d11519e50af64b1862d13510a2e3148c8485072b6c3158cf084bb36ec04480510705022e1df902d01160f4c83382a9070508267508d0883ef117422f8ab48117022c1df825c811708241df82c707a6022c50881f7057a19ec14f869506b60a0c207901085073254223870e83ef0b1c045869504121b3c141841d03ed0a0e04582090d9e0efc16383d30cf636048c0869506b628441e9840f05160eb2045c3d3077e08241a482bd0d9e10d4116867b0f0e0f4c10483bf0d9e10d411a822d01160b1c23c842d1d3e101a104c3bf041e082213ac69f0d3600948fb85d884bb0f4c337837d06f6017434e826f096a0d24243839c84130b1c12e835b04ea00245088209077e0f4c366902d06d241542e8425d84120efc1e9867b04ba1b341a484ab086a10b410087410a5e0a0c329852710ee0f4c36683bf069210d4104825d09561d04297808b058e11e42168cc110c6286a297c52f020e13aa50dc3db067a2bbc50d45b5950a16d250dce230c4616d668c85b51785022e1e9842f011516d672085b484bb0efc16383d304ba40b2431c2090b9e3ec2104c3490411097612e8e4f06f90976213857484130b1c12e886314220a44104486387a61b341df843504ba08bc2168201058e35a423c84070b760c843ba865284bb0f4c36683bf085a10d4100823901a20b1c33d825d1422002413a835b0d2a174482a817b074615049048863089e207a2e8c6952021097616383d30d9a0efc21684350402039c20389f907a21a4412e85d11f6127e6213908d02fd27ce74180350985278e2648c1e93bf3dec6db8f728fbb41b4564859b12c512ae7d884e10f6e194a253c03508e10b1e1df84ab00e60f4c16387dd021a40b2163c4ab13be172c16389e3094d26fe4df8ec0858f277c25583d3073a0d2413982c7082602c4243829a93c719bc81549df895601cc10b49d98ff601b23d7c06108dd085e3d78216858f12ac03982c68e9b245c3a647af9f1a1eba2f3c5e70abd270e2e784ee832b06547c249bf9fde125c7f9498380be11c24b6c2351259225e23587fa895712ac2c24787a09a1e1a255c3d30956384a445c3f5136d21de1c883431042005c1798a9b09ca38aa435cbe719be32ec2c08c648b6b29e465d85b519f1176627885d8907f00d401181589053222c1c140e781ae039c11c48198c4e258a245c48b0ff51fde07c82268c6718cc21645db99ae33c42ed8d148fbb36ec04481550705104e3678412896b470425a80b08c331fdc30c8ded1d991ebe3d785a10b0e270a3d7c9d30b1e334a3c1cb59043d1dde6e38e0a8e9b20a41be47478c462eea39ec6231a191866637848f1d9116ee075917c8983188c56f441993be4092207c37b06fa017482943cd8d261fa21c7c5a50b1a26fa1aacc710b2226920b2c5cd07f61a4c20d83f902c90d16349914c8623272456e832881a7034c1888bb9068a18a473c8b92868b034c1888bb50b3e2e0a197c34501660cca188c0d306222504311832f0e5a082c069889716e21d1c5de8a89107d0c4606988770b3e27e2169c137065107ce4f98143158d070616f841481a70704069868503e61a5c3f387ed0ed61c0418882d315d10c460e080d3062207cc34286970fda1c043f290330fce1dac3158abb1e5e1b2c29583dd1876106420881c515ee082c8888ad886231a140f986970fda1c040e080d3062229bc4ec8d00862318ac79785bb15c50b4e1ee902f05a6103a0f9c63f03830cbc260896d09820b34069832f03120f3439e86190d0a1a5c3f287630fce1dac2dd8cad06aa0f7461d902f225a0e3c0f981c104921d342c183108b7708644f143cd81a613041e6832f181216ec2ca8bee8b7730243e8858917f5130606983cd0b7639e43e383510d0a130434b87ed0e0242ec30c814313b232b230cca510b2a29aa2ddc6850d2e1f9c3e38351217604dc5d285cf1ac616ec47c85350fba070c306858d19a916ee66881c289831f1c1a88685144e3034260886b17dd13062dd83510d0a1a5c85d87e7026e1d6c47c84530a6a13022ddc5cf06a21a1485d81371ac62fda1e6c0d3079a0cbc39e8f030b7616544b68c808b77034c1e6832f0e7a3c0c314859512da34022a7c5c51bb50f462a486910aed0f3606983cd0d0a1a5c3f3875b0f8e3ad48a18f02879b153c34283d10d2e1f9c3ad80d30f8e427409b8ba506a235ec47c85350d0a1a5c3f3876b1d6a1f7430683cd19dd))) (q (ReplayFast.packedGroup 6 0x916122859f1f210e2e38d88b087030bfc20589ae86ff1ab417b4245968a1634591401b848a2ac400d437d83ee0aac06b82ca86f71b2c2024377902a30dc2ce899e86e31b3c202435d83f20e2a1a5c44704a50ba62608ae2851f19243fd40ad815a26da139cb0123f1092631c8ad7049102de05b87430c0909be4e584a9135109b66448cf109523442129c251162d016602c82e883f71a6412d8880808301041eb837b04da1d320a8c21902a105f62a782730fd105366818a710432303a0a2ca6d14a615fc52f414180b60cca017c52520b9004e017801303f6094a017c02f0d8a094c6c3861b1c3900be34c814d0cf60f0c017826f07ae1b145ba8e1d067e0da417b84e507da137c27391e9080d00be34c814d0cf60a3c362802f0b922d5c357402f811600bc0a683b507860504147814502fa18ac4ae428f82820f0c0a68e790d85050634c814d02821b141b483771bdd05060a6808b07860ed40178e7915ea050210fc28f043e0222197c0d10111055614783a6829f3e0468a414d86960dc40a78155029a09bc1eb8d8706ba0cba1baccd7196a15fc68143738a22170a1a5c34b06b605541b8837506e627ec0a64371805e05543a9434b805e05546c38f0a857f15345c342bd96722d9a0becc0f129205f20aac253057a0ddc15682a7076a004c34c83c30cf6055434882bf117e2e02160ccb50b2e340a15fc3b500260dc433d85411d361b141cf905a82ab094c15e837705620ab415383b500260f0c0aa806d05ee0c3c15f415584a60af41bb82b1055a0a9c1da801302aa2dd4036855905ee02cc18780d909150afe41f908509121fea15ec2a7076a004c362825307ae387430d8380853f1f5c223860a84a700bc098421d8d8a3a742064081810227a42f0417d99e229c41e78bba8283050460740dd81ba262a0a6c02f1e15050625a8d0281bf43ec10285c081bb0f744c0402f805e022c0fd80d281630c947aa402f857a0d6c10e808b157603740d980b1005e00c406d80df0c1620ac42240b18fa2173c34a835b0cf605040aa814d0162435415f817d006e119c12984ef12ca217c3288291090e0ea20bec039120e0a1422d40b1828205340aa829f0b9e1a541ad808b02fa00dc233825309e225940588291043f42dc1d4417d8d2a0d6c0458039043e0a1435383a902fa0eb20a0c98902810a7e2e7869506b619ec34c83f90d8a23c43a2820914620da472a80ed069629f42768cf5233e02ac2338039120e0b020d9cabb1cf206a6913826a828319ec85a8d5f0d4228c448340dd95760af410e81410b9e39d41ad808b1f1a054c6af837d053e199c2a380db072606cc14781a901ba01b42c6859f11e50a7e1bf837c84a719ec0aa814d053d050655d82bd1c26173439686d50462094c058814088b71944159417d82fa22e2191c32304490a5e3538296888314ac709439d871e29da1bed17121690a7e35686a1053e182c01c86770aae43a214fc46708a2270c15f8cf484e7199c5b79192843b022c1da80d28413171c54e40b98a563762009c37d01160a7c10480b90786004c42d821d04e50df6045898d053f082404583ff01720f0c33d82bd06fa09bc1eb833f05ee1d84220829f04bb116c215421d8b36070a104c08b0172034c47583c3073a08246858527056a387457c42098116034c104839d011602e406988eb07860df470e82b501a612dc10e84110ef61dac8ed825c873b022c1ce452793c22f1c10e8769205d12de4a689811c5230ba25ac9d717761e8c66b44ad8c520fa63158ab885330a641f4821d14d9116e76d8eb888573b6c68844278aea1612207c6290c562a5a203c77109d10fa64c5829914510f4e6328c270952313a1cec0d30bb90e0e31489aa84bb1d1c5e1424184ba25320a0c52b048246640a0437d81160df21afc6470ca502e604580b907ae0df219eca65042d0b5675d852f1f910ae63118cf884d748ac9128e228307292c314862b1569052655088b6817302e46c3866f0cf6060c14f814883ef389417741838172162c0c1826f22f6361c3348675067e38748ea8e13056606842bb4149817209bc19f8e1d05ee23b425640b98172022c1ff8183029219ec0fb841b053e14ac5a8869b004a034c25b8cc711d6467c22041f78172060c0e181f704d63c2c2cc8a4a83ef022c0e18183017209ac23583ff131a18ac0fb900e84e740341f1907e84d7054c1e9414984e6371205cc0b904e609ac045835f03060af447581490b6a0e7425d802d12cd052615e8f0a827f0ae409f40b986f60d740c18383029e0524045835f07fe070c19e88eb05923d3405c839d0b6902e623580b907d23f8479582d520050fa622d845f19110cf60e1833d0b3e16643158caa85ab0b5419e437d81a604c21afc08b07fe060c0a9917b06fa09ac1af82bd11d60fa45ad89891e150fa61c98834857b022c069429984260844605425d93a608644c54183830609740418299055220a214cc18304ba149c08880d90116413c3b082750535060e0c1808b01b6034411b83ff08560fa414c80970236004c40188831025060e25a808b057a0df433785270cf60a7c0c18177080d060e1be835f0cd219d41ff90db084e060c2b980d31d5623ac58c42bd857a20fc4c185d1057a20fc207858514ea15d2207c2bd107e17442938529081e462c33a866920d215ca2e8c08b0386) (q (ReplayFast.packedGroup 6 0x11be3e490890301114609e8988880f004c20344338ce219d42ea44318fc211bc2af44279fb24242209c485110e13ba207c25b03ed0efe1df8d188807017413b438986c20e221f6cf19010104d62a6813487d305e48999094879f28fc50641678806059a1d6c2ef23aa0aca1c1c74922350df63318e3a86ab188c1e7420988ae18420a4c0d30026188c104814906aa0df42e787c70cf241bc5e28f870d2e2e946eb87e7026e18346b1851919c20c4c29d8cfa86fb0d543e390ed04120f3c34283831bad0d560a4837d0b9e1f1c1aa862b15c60eb409b8d631eed0df61be862b158e1654571437d829217342958b2906f90f3e44c8bc4875b18ac6fc8a9086fb0df4315893d1bf225442ce8a8a86fb18ac4a7859d15010c661ea86cf207235fa104c62300260d543e3837d02920c6420087e70ed6082436683d5176a16545cd831306d23a1c5d6438396362dca1beca1506321f1c20087e70ed608221aace7902910c66009831906aa18ac3118a8f05d22b641f58e4286ab3ccc20087e70eb61f943698a8f2286237c49d4319829210043f3875b0c461f1c396862b04662a8a104cba504be2e7c8d04149802618a4395808104be2e945c8808104be0d4c23b413f8fae45e2040c01302920cb418c8c7f0102261a090c3db06890206196814906aa322c09f831918fe02045f1859518d6082463b85411662290c10c897f0c3a04dc4d28d6d1ac635c4352812086ab02040a4832d17c6290c18c83ad18fd0c660098149065a2cc409f832d02920df464588d50632212c559835486330c64635437d810205241968be306fa290a196c01302920a4c196862519aa1624589432d8292189409f838305263b1466a8923065a29bc1a986830b0642ec6598139156627521c1c67f0c4a0e0c0a486971d8a0ddc5374383829202046064077a0661d8c03b429380260a4c1e7808101a61a541c185410cf205243128923157629bc02583e91a020eb446088f10d8a1d1424543e99096359c68981371cd10f3e0a48ec4875b086422443a99bf616d21c1c1490c4a2744659437d88020dde3f387ed0eb61dac3808310853737e45d94293810205243128c0c8517012c1ec425586fa0cca0a4c01302920ddc33c8629027e188c12a8abb11ae32443628693051631cc2a0804b0e8a23c4245428b8b12320212ac62b0c4605241bb86290102100412a87e70fda1d6c3b5870105160a4c14d86ad0b8e0c445ef81c5067e44ac695429b88021fb438087e70f7a1dac3ad829b062239a45f08bdf026e45146b18bdc85373d64734429387062c320a4c29b06ee18a409f80810c461f1c46b8be5148a324455986990d2605244d382930422321a14dc62906ee10043f687010b96020414d84010fce1d6c3f2867f161a39a458281370c1a190429a88f886ef004c1bb4383985e2cba1bbc62906ee188c63683198b320c621bbc62908021f9c19a875b0c461f1c63682bb14890c660368c288577050c1b7860f1d850a6e36584c0851718ac207831114fd095620087ed0e021f9c3ad8a1d13fa440c36f8e71160a03fc3a841498cf2150c3328970827f034c040c14906320a6c0a4828b078a09540a486c9027e01b4135859f0b1a28645338adf199a339434881c50102037c15d8fa485170f54145431992b62aea14dc13f04aa3a4a145c6c904fa0f1418c425585360524364813f234209541e28f9f1f1a19e4348854103f5052609f828b133604fc145814904aa0f142284149827e0a2c31681490b3e2b7a145c13f06ee0a6c12a83c50516168c1c14377827e0a6c12a83b9078a10043f3875b002618a431183a884ab38cc47691a10692368c394852f05660b3c12a848685370a6c2cf8148853718a409f83e884d30f6c3f5424390ba41c20c1cb8b0e823cda09fc29b142209a40c1873706ee22841a4824307de0fcc1ed890515820d24576862f1e5a0c0c09f889a86ef08cc1dc83ed23022224042815e83070a6c5088269079e0a6c0c1826986920ee436791a107aa38f420982691fb10c6e315862914fd0c6619d83d51c6609a4476863285370d2455d839123420f547198b1b13f60a6c18c83ad0c92180a18cc3910d9e1764715429b96360f541a486cf053618bc3248319086218141ed85cb15da0dda18cc31b0d9e08b411a88e701660f04289801f08650a6e58d83d507220d2471583030a5202cc00f802320d2178404f831912660a6c21345e18a520f54866916b053610ce21984268bbb0c0c453852915191766181852912f617922e8c6cd0edd170e356886c852b15143fc40c9819603a434c91e101920a54873820e8b6f31345d040c78202031a2dac5c710ae35ea1e7cb07079d14de11985368b2f1504497458b845e06ba29bc6cd0e6914be6d1872920d6041c4104451962611442d1886e88a3168c4ea436586ca11420c1c1830b3a2552052c0f701490df602b837c8a4f33442db452599c2163463344e58a82193226fcdd3080d13066a386de896f14ec32044b59d0a2952245c1fb1719026e04d8946890f033c0db445b87721ca21e7c9590c5a0f3a202c5411ac621fc202435f81ce41ac3ba835e880f359c45d8541080b2a9c0ab42438466090a1f6c23302f206d21ebc3bb035e069474543cf9346169451543c38676027a1dac53700710eb6116896c87531f1c5228b93056e269a1cfc50d1ad5) (ReplayFast.packedGroup 6 0x446d587a90f4a1b9c01387c3129618ec0c381890322065c2b283fe804f0c9c06a917f0dce12044d6894b0aca3e140c4819707fd00467e0808d01423fcc19380c6801b023403580a11fe613e419380ef060218843d28705004e023c0fc8feb04363e82001c0011fde3fd40018ff1020a3b040508ff31fea0c9c008800d1fd9004627c8043207900367f88093020e3f040848fe700d602847f98327001a3f9417d80c6801b016c08280a11fe6003400882e504ed004676092611fa5000e001800d8de61b5c006400381423fcc27c832701de000c291400d864e02847f984f900f9000e0838fc1020a3b0403580a11fe613e419380ef0f521e948bf8037001a000c0478011031206447d0847b0aca437201bc1091fce036418082fb1fee3f9406884bf006e47a2068c1051d8202841068ff2800302847f98ff509f200040b78ff10896034478a810502123b047f38301022e3fdc3d483e10dce083626e82c481a33fd40508ff309f2034437f86d7022d03467fa800102de3fc422580d1041a3b04087810d1fce3f0418082fb1fee3f941f084c720fa17f447785c91fa63d6c8f8824f109908360508ff309f20c9c08b87a90dce24e20b7c0a11fe613e4193816f0f521e9c3739107041a3f9c0848113021e3c547e08ec1007a00a2106c0a11fe60bfc7f582d1041a3fb2168c8a30b5a16c48e48fa0858b0c2c7f6416f864e02847f980ef0a3a133478a810924aa3f9a000c0a11fe63fd427c80011e2a041408381171d823f040508ff3064e03bc0ce800380ca1ea43d286e7001a000c03d4117864e02847f9807d81de148a000c0a11fe63fd427c832701de02340008f8500ce07e4382870b0f4a1b6c28e84c7099a3fc42bd85ad0ad2178a000c0a11fe63fd427c832701de036406b80d100023f0408692751d823f9c01e816f00f90296760803d01423fcc27c832708a9000604680a11fe63fd427c832701ae045c2b28639001a01940008ec1021e3f9c2428ff1014a0b3416d82d11fa60b147f24639864e02847f980ef0f4a14742668399890a3fc208bcff503de02340508ff309f20c9c07783990e0a1afc3d285ad0a3a131c26681168733082c19380a10c06232a193c0a11fe6126c7f684951fde083606c9044822f15ec7f841159a8a3e82050c0a1022319247fb40a181de045c088810b1e2a04547e086391fda3b0401e849f0052083437586f71fce0c9c7d081d710a602841cc8fe5059a3d6c02e8276864f1ba408b8fe706020444760806502163c5404681151f8203bc32081750e0a3fac0f5821b9f0a04ac6a2420d8de2452437586f70dce3f9c1808ec100ca3f4c10d82db064e083443986418a0e3fd231cc1171fce0c040888ec100ca042c78a803d011a04547e080ef208e3fbc282849900521ba4382842d83de3fd21ffc7cd1eb50d5e897842c8197233458f40c98cde198c34c83c3013e032c1ff80c9055a0d5a316c0d318260f745e146258a72050c3da458387723792289c73d1a2d0de6424814912ed0a3e44b806c8377004c0dd85130c9618b414786250c0639e436585fb0c3a02041c685c507822dfc4ef8c190b3a160c4c7824d0466426c06941bb8a26180c3658e790c3a020415483c102b61b844848379033e01741198231006600b40dd8017063e0e9c06945138c5a0a3c31286031cf21b2c2fd861d01020e342e283c10a26144431c89df06f22a5231cc08104be2c7460c8c1d184a308c2ce85830a7218244c7824d121639945bb462d9cf21b2c1e0846a851f1b2c73c83c108d6180c73c86cb0bf6187404082a907820a3c6de85c50af61664289838d04be0a9c54a8b2b0b4a2e944d0909b1711189673c86cb0782209c31287c71866050c51c461d9cf2097230dc0130f8d185e4b9862912d502c653e8080800b001405846118042474a307c039121e412a0e5c11f0b62072a2f3c3ef12650cd68a5835885770cd43ad82ba849b09342f342138272084c4bf424d987a231c461806d188a1a1c1268c430c0b0f8c2248e710c562bb43fa86e501fe07bc8d1424d86a601b46228687179a310c0e1869720c218ac3f3825f154a0ee43b583d5200a09348d045e780262c82197c01d065d10863ba91170842038a188c7010dda1bec188414594b205121c6c1071e1105060308140858f0b1c1c68cd8895b12b44ca4277849e004c13b45e1890a479c81d84e88bb3280c0e945d581ae03541fe450389ea132439d44a78e06228a21ad119224a15b4281919500550b1e1c682c68867007c253443181ae22a220cc17703fe060400f8035025e10c4238440d88323b3a1cfd081050d0d1e3338432850f1a946f14217850e085c1a383b90d9e0fc41f78349086a1ab4849840c868f085c14383f107de08d41cf85cb0b090a1e1dc8d6f042e08b41a383b9050e022400f8181053a0e9a143c217045a0d2436783b91c7a0d1c0e38287074e0acc0c08033003e09da143c287073f03b41cf85291e590ec604480e5076116d668a814f0e3904d648780390cae313409a45a387aa1074297cb0915350946128840e863b1d941794167863a059a23bc69508ed04d61b18134881b03b4294840c8a33172c11040718c2e01c2277ca7316c2050c65b44eb8a5607b2260ca79028632ea192ca7d1c6e13aa002c005064a0b6c7af448b93ea04e44b14487838a2d3a23bc36321c5))))) (q (q (q (ReplayFast.packedGroup 6 0x411c7f9401180223c5401e800d0bd6023406391a88023023445a8ff3049e3b0407e84a107060042127c8b5001a419c3014011916a3fcc00082ab001a17ac07e84a10021086e53a8ff2806f00342f5808d006d004626384dd002214720eecff706023f9a0cec94b01e224320cdc6510c923f9c7fb83012339065e09180132439063e26384cf11da3c520b5cec1011a01fa08ac8b51e29043e892911908f600540b540378ece1bcc36b873b0002131c269818e801b003401b8fed021e3b0424f806d18d209ac0218e511c2604dc046801300fe37f437486f12232452408a8b97032e066a08ac565011a46040bc8b6f0229066e5f583491fce18ac07d8330832f0d4457d909c821f003401b8e510342419c7e08e511c263fb47fa91330bde4254135814918b2117c657405f8bde16ac0144037806e017c006807c806f10cc006c137011a15440878ff3032e3fbc01b8f850336067476080fd001a265c0a981b9164628d4105820d0b4e1ec435e91190dde07c44a591d91c360772106c5691fe90036087800c833f02343b386f30dae1bbc35e85a70a0615941cc419d821e3fcc0cb8fef006e3e140cd806720ce3f0408085f303d6233c0cf8fed033a112c14a89e31fe1067e0878ff3032e3fbc01b8f850336419c7e085f3119e07ac080806708860676157889f1fce3fdc31084fb0602281a0cdc0670002126c2508fed1d820aa415787b720ce3f4c7f38ff71f82040c27d83010be607ac3838f1519b6131c26e823f01263fc201bc10f1fe6000401b849b09423fb476085570ab206841d84037821e3fcc0cb8fef1fea17b404689970342066c76080370909066e7f88ff511f6311c7309168806f043c7f984a10aa202342b28ff50bda265c2d3819f0d7a00dc7e0419988ea15d20cbc19708ea15d40878ff30006065c2b2810f1fe612542a8808d132e169c0d086bd11923b020cbc10f1fe6038624a80e0831f0aac78a4115831e3e12087c001021e04547f681971fe210ec3ed8ff51fde154404684910ace0ecc12685971f81065e08780011f3506465bd85a8822b043c00087db1fde01ac02f808d1f7210c429989c509e614347fa8ff11fee159c3288c7d1fce3c5418081171d82419c0a582a91f823e147e981eb0e0d043e0878fef208e04520c3cfd3011a3b043288fe702eb0b6c1c541159c0e382489e86670cea1504919410f852a043c0c38fc10aa2023426c8ff1087a04540a58ec1093206520a5c1a10075045e24c8190822b13647f884fd09c61c3478a81871f8201ac263855100023e142b58197022a126408b41159f823e14046814b03720aa41578fd31fce17f437c86f522aa05d40f881151fd5065e21e808d032b0ecc7fa418f83e23e820c3c08d030e138c2ab84d91e2a3fc40c79067033e3b047c28193893215ac0c8c3171295063e046800100763b0424c823900da07f40ff899f11b63fd482489bc830f02347f6913d1eba150418488591fea3e847c2856904b22472087cfed12d217a47f7849101c30934065c5671fe902360008189011a3f040658ec1032a07fc11c808d1f82032c760819503363d6c42c8001031207fc091823701161d3a068c013042e0612065c0d11fe6062401d808d1f8203842fb80cb0ac20144009816e819703447f9818921aa3d6c00980cb0b4a25da070c0d11fe6062401d808d1f82381c70480e11eb60144009810f02df056c0ab81290ab5043e35687870476080480240e1811a3f040c790571f09034606881890ec203440468fc102de3d6c8e08057059e3b0407081890002061c0ff888f20aa0c6411c40e181a202347e080011c0e38240878189059e470427380e103fe06520c3c1951d8103be00080e481a303bc0688fed031200040ca811781ca3b02077c0ef031202347e081ff030200b40c280010026085c11b410f83363d6a077c08d1f8207fc0c4800101de05fc3d0801f1eb6066c0448ec081df03bc087811682df066c76041179eb602347e081ff031200047038e090e4608dc6b3800912ee0a8c23e8080821f11dc0468fc103fe03bc0688fed0312000402f823702ae10741ad83ae81df03447f68189000203940688fed002602347e08ec1056601840ca819b20f23d6a068cf1501ee062400084d301a2123c24e8fef1d820aa404482af1fa6008c7f382db0bfa227c37e8ff722920c0419540d19e2a034476084d301ee031c6d2830a81a33c54077802300a63f4c26982af1fce17f437f86d70a3e3fdc44f80d081df0624000808881a30b0c7f740c789f23fd2046c0c7011901262698048818f031c0cc8f5a818f0674760818900a2048c052c01302ad0286009815a811f3fc40498174811b064c7c2407d8026057a01bc6ef22ad009e5d48f84802313d47f8400180020284006cff3000717b47fa40019fea00047f780031e2a00347e0810d002202947f84011821a3b0401e80a11fe613e419387b901423fcc06c84c709a63c4c7f6400d811a01ac0508ff3064e031c00680a11fe613e419380111d82043c7f382fb1fca045c3d487a722fe441c37b80271fe210f4266915f072e12bc2b68fa10b5a39847c2402781423fcc01385fd1fa6093c8f44027898e134c1f084451fd900460508ff309f20c9c07780110f52135428e4011807a0c9c3738028801b3fdc0068fe7021e3b040898fc100d60c9c0508ff301aa) (q (ReplayFast.packedGroup 6 0x3fca01ec4cf0fdd00a61578fe6804f019424f80f9225200a200ac00d1eb6076c00a4011805615b438f879910c9003e022803d1e2a003c0278ff5004e3e840068f5b011a000405984db09ba478c7f98fed093617b42a980490b4e15942b480111f0a051482b81d51f8101262f684f90936013c00080b3098e00347ad811f011a1ecc3d8870910a244643d487cb123e14740ea8f8502063f044598fe6808b00f478a800f009e3fd40068f5b00023fbc2b380b3098e136c26e8ff31fda029c4629150801f3fd401e8f1509463b04007805f01f63fcc7f384db009201647f784990ace00347ad808d116a02047f6855303222472013cff5004e00f478a84a3008a3fcc02f800d1eb623b426e8fed23c6154c24d8a2e804f00f478a84a3008a3fcc02f85ed09f200347ad88ed098e13747f6849b00c214743d49155004d01860228ff3007a3c54251805f11da13747f6849b001a3d6c02684c7233e17b427c81bd011a02f405d810102063f047f3806305c635e47c28fe51fa615a4123835d0a7e078202fcec101fa003a022c03d1e2a128c0008e071c12136c7fa80450b7223b43a18ec1001e03ec07c8fe71f82108c175904d1c19011601e84bd1e2900f601e8fc100c23fd201ec03d0946017c7fa403d8e8200347f780451fda00f47f9849500e901167f780791f0a15ac0068f5b087212440228075115614140884079801a3d6c046800103fe0694044801f00aa06047f68d6d20a101162a980450f2219ac26b846280eb3fbc0068f5b011a3fcc00a80f703b23e840318f851fea17b427b84352309018e0fe905f20ae04ac8fd8d6a80c3128c02f800d1eb6023407981ef03b617bc00a8223007a1ccc7f6917f123a1d047f7405f9d8203c4007404980923f040008e0709b615ec28784850a66445c365837b009602da024c44b01f2410c760400f9fe200347ad8ec1007e023400781691fe5003e76080010a12003c299800d1eb600fc04684c709b6136478a8fed093e01ec0ce86e903b244647d08027923e009a007c5eb001a3d6c760803f011a01e437486ef224a1af40218fed093e154c48e800f0b4d011e18b807a80873b040218fd3011a0004328852b0c923f9c7fb80fb060248143789149233a0cac78a82cd0169010e006800100c214a4295804308d614f43eb8af08087138429985cb08d500567f980f7001a3d6c022808d00863fb424d85530fc6012437c80150189010e7f980f7001a3d6c02280431fe2133427a80a30dfe1b5c001852080871d0402180e11fe5010e7f98fef09ee00347ad804500863f040468ff50aea17b48d48ec1034a03ba021c0f7011a17cc48187ab0cda10b41114041801a3d6c88e87170dee1344477403d888a0154031400f9fde15949324007801a3d6c0468001001e102c1c08f15044e0b34003808f0e5d00460088443007a0154238403d9fe6004422184851fe200f476080fd001a3d6c01f85eb011a41643cd87a8807b131c266846d00b63c5201bc7670e92140a008c0111f0a3fb47f9849b001a3d6c2a9820d185500460068f5b1fda154c046860303fe004482f81a5101e0342008cfed1fe6126c0068f5b0aa617ac0cf8ec0801b00340088fed00823e1401e8ff30086239476080c7006d010e64a88590c0500f601e8fef0a16010c01e90691fdd010e01e8fef002200342268d7f04b101060088fed011a01040928fa1008e017c760804302d61ba488c820d03e1017e020805f001a00440948d7f014206ac301405f808200d401e90431fdd011e01a803d1fde00447f6849b0435010601e8fef00223fb400680410936127c7f98ec100a2004c0af85cb192a156c2a285e88083058c01e8fef002200347038e09008e3e8402f80411d820144009815f0b9632542ad86670cea48cc30140419f8200447f6800d0bd602340008075005206e4377866d03d23c5404a8057227e0aac0ac8157052a2d64020405f9fea011c7d0800d0bd602342b483df0e3e418c36c86ef0b4e154402f8ec10356028202fc0111fda003404680011c121d9c4a58ff31e2a17e489f82ab10d24872023cb6f1fea07e42b480111fda00342f5808d1f82011c76080430052017c37486ef223219b40b687f7070a1024069404780a2093464a807c8053010c014403d80223fb400685eb011a124401e8551008e3e148dd87b1086a3fd2023c00d007a004464a85511fda10e4248808d10b206547e0403d807a3c5402381971f09011e0088fed092215ac1268163033100f60088fed092211d40b080111fda124404688e51d82252c3749125123a3fd2008c08d00223fbc01e8ff3116a3c540878ff1008e3b040658116808f011c0088fef007a3fcc0a581619f0a15ac2ba824c808f00447f7803d1fe622d478a800d0bd6023424c8ec10296419c15482af1f0a3f047e98fe703d6011c16d83810e623fac0eb8fa1040a0582087c03d1fe6111426c903f1ece43fa01ec0111fde023400084f7092a00f413b87a90f4a1b9c1278ff105863c544a58ec111ca02840d58f851f8215ac0f5810e85871374155427780223fbc01e8259092a13dc00685eb05863b0407e82770a390b0e0088fef007a096405081ab1f82221413bc4c721fd096600986e0849f12548bf80cb22bd00f601e80e181c23fba01ec5570a2e00344978602802300340088ec120ce411c30140118022) (ReplayFast.packedGroup 6 0x16610b8c0e809f0e4410b4049898e0cb2023c72b12e501163478624806f00dc4c288fc808729e453184a9148d010613789dc807f272c01ecca70b36313a01bc94d1476166c529402b8f8e18b44ed40299f863c740ed8f60804f28ec2c78a5e803304242aa4015852a234a008c17f025a0afa007c9531a5500361f18aec8013080490040078f9a0604097855e8007277465d813b14f100060018ec100223fb424f800100223fb40038fc1001e3fc40068f5b1ada154c00484cf1e2a131c61a838d05250026000808d001a00446b68f5b1fda154c4c88003036e05cc4ab800f1fe23fd427f843b1d8200fc23187850e0612bc1cb85ad206a3e82000c00900023fd2004c0111fda000c24f8ec0800300347ad80031d8200fc046807f001e3fc427f8001001200540e9803500223fb421d80071f821ba438184af072e16b41708fa08003002400a81d3004600447f6800f1fe2000426384cf005100560088fed00063b04004800f1fe202342858ff31fea12743b38037049a1ba42e984a6802300447f9800f1fe200243db8ff70a02000c76084a11fea17b4013401180060024000801100861f6a008c001001221d478a88d90a16001c7e0800d098e00543c781870007002400180071f82000402a8089034a3e14106800d1eb604740078ff100223fcc27a8093011a1edc1578ff71fce0c040818d9903f23fd2001c00d1eb63fb4026800f1fe210ec0088ff30992154c24d84630f0a44640038fc1011a000c4c881a51f0a247c7fa40039fda003c7f880111fe6126c00684c923c61a2c0018c1e802300248238010802b37bc6b387748023002428580071f82003c0068f5b011a3fb42a980111f0a07fc0d290570fe61d843458b8b1e2a250c73081d91f4100460068f5b1fda154c00480071f82003c7038e0905523f4c0088f15009e23b48cf87d90026478c32782e707aa0a2c6de8ff5100e15a464c4011801a3d6c08e8067001e3fc421d804d012600540088018802b003c7f8843b099e00347ad8553009a0054232811d011a09840a380110e2500563c58011a292066a004c02b00223fbc0038fc1001e3fc40068f5b011a00247f9801520ae3b044df803f01fa011a00ac0071f8200447f785eb00f200247f9800f1fe23fbc27e8ec1137e009a004c02b00223fbc0038fc1001e3fc40068f5b011a00f42f585f71fea002400a81a51d82045c24c8f1522be22d43ca8fed0d7a367a00ac0071f8207fc0078ff1001a3d6c0468001046e06140bf90db1ac62e2c0968fa11aba16c404d4009807a00447038e09008200540038fc1007a000400881ff008208dc00680090bee3d6c6b18fdd105a179a020c0071f8200ac0088fef034a05e47608499049900f601580071f8200440078ff11fde10f40068f5b011a000482b8ec1007e045c24c8f1522be030c45a87950cd63fb435e91510aa6131c2d48f09065900ae0658fee805302cc78a4015868e0052013c0071f82003c7f8800d1eb6023401f80fd006e01ec7f686f30dae147426384cd10e23c5200ac00d11f2001c7e081ff001e3d6c0468001046e061486e80091f4239b44bb8945038a26ea008c011001e3fc47f780150e2e441c4c985ad1fea16c47d080071f8207f487d40159fde3e140068f5b023a02340158ff4802300347ad8f85023a003c7f88fef09fa023426380151fda133c78a88ed101a00447fa40159f0a00547f98fef004e3c5401e8ec11fea07e402080f5005101062b5800d1eb604740078ff109fa024c04680411b3100f60078ff1011a064a013c045002b131c0078ff1000e3f0426684c91e2a21c47f640078002001c00a8f15004e3fb401e84c719b500f600380151e2a009c7f68ff51fe617c4105803d00ca01ac7608fef0ec2180c48c903b07d20524489403d9fea001c7f985f10202003c7f884ff03de024c11f8007002a3c540138fed007a01243db8ff706020c1c7f3882f1fc901260038ff31fde12540078ff1087a45fc0038ff301961d5201ec0071fea3fcc2f88101001e3fc43d49058804f001c00a8f151fea3fcc2f8800f1fe213fc0f7800d1eb6023421d84c9006e3b0424d8013009a115c080851d0f521eac3c4866d08c6088c0a187391645001e020800f1fe2001c7f68ff509fe07bc049800d1eb6009c76080591f4201242d68e61007901260078ff11fea001c7f6809309fe07bc02080271d8210ec024839b0f8a441c02f40498aca159c024405f831e12ba02cc11f03aa16c42418725123501268f38fee8083194432481dc800f001c7c2800d1eb63fd402f911d22aa1ccc024808d00b2030425985eb001e3fc400080411e2a138c3c98533067e14340ee40599fea001c7c2805f001a3d6c08e800f1fe213fc0f78093011a366440880f300b1017e2b2856d00bd001e0038ec100c23e84101809701f200347ad803f001e3fc47fa84ff03de024c0468001241e0be4076850d1fee0c043288fe680c33b040068f5b001e3fc411e8ff4800f01240078ff11fea13fc0068f5b0bde018400381cb1f41001e04b8007208e3fba003cff50bde01240078ff109fe07bc049808d000201ac15482af1fa63f9c07f80070f9e3fac180843f1fed01862b2856700bf23647f740599e2a3f9c19f8792809300347ad81db022900f60068f5b0aa6082c0078ff1011a3e140da811d0ec200f478a4045916a))) (q (ReplayFast.packedGroup 6 0x16c1f7843680b706bc19183a6809b0d2402980550046007c3b0829d05521b3432483c91daa2a5402681af074e082c5d3805781020282029c32f2082022406a80d9021a06bc13f804d87e64782021c4251e71010673c80398012034c12e4031884a010c51d8a4714da146c811401980120064069869900961b241b480810cf2150419d80310bbe0e341538de480631a4436481fa8033006434886990096150433c8039004200c412840398012010401c80950d22004c34c85410cf2025c456804d1ada1934187863713b1013604a88ad012e1a4400986990cf246b402d887113620ed2020c69100261a642a086790132096c0fd86a50ab646b457f40398096209200cc5410d22006436480390cf207ec34c804b0d920da402080a906762a6a020c54106760bc48fc8f508073006401c869900961b241b486910a8219e40fd82a703ed00e634c804b00321b241b486910a8219e40fd801d868614bc6d1401990961a44004804b0a82024c11d801d21b6010402686c5007244d409289f30032123415480c2809b012c33c80308083007c01cc04b0d8a44d453d401d909602f411d800901261a44009854123063e5400e80391e9e0a044f980191f9a010c09c848680730084025805d00ae0cca00ec69100261a6433c801d0ce64714009884b0012024c00e9183017a08ec7ca8f4f00721d84020848702720374004804b0cf23f1c2ea803101650106049894d142e28a424683dd025a09947e34039869e10945048a1714520f743ae8fc704be1d9417a401d8cf2150474d91831096002434880130d32012c00e80318b9e1efa00ec0bd0476024c02589f31f9a0f4c021829f08fe00742128acf018100960ab8127057d0066049823b01a6010405e8fcc802b47841e140099ba6006400a86950a8219e40048025108a094c1a5844f192a00c4009847f055208ec1668291054600043ef82d51f923aec7a78fc5009a1e32018c2a70031009634a82a70d32014c10740099ba6022c26f80250d3a0ee42c1805f0012083a012cdd30032005434a85410cf221141a5847f0032012c2a084c510161a942c183b906760e341ab40199ba6012c00a80310d2a150433c833f05de0bdc3b0802500321b140fd40258d3e083c26283b9109e00947d580c880331a542a08679108a096c3058023088e262426280b30d4a042c00c40318062150441b403181763d7401880390b9e2272018c17b0149007630582530042103a00ac015003a0d840258031015e05e44b483bd2302025c12a80c505420c72057c03106b60d8c1b081570c6a02bc01cc08104b900c66b6801580620d841b18015012a00e42218541103d00561ad84df06c2012c199835b06c6005433786950a8219e43ff8271067e110c1798579251e0e5415484310eee211a00ac04b0a82173c00a83331eae10ba018c3610096050200ec36100620074057c04b0a8202bc140805d06650076011801d009605042728d6d0c6a0952018c66f009619e40188d81018e374c11d40c78cde012c01883690772374c07386610b4638f2018c36306b600c46b38dd302ad00c60258031121e10bc214839280631b3435283610062088411d40c5854a0552061c76109560222050c0a1148d03063b082d4817b0a6412040bb8026056c2ac84048173158402a8af0816f11c402d82f68137026c8d740b599ae16d467840a193522cd46438c7a8017002c1ea823b014223e42a2854707aa08ec35386ad0da2036c13840a18142002c17683d5155e08ec35386a10d5a033402e8157011e13ac8d740a187aa208c11d400b87aa0f9c557800b11b602d405086a70d420f541f386ad019a023c01082cb1c8902d605083d507ce08ec73c833f0fae2b9a051ceb71f7a125c7dd40a187aa08ec05181070141028e35386a107aa2abc11d86ad019a11448c680a3116a0f02051c3d523de08ea050c2ab19b61a2a005c00b22ca044c572408d816e0284051873700e70284046807319aa18a473c8c7280e7028c05b80b5011a188c3138bf9159a296c66c807308020ddc5a340b581460284069808d02ca02d2046c0130b1a01b42c686830d2e02345eb87c70a4a0ddc51c40b793fe21aa053c0a700d90286050859f0b120932050c5270c46028205acb7d1f0502b603080a78b3e0282039c15300e6448c06940a3873a188c4e08bbf0b220932050cf6d00c1026e019802d115a10ca04bc095115a23b2049c013078d023e0b78560811b188c030407f8b42166c701407d8b9212e203dc3bd0711014e029821e80f3025405640758d9602e2035cf050581019e19e8e5080cb14341e0406382723de2030c06106ce2ccc62f867f0d2e418473487ed04be04dc51b808111ee0c4409c85cf17a626646b1887d13c901860098b2480bf0ee471e402b8e562d4a00bc54f02fa0f3400b805f0056005a02fc20100be17146ca86670ac6464c2ea83fd01d608dc46882bc8057080402f832107f9005e009805f01a61b1c2e2892b0bca24c400b86670cb6190c32285632326002c4b78485037a08c408681071c2a0f1c3df83d905e20244036825f070e00ac3118b5f0272275a00bc1130d8e171449585e50cce0c542b18511061a002c00b8b952325017e18686c700be153c1168979046a43cc076405f8b8a03a402f91110a1204ca02fc6c701d2171434d81330a220dcc2f2865b083d) (q (ReplayFast.packedGroup 6 0x106c0484095814e0fe402289f107f623a407683030a6206ea048cead010f020412f88bd00bd011634980a70a26025404380170d2214b404f867d0d6202a40488143008a1ed41aa40459776335c0228cf08153029c0098e00814f0094069409f814e027c2898087002e329c3498b9d0d22326c0098b41196a181c50f87591e2d029e0098691010e005c04f852d0cfa2d043498b9d06a2329c65a85130c0e1c643b68c9b143e1d6452981c51876020c15b80a19636386204fc6930d22052445040958c0e182468840878d22384a039ce47016d00960128073014220c436481491ad209ac0538d6308f21ab413e4073804a20c40368149004f2adc7498d67071d0096012807306920f1436488311ad2009c1fb808707aa368c13e9067111624b41be83ad0ca647cc53e8094810f00941e283490d9220c46b4802707ee01cc04386ad04fa24b40544087804a0f141a486c9013e20c46b4802707ee01cc04380a98ca629f455d4087878a0d2436488311ad2009c1fb80130d321aec321892d0c9209f4117808702321aac9018a69243a02a42748b690aae15cc3cf83388153004c34c8365231902861a48215163608cc18286ad0bba1aec10e402580da20c40a480a1004a0e3a050c14900263fec0368479071d009606c80d501ae004c0ad86790c223fec04f86c90d320064201808106d229f401280ab03d9027e050809f00fa20c4052c1490102097c5d28941177101f636485c920de206c03e40a1813e20c40a486c9002621ec05085c920de01f632f865b00fa16f42e0897b1c2a0d02050c8310292004c762409f9576172404f84730119027e5d483d101190266582802a812f167c2c98ca6812b0d0c13991a081271b7451e408397da188c5f7407387ea19147db40678b3e380a02fc05f0d2e1a04341840119ba017c34b86810802019c687406f992a04fc04040678d2e1a042008c630b3218ac65c800915e5017e02f86970d0219f44f8806700e6212c84d806d1cf228cc55b406783ce023202fc05f0d2e1a041e7405f80be019c004840100de167c38a806080df01bc6824067880231a202fc05f00ce380c2cc806c80cf10042ca859f1709017e02f859f00d9017e00486970d0233fc3158ae080b7016c39f4007800e181202ec0070391016e003863c80af001c8b7405581b2434413a40539a2a29c40ef8d0280a30fdc8b5404d80da00da01fcca1007e2982021cf3f15aa189c677403f8b2a050c3ab403b99d21654652403798a233cc01b89cd0b4a33f201bc03719fa24442cc859f0b1a32a46768ccb00f6146201bc14919f900c619b8d88804f009c42a8726804f0d342c540239a2a005c6814021996a166c03040078046188c01087e7000d0086009876b0041008e00387e70ed6004c0114007800e3c6c490402395a621e2010cad30f8d00763bc91028023004c0154007924e188c49a4005802206240028021003a008c0138007003a0d243668def10620d7a003c189042e106406d800702ed009e0118189000a008400e80110312137c20c868a804706240028021003a00440118e51004e161401b817703062ea401f81c51e8d009e0c485a5048616747348b8480470624561401183120014010801d002219e41bc8d888023070c6b48189000a008400e8011045a05dc10780d102fe359c844854d025a10cc33b857101c500466b48189000a008400e83490d9a41ac073817703fe0344008822506be191c2e8401d841e008c0e18027082e0072014c6791ca100761a486cd0c22056c3198fd906d200742014027841e0d2436690050e521aac308813d08060acc14480eb063e039c834829720f63d9421040238692009c0119005038e170c7fd8405042d009e33c815a80470fcc20b8201041e0d2420f86cd0f0e056c329909f073d008600283490d9a06243908de5050e06bc010861108060acc067811a8043083c0c4848d040e00841d183a1074a0acc237827904a615042ff8e508043081c8c3817f002200cc00f8891031900161a486cd03120aa43b08e330046009c010872115960a1c0d786a107b627a401d80810062010c0148425000a433c0de848b1ab5010e23f8aad21aa01448e290d30d76194a01dc6a1007611fc5568051238a434c35d85d080771d84021803b00aa13b40f684451bd5010e3b08042804306243b08349021a0394010908300872d940334021855206243b08e33021a022401082c901ca419c01181c3069202040188005150e2afc575848b08ba3daa002c4a5000a04e4859403194f2397c4fa40278312008c1548761065e0d2407580d901d203940448aad064a007c013820b01b2022400f80eb01d21d841978349064a1b349008b670a523b2c13d8056804f03a406c8349035e07342dd8081084a11e401340238ec20cbc14e82a906921b340298021003e008c02a80510106182c02680eb01d20c9402186490a22016c1438601039a0204099803080b7007c197820b00b6085c5b38ddc80b71d8402a8057952a015a021c0e90692010c0d782390a52229a021c0eb01d21d841978349064a38cc02d81cd0102010a02dc32f0692027c10b80eb01d21d84192838500021b3420b805b0742211402e88430fe2130c2b78e51209a145202ecd651c5e1dcc6f8405b8d2a200432990430af9013615487611c660d2402980210592020c197829d009a) (ReplayFast.packedGroup 6 0xd9c494802306521d643ad88df0ef62eec3cb83a900b1008601089d680c70d4c09c836d0ebe1b74681821300c6001c0de8dcd11b60dd2057ca231ab502ae358800714e202d460783e3008232d40e28097014b050c6ad401d803a272204bc01316bd00fe2e6803e805300a41b24095805204d2037c0290bb1019e01481fa808f00a43ce4043805216da01fc029108100f60149036807700a4837403780521aba015ca71029a25fc5af402780521efa00ac4b5168500360698015001a052403085a5004e25f409b8df8802b00540158149001a01842cf8d7b026e0234359829a80570054030853700cd0056030802b00ce21f400a402b802a21f400a85cf001a01840158d63026e001c0a480250b3e34145339175038a356a015c149015900560458015001a0524030808104be04fc01b858d0b3200ac01d8ba3192a2e6201dce6708a500ae0458015010209e40a4802500c200ac3878cd8806f0054030859f09590056006814900c200dc00a808104be167c5d28bb2802b052401b8e93006e018403383c5004a0f54366872906d216ec00a40378d9e0f540068149004a022c01b8bbd06a21a145d290bb04be04dc27780b3010100de014800d006e0f540528371000e17344208c4d038a02fa01bc149142629bc1a884010fce1f9481980290ed619fc1ea8371000e23746fa83eb23b6187c2d7402b8b3232da006c1490116018400685a50b3e16342cc804700562d1c59e887d00dd00361a4808b00c20f542d2859f008e0854015400b88021fb438087e520661f9c3b589c91ce211246f09103001a07d418380ff0a0e1b02003c0af001600bc01f803d0076017c01b8377007e00ec01e800b005e00dc02185eb031620cc0038a608077017c3f3803d001600ec510808305762ffa01ec013169a004c005803b162200bc01b80430292017c3f686290e022cb429585cd1e221b7a005c0130086002c0a4805f0fce00f4040825f20161d6c3e98df306d604dc32a82090d1500f673c80428017004c5a68a61008600fc02f87ed00762ffc00589c712020c445598036801701842d28cf10cba02ac04a803b0b4a300c10880970272010c01e81891b1e00dc3c0800b0e5902ae2d28282812f004c2d28b4e807b169401e40958b4a298a021c03b00862ff4601859501062ffc01f862b153200245fa858700c1010e0218860809b166403040438026010c5008b4f043211242cf804c8087010c58286ed0fda02bc02f803e8087010c531821919e2098c56d8095066a363c3148cc9026e050c63d8def194d025601b804d012e00642c38cc8808700fc021883314c202ac0178095006d02ae01f805f0fca40cc530862b13d6002452b83590b1a0132021c05f0fda1c041bb90a3024200da01fc03b00e605245d5403b80763d247a2803b815e009401b803f0076020412f9060807739e401d403f802600fa01dc03b11fe004c01580ab015e017c3f29033004a00dc22d83db07e20fbc57e862f20c238ac12f80b0807702bc0468013007600fe3e38623169900ee055803b0012010a01dc5eb015e00ec31180af06a600fa05dd01d1d9e124c81040b3a07223e2055c0ab015e05245d58025006e2e9420080b304be1f9c8d0876b173d02ce56a8025006e2e9420087e705ae1dac8ed40af857233c2055c013169e05245a6407f8b122d1a039c38501a500c605a8a70805302cc0308073005202ac33c8e5b1c5e0c0403f8e530062392c2488e49055211ac6f884c704ae02ba018c07f1ca6479c014865b0cbe00c42bb407f80c2125424d8e4b00fe3922039c07301670ac401440a985fa095a03fc0290cf2488a039c6491ca601fc0398e4a80ff1edc724849b00c101ce24a80608053196c33c865f00520184039857316921104235407380c201fc05480290cf2142c039852b08d6127c8f386a30d5217fc32d86790cf6197c2b28577066e069c6c68e8120d101ce054807300fe018432d86790cbe127c7288e13244215dc0d18d8c80e702ac35586790886260c7238073016648846be407f805202a40558e2f0cf2018424f84991c92392c235878f098e14ac0578df100fe05d2054c6a90cb61a8c33c865f1a9a02a469185770ad202f419b8d1f1c2602ec2ff40a9815202ac69a86ab0cf219ec05e8565066e347c091815d1b52346c17b8d2d05b61f7403040bd8cf21612054cd390d521a8c33c81a7034617fc0608d1e80531a8c354865b0cf2197c2fd802902c615dc7094029815602a40148ce3020634d2054cd490d461aa42fd80ab0ca6196c33c865f00c2384c4f687b70ae500a635186a90bf602a46a680bd0f5619b401440c1866e159470940298cf217b4701867b0056348c69c8029034e068c6948d1f03de050c25840bd8bda13e433c85230a42128424d84c7242102ee0d68d38816f0c0412b40b380c219e40339228815f39242718d6481570abc05540318aca19e4472803081570ab469c86511ca602a6250806080ef0f941a8836d00ee1d62053c6230c35018603086310292004c02f87e70c26188c3e38a39057630cc04fc0090119025633f8006812302440178e211a1102460178cba80db00bc65d80130f8e00bc0228d09182629e410c82bb0d8a1dec133402f80da00bc033c59900cd00be053809107f601144f883f90a56106c2e6801716da239c35a802e81232aec0538013012a)))) (q (q (ReplayFast.packedGroup 6 0x3a00fc00d07aa0cec02f83b90fce1dac00f802104be008c17783ad056a475413483d68047007c58d800f0012004c1224021803e2c6c02f87e70eb6003c004801300160264582807e803f003c0048013009d003e007800b003e01344d9401f8b3a00840058013005e01cc5cc801f00bd00860078013001601344d9800507720032007c04d005e002c65b88e300422fb4549867f03660b3457687f51a761b9428381ef001d00860d98b1b0351007e0058cb701062cf41bb8a4e802b2c1430b400b814e002c018400f81fe0082005c0150c46002c00780a706ce052402f87e70eb6009c25d883d14ba0ca40258009026e25d403d828d0c16025200ac623001e172434d80a70292017c3f387ed004e0234004802f0576008c65e400b8c46005400f814900be1f9c0308581001e029c3ad8027059a188c5828a51107609840058313144d007e0a4805f0fce01842c0800f0b921a6c053875b0fda009c00f802305a600a2011c3110046020a014cd7b001d007e31180158292017c3f3875b014e0ca409b80610b02003c00a8d7b005d00560a4805f0fce1d6c0538329026e003c6bd8cbc801f029c0a4805f0fce1d6c3f28007160a003c3068028801f003c0a4809f004d003e0a4805f0fce1d6c0538329026e003c0308599005e005409c801f137232741de8179003206c200fc14900be1f9c3b580a7000e07148a083db0eb60ca409c802700c216643f683110106465c4da4015804e188c528800914b9003e0a4805f0fce1d6c05382d3004e003c019801f006a0054238802d0ec2283c0448e8d01ae0b2c8fc402d8292003c1de8171053a1ae41d391c921910056007802d0066173c05c400f802a115c0a4805f0fce029c69f825f0c46018400385990ed61fb4013809f005e32f45288311038a003c04140158292017c3f380a70eb6290400a81d102921d841578039011a47541de807b084d00e60a48761077a009c02f87e700c2029c3ad8385059a0a740008069049600e48008f611ffa3e9422c846105fa047c02d40398c46092200ac027002a0cfc1bf4015804e029c1b38e330292017c3f38061000e16643b58e8d131200bc041803905e20ad4738801480730cfc0134031810e0522013c0270292017c3f38623006218ac01c8013077200143ad87c712c22b8c194862903e62af42e78061145a374c2f08ad10bae324a01cc0130772001402f87e70eb61f1c4b08b0504be21f404040318c56009c311802515ed00ae46d800680531a0c25b4027804e167c03040278292017c3f6802700260f6401480470da6188c315863f1e5e0c4457b402980260524040825f00be1f9c3ad8b050635009e31582e880430c0402b401d89e2467c30c4019801a007400c8233077a08ac0bc8167106d00760d48dd3001900660068dd3005d005e00b8019181e025c01082331636007200bc0970032303c68180171c32009c5388213000e0c4c0354027812e005c70c8a7100c63c2a00bc1310056001c00b802700a62eea013c019181e0f5400b80290056001c6818d1519ae175c1dd8e59004e32d436683690855009e0138096805700a466b8d030032303c01583130afe32d2015cf0b0032303c34d85c900620f54098402980522eec00b8053000e152468a83eb012e09ac2e38d7b026e02ba014cdd304d5009e2a58a7080470f5401840198032025a00ec72d1e15006600b8039000e102468a801914e205344fb4019802e00e400384091a2a29c405581c515d6007416e8e26802f3444759802714e2005c0038d110032303c0098b5f0c4e2bac396820b004625fa013cd03005200ac2a18a710b92004c5af8019181e009c1ec80230652024c3af402b8b9200646818013196a009c1ec804b0afe335a014c0070032340c0098b5f14e205340158cc5026e32d42e78d6300c2161c66b4019826234444ad8bbb0076004c5af83530032335c3628061008600a48d082b500ce14d428986091fbe1db47c583ca808701142e585871a0500a6494802901ae03ac4ce402992b60d0c1ea80130d3247cc1798029112a01f41898b0100de23b41474029925247cc538834307aa0bcc04e806112b62eec0098b5f0d8a1a6400380df038a282c4eb8029136e01e406c810b020a09b45bf806f014500a61148050803329c40148007038a004c5af83530052001c4188f751776144c1ed868d0c124504313876d15d61c6400c8539196900a6494847901aa23c434880130d32152441880431bba00a46e74039881234540a7803919ae0164681814d066901663448a7100262d7c02e9193037a016202eca7116be0c443fe86b706a614d432c86151a2100e601c8fe880b302946ad90f9196900e668a8409029e025c20480231ab6363c0de9121029900c63668036804710245388929026e050c65a80231a06010447c8d7b0b96199c2df8030804729c40a18cb5026e1024492821900461d643af875b212e1b8c3bd8411082a0bfc6bd80070072335c2e985b32322161c2fa84f5037e040c265805c807337bc01c402394e2050c65a81371af629c40a18cb50432001c0e28b051b06097c68a801919ae45142e9853b0f821eec38086fb013a10544528d2a8043275c53880210046001c2e58139065207144bf87590ebe084484b87d50dba303c69581e3039e0b6466b8aeb214200ec2ed4023804217ac4eb8a710272) (q (ReplayFast.packedGroup 5 0x243948cdf07b61c7200cc001000a022c3e3800f000e29e400a8139014100560e2897f0e96356a008c00104b9003e000869b000a0f5436680370b920972006c00104263862005c0010016304c364869902620974006803f012100360008131100a0972005c00100163424000861c801700340008a79002e10242f5806d1786002c0a8400d8002004c3e38a79002e10242f5806d04320d141ed83ab001706f40e2802a800b04c4000c021002a003c0088081001a002c3968001115a01ec0564001804200540008005001620e445782191229005600780110102003401083bd0b9e001400c801508ce11a400d9067034a026c2ae86670c1e106c1c9401b801e004404085cf0042006400f801508d2219c209800d077a018400d82b30ca21dda00dc011010200340108019050a008a00ac00f002202042e780150bc200341de80e300c100560088081001e173c00f919f010a104c00a4001801e0044040800d077a01842e7801f1f7e374c2f08fcb004a007416a86490ca2467c14e8fd11f8a3c3400d8000804b00447df80610092007c0138893233e0a741578024804f00447df8049003e192432887931fa23f1405b8f0c8043002c0108e92804b3c347e280a9000100860088081001e007c0028013004201d40128fab1555009600780110102004c22880050d96008403a8065003e46cc5554021801e0044040800d004214ac03085cf003e00948f7848500390096012800f00220204234852b0d96007c0028013233e022402a83d900790096007801101020034010801308a212240128060802300440068013001e137c00f827909120aa415380610eee038c29587ae8023003412f806100be1f9c3ad800b002600445828a048023017c3f387ed0e02009c005800f002204e42cf89cf1ba63db2008c59f0021009e3ad8711000a002c00f801306de281458a8a8316ba00440e081e4804b14ac3bb4023801e0184005858d11ea22b200fc00f013e003200ac00f052a018400685cf002643a489e8561011e199c2a383bd0c1e06840714005800a001c006801f00be1f9c3ad801307721dac012800f0da60ca409b88db0efa23ec0de8ba9236a450479683db213e01c41d34005802a00341dc801f004a00148cf83ed0b5a003c00585cf00c2008c6e982c70bc210343c980ba800b001400f800b004e27ba002c015001a017c3f387bd0772007c00780130016009c002895f15be45146e98acc804f00341dc83490b5a0054012800f0016008c6e982c7200e0b7c794402380163a4a00ac00f0d9e00541e04021880e003a00ac52b00c2003402f87e70eb6004c040825f0042169400a40218e6e) (ReplayFast.packedGroup 3 0x28f2017c61b0016003c006802107c6008c00b8007003e02940de9121002a16040304029802e001c005800d0042003c00e83e500261f1c014802f00ee006c00a85c50a9202ba017c00d0042002c007802300523972016c00d004237340de8150802f008c00f800b001e003401083e3038a029430d40018002005a001c001000500ae00083be80530004260402780023902012c001191d008e0008a7880430004609401f800232ea00ec0011785006e0008d088033000449b40158002337a007c0011a310036000800f000e001404587c714f20054000800f000e0064684800b000a022c3e38d1903be00342608bc30776))) (q (ReplayFast.packedGroup 2 0x14ac3658d7b222604dc5934011800a000c00680210016003c00d801106b2007400480148033004400e40178c520002008c01b001a0084005800f0f5a009c016802a800700140068021005e006c01182190052005c003801f0016003c00c80010022172425d8c2f066a1dec00a8711057615243e383b70006) (q (ReplayFast.packedGroup 1 0x188c0004003802e00940118011000e002c007800d00420f8c00280030e3a0054020800900310046005800f001a0084001802300261f1c18887fd0022) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40141 : (runProg 6 (evenMask 217) (s40141,get4 s40141 0) p40141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h28 h29 h30 h44 h46 h54 h64 h78 h84 h93 h108 h111 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s40141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3927 u100 100),(R Z7644 u28 28),(R u1 Z3 1)⟩,⟨(R u71 Z739 71),(R Z4944 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u93 93),(R Z5628 u117 117),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2504 u111 111),Z6400,(R Z2504 u111 111),(R Z2504 u111 111)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4308 u124 124),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z942 u20 20),Z5198,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1790,(R Z5734 u117 117),Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R Z6644 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4628 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z5319,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R (R Z5839 u114 114) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3382,Z6918,Z3382,Z3382⟩⟩,⟨⟨Z541,(R Z4811 u124 124),Z541,Z541⟩,⟨Z1339,(R (R Z5448 u100 100) u114 114),Z1339,Z1339⟩,⟨(R u44 Z2244 44),Z6120,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3619,(R Z7192 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4060 u78 78),(R (R Z7751 u28 28) u111 111),(R u65 Z22 65)⟩,⟨Z779,(R Z4983 u78 78),Z779,Z779⟩,⟨Z1644,(R (R Z5657 u100 100) u114 114),Z1644,Z1644⟩,⟨Z2735,Z6460,Z2735,Z2735⟩⟩,⟨⟨Z268,Z4367,Z268,Z268⟩,⟨(R u84 Z1008 84),(R Z5247 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z1836 44),(R Z5762 u114 114),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u126 Z3199 126),Z6748,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4675 u114 114) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5354 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2054 u56 56),Z5960,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3441,(R Z6992 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z574,Z4849,Z574,Z574⟩,⟨Z1379,Z5473,Z1379,Z1379⟩,⟨(R u44 Z2260 44),Z6188,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3668,(R Z7322 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4120 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z810 u78 78),(R Z5005 u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1678 1),(R (R Z5676 u100 100) u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2850 u56 56),(R Z6524 u111 111),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4471 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,Z5267,Z1046,Z1046⟩,⟨(R Z1921 u117 117),Z5789,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z3260 u111 111),(R Z6808 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z458,(R (R Z4739 u78 78) u100 100),Z458,Z458⟩,⟨Z1222,(R Z5380 u124 124),Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z6000,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩,⟨⟨(R u29 Z605 29),(R Z4872 u117 117),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1432,(R Z5502 u115 115),Z1432,Z1432⟩,⟨Z2346,(R Z6254 u28 28),Z2346,Z2346⟩,⟨Z3741,(R Z7413 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4249,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z873,(R (R Z5030 u78 78) u114 114),Z873,Z873⟩,⟨Z1728,(R (R Z5697 u100 100) u114 114),Z1728,Z1728⟩,⟨(R u121 Z2953 121),Z6572,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4564,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5293 u115 115),Z1103,Z1103⟩,⟨Z1961,(R Z5813 u117 117),Z1961,Z1961⟩,⟨Z3326,Z6886,Z3326,Z3326⟩⟩,⟨⟨(R Z492 u78 78),(R Z4780 u117 117),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u121 Z1276 121),(R Z5407 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,Z6056,Z2187,Z2187⟩,⟨Z3570,(R Z7108 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4903 u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u29 Z1556 29),Z5601,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2418,Z6324,Z2418,Z2418⟩,⟨Z3841,Z7531,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3992,Z7698,(R u1 Z7 1)⟩,⟨(R Z754 u111 111),(R (R Z4950 u78 78) u124 124),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1606,(R Z5634 u117 117),Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R Z6412 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4324 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z969 u115 115),Z5209,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1815 u100 100) u115 115),(R (R Z5741 u114 114) u124 124),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4636 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),Z5326,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R (R Z5848 u117 117) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨Z546,(R Z4834 u117 117),Z546,Z546⟩,⟨Z1358,Z5454,Z1358,Z1358⟩,⟨(R u44 Z2248 44),(R Z6130 u28 28),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3635,(R Z7250 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4076 u78 78) u100 100),(R Z7800 u111 111),(R u65 Z26 65)⟩,⟨Z790,(R (R Z4989 u78 78) u124 124),Z790,Z790⟩,⟨Z1652,(R Z5662 u100 100),Z1652,Z1652⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6476,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z285,Z4437,Z285,Z285⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5251 u100 100),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1879,Z5767,Z1879,Z1879⟩,⟨(R u126 Z3205 126),Z6758,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4688 u114 114) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R Z5361 u100 100) u124 124),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u120 Z2064 120),Z5970,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3452,(R (R Z6998 u28 28) u111 111),Z3452,Z3452⟩⟩,⟨⟨Z580,(R Z4857 u124 124),Z580,Z580⟩,⟨Z1389,Z5481,Z1389,Z1389⟩,⟨(R u44 Z2266 44),Z6204,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3691,(R Z7343 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4208 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R Z5012 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R (R Z5681 u100 100) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6538 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4484 u100 100),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5275 u124 124),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1925,(R Z5794 u124 124),Z1925,Z1925⟩,⟨(R u126 Z3294 126),(R Z6840 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z469,(R (R Z4745 u78 78) u114 114),Z469,Z469⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5388 u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2121 121),Z6010,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3517,Z7059,Z3517,Z3517⟩⟩,⟨⟨(R u29 Z618 29),(R Z4879 u117 117),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u29 Z1461 29),(R Z5587 u100 100),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2382 126),Z6268,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3756,(R Z7445 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4262,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5037 u78 78) u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1756,(R (R Z5707 u100 100) u124 124),Z1756,Z1756⟩,⟨(R u121 Z2957 121),(R Z6592 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4584 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R (R Z5299 u114 114) u117 117),Z1114,Z1114⟩,⟨(R Z1971 u118 118),(R Z5819 u117 117),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3351,Z6890,Z3351,Z3351⟩⟩,⟨⟨Z514,(R Z4787 u100 100),Z514,Z514⟩,⟨Z1296,(R Z5417 u124 124),Z1296,Z1296⟩,⟨(R u44 Z2196 44),Z6068,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3589,(R Z7128 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z707 7),(R Z4928 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u29 Z1565 29),Z5609,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2427,Z6348,Z2427,Z2427⟩,⟨Z3860,Z7581,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4014,(R Z7734 u28 28),(R u1 Z14 1)⟩,⟨Z770,(R Z4959 u78 78),Z770,Z770⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5642 u114 114),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6424,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4340,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5218 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u44 Z1820 44),(R Z5749 u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z3056 121),Z6713,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4648,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),Z5344,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5858 u114 114) u117 117) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3415,Z6940,Z3415,Z3415⟩⟩,⟨⟨Z551,(R Z4839 u100 100),Z551,Z551⟩,⟨Z1367,(R Z5459 u115 115),Z1367,Z1367⟩,⟨(R u44 Z2252 44),Z6148,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3644,Z7295,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4088 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z802,(R (R Z4993 u78 78) u100 100),Z802,Z802⟩,⟨Z1656,(R (R Z5666 u100 100) u114 114),Z1656,Z1656⟩,⟨Z2836,(R Z6496 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z294 u78 78),(R Z4453 u117 117),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5256 u100 100) u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1894,Z5773,Z1894,Z1894⟩,⟨Z3211,(R Z6769 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R Z4706 u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5367 u114 114),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u120 Z2076 120),Z5980,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3470,Z7017,Z3470,Z3470⟩⟩,⟨⟨Z593,Z4861,Z593,Z593⟩,⟨Z1393,Z5487,Z1393,Z1393⟩,⟨Z2310,Z6216,Z2310,Z2310⟩,⟨Z3725,(R Z7356 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4221,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R (R Z5017 u78 78) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5686 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6548 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4490 u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5281 u117 117),Z1079,Z1079⟩,⟨(R u54 Z1934 54),(R Z5798 u117 117),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3317,Z6856,Z3317,Z3317⟩⟩,⟨⟨Z481,Z4769,Z481,Z481⟩,⟨(R u57 Z1239 57),Z5396,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6028,Z2136,Z2136⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4885 u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5591 u100 100),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2396 u78 78),Z6292,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3763,(R Z7452 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4278,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z5045 u78 78) u114 114) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5719 u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2961 121),Z6608,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4595,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),(R (R Z5305 u115 115) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1976 u118 118),(R (R Z5826 u114 114) u124 124),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3357,Z6894,Z3357,Z3357⟩⟩,⟨⟨Z522,Z4792,Z522,Z522⟩,⟨Z1317,(R Z5437 u114 114),Z1317,Z1317⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨Z3596,Z7139,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4932 u78 78) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,(R Z5615 u124 124),Z1585,Z1585⟩,⟨Z2463,(R Z6362 u28 28),Z2463,Z2463⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u114 114),(R Z7742 u28 28),(R u1 Z18 1)⟩,⟨Z774,(R Z4965 u78 78),Z774,Z774⟩,⟨Z1637,(R Z5653 u100 100),Z1637,Z1637⟩,⟨(R u54 Z2723 54),Z6448,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4354 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1004 84),Z5239,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1827 44),(R Z5757 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6740,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z386,(R Z4665 u124 124),Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z5350 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2035,(R (R Z5871 u117 117) u124 124),Z2035,Z2035⟩,⟨Z3425,Z6965,Z3425,Z3425⟩⟩,⟨⟨(R u44 Z559 44),(R (R Z4843 u100 100) u114 114),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1373,(R Z5467 u114 114),Z1373,Z1373⟩,⟨(R u44 Z2256 44),Z6172,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3651,Z7300,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4100 u78 78) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z806 u78 78),(R (R (R Z4998 u78 78) u100 100) u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5672 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2842,Z6508,Z2842,Z2842⟩⟩,⟨⟨(R Z298 u78 78),(R Z4464 u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1028 29),Z5261,(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1899,(R Z5782 u115 115),Z1899,Z1899⟩,⟨(R (R Z3234 u61 61) u64 64),Z6774,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z452,(R Z4718 u117 117),Z452,Z452⟩,⟨(R u120 Z1217 120),Z5374,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2089 57),(R Z5990 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3489,Z7041,Z3489,Z3489⟩⟩,⟨⟨(R Z597 u108 108),Z4867,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1425 84),(R (R Z5495 u114 114) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2330,Z6240,Z2330,Z2330⟩,⟨Z3732,Z7370,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4232 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z5022 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1715,(R (R Z5691 u100 100) u124 124),Z1715,Z1715⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6560 u28 28) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4554,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u54 Z1086 54),(R Z5288 u117 117),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1951,(R Z5806 u114 114),Z1951,Z1951⟩,⟨Z3321,(R Z6866 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R Z488 u78 78),Z4775,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5401 u124 124),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨Z2180,Z6040,Z2180,Z2180⟩,⟨Z3563,Z7095,Z3563,Z3563⟩⟩,⟨⟨Z657,(R Z4893 u114 114),Z657,Z657⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5596 u100 100) u124 124),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2412,Z6308,Z2412,Z2412⟩,⟨Z3824,Z7503,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4291 u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z917,(R (R (R Z5052 u78 78) u117 117) u124 124),Z917,Z917⟩,⟨Z1779,(R Z5728 u117 117),Z1779,Z1779⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6628,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4614 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R Z5312 u124 124),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R (R Z5833 u117 117) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3375,Z6900,Z3375,Z3375⟩⟩,⟨⟨Z529,Z4798,Z529,Z529⟩,⟨Z1328,(R Z5444 u100 100),Z1328,Z1328⟩,⟨(R Z2239 u108 108),Z6108,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3614,(R Z7155 u111 111),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z4939 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,(R Z5619 u114 114),Z1597,Z1597⟩,⟨Z2500,Z6376,Z2500,Z2500⟩,⟨Z3882,Z7605,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3976 u78 78),Z7652,(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4945 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u93 93),(R Z5630 u124 124),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2505 u108 108) u111 111),Z6404,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩⟩,⟨⟨(R u84 Z179 84),Z4312,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z943,(R Z5202 u114 114),Z943,Z943⟩,⟨Z1791,(R Z5736 u124 124),Z1791,Z1791⟩,⟨(R u57 Z3021 57),Z6652,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4630 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),Z5320,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R (R Z5841 u114 114) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩,⟨⟨Z543,Z4812,Z543,Z543⟩,⟨Z1340,(R (R Z5450 u100 100) u117 117),Z1340,Z1340⟩,⟨(R u44 Z2245 44),Z6122,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3620,Z7208,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4064 u78 78),(R Z7754 u28 28),(R u65 Z23 65)⟩,⟨Z780,(R Z4984 u78 78),Z780,Z780⟩,⟨Z1646,(R (R Z5658 u100 100) u115 115),Z1646,Z1646⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6464,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z269,Z4368,Z269,Z269⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5248 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1871,(R Z5763 u115 115),Z1871,Z1871⟩,⟨(R u126 Z3200 126),(R Z6754 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4680 u114 114) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1177,(R Z5356 u100 100),Z1177,Z1177⟩,⟨(R Z2055 u56 56),Z5962,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3443,(R Z6993 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z575,Z4850,Z575,Z575⟩,⟨Z1384,(R Z5475 u114 114),Z1384,Z1384⟩,⟨(R u44 Z2261 44),Z6192,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3670,Z7332,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4192,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,(R (R Z5006 u78 78) u114 114),Z811,Z811⟩,⟨(R u65 Z1689 65),(R (R Z5678 u100 100) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2859 120),Z6532,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4477 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u93 93),Z5270,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1922 u117 117),(R Z5790 u114 114),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z3261 u111 111),Z6811,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z459,(R Z4741 u78 78),Z459,Z459⟩,⟨(R u120 Z1223 120),Z5381,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2115 121),Z6002,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3503,Z7056,Z3503,Z3503⟩⟩,⟨⟨Z606,(R Z4874 u124 124),Z606,Z606⟩,⟨(R u84 Z1434 84),(R (R Z5504 u117 117) u124 124),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2347 u111 111),(R Z6256 u28 28),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3750,(R Z7424 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z88,Z4250,Z88,Z88⟩,⟨Z882,(R (R Z5034 u78 78) u124 124),Z882,Z882⟩,⟨Z1734,(R (R Z5701 u100 100) u115 115),Z1734,Z1734⟩,⟨(R u121 Z2954 121),Z6576,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4565 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5294 u117 117),Z1105,Z1105⟩,⟨Z1963,(R Z5816 u124 124),Z1963,Z1963⟩,⟨Z3328,Z6887,Z3328,Z3328⟩⟩,⟨⟨Z493,(R Z4782 u124 124),Z493,Z493⟩,⟨(R u121 Z1277 121),(R (R Z5410 u115 115) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u108 108),Z6060,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3572,Z7109,Z3572,Z3572⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4921 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u29 Z1557 29),(R Z5602 u114 114),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2423,Z6328,Z2423,Z2423⟩,⟨Z3854,Z7532,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4002 u100 100),Z7705,(R u1 Z10 1)⟩,⟨Z758,(R Z4953 u78 78),Z758,Z758⟩,⟨Z1614,(R Z5636 u124 124),Z1614,Z1614⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6416,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z194,Z4328,Z194,Z194⟩,⟨(R u84 Z997 84),Z5212,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5742 u114 114),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R u57 Z3031 57),(R Z6680 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4644 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R Z5340 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),(R Z5852 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3390,Z6934,Z3390,Z3390⟩⟩,⟨⟨Z547,(R Z4836 u124 124),Z547,Z547⟩,⟨Z1361,Z5455,Z1361,Z1361⟩,⟨(R u44 Z2249 44),Z6136,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3639,Z7265,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4082 u78 78),(R Z7824 u111 111),(R u65 Z27 65)⟩,⟨Z791,(R Z4990 u78 78),Z791,Z791⟩,⟨Z1653,(R Z5663 u100 100),Z1653,Z1653⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6484 u111 111),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z286,Z4440,Z286,Z286⟩,⟨(R u84 Z1013 84),(R (R Z5252 u100 100) u114 114),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,(R Z5768 u114 114),Z1885,Z1885⟩,⟨(R u126 Z3206 126),Z6759,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4693 u115 115) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5363,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2070 120),Z5972,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3454,Z7001,Z3454,Z3454⟩⟩,⟨⟨Z583,Z4858,Z583,Z583⟩,⟨Z1390,(R Z5482 u114 114),Z1390,Z1390⟩,⟨(R u44 Z2267 44),Z6206,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3692,Z7346,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4212,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z825 1),(R Z5013 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),(R (R Z5682 u100 100) u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6542 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4485 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5277,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u54 Z1927 54),Z5795,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6841 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z470,(R (R Z4747 u78 78) u117 117),Z470,Z470⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5390,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2123 121),Z6012,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3519,Z7068,Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4881 u124 124),Z621,Z621⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5588 u100 100),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z6272,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3757,(R Z7446 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4264,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5038 u78 78) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5711 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2958 121),Z6600,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4588,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1116,(R (R Z5301 u114 114) u124 124),Z1116,Z1116⟩,⟨(R Z1973 u118 118),(R Z5821 u124 124),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3352,(R Z6891 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z515,Z4788,Z515,Z515⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5431 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2198 44),Z6072,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3591,(R Z7129 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z710 7),(R Z4929 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u29 Z1566 29),Z5610,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2454,Z6352,Z2454,Z2454⟩,⟨Z3861,(R Z7588 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4020,(R Z7735 u28 28),(R u1 Z15 1)⟩,⟨Z771,(R (R Z4960 u78 78) u114 114),Z771,Z771⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5648 u117 117) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,Z6428,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4342,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),Z5221,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1822,Z5753,Z1822,Z1822⟩,⟨(R u121 Z3057 121),Z6724,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4649 u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z5345,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R (R Z5859 u114 114) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3418,Z6950,Z3418,Z3418⟩⟩,⟨⟨(R u44 Z553 44),(R Z4840 u100 100),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1369,(R Z5460 u117 117),Z1369,Z1369⟩,⟨(R u44 Z2253 44),Z6152,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3645,Z7296,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4089 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,(R (R Z4994 u78 78) u100 100),Z803,Z803⟩,⟨Z1657,(R (R Z5668 u100 100) u117 117),Z1657,Z1657⟩,⟨Z2837,Z6500,Z2837,Z2837⟩⟩,⟨⟨(R Z295 u78 78),(R Z4455 u117 117),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u84 Z1017 84),(R Z5257 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1895,(R (R Z5775 u114 114) u117 117),Z1895,Z1895⟩,⟨Z3231,Z6770,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R Z4707 u115 115),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),(R Z5369 u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2078 u100 100),Z5984,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3471,(R Z7019 u111 111),Z3471,Z3471⟩⟩,⟨⟨(R Z594 u108 108),(R Z4862 u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1421,(R Z5488 u114 114),Z1421,Z1421⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6224 u111 111),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3726,Z7362,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4222,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R Z5019 u78 78) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R (R Z5687 u100 100) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6550 u28 28),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4498 u100 100) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1080 54),Z5284,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1937,(R Z5800 u124 124),Z1937,Z1937⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩,⟨⟨Z482,(R Z4772 u100 100),Z482,Z482⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5397 u114 114),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u44 Z2151 44),Z6030,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3547,Z7076,Z3547,Z3547⟩⟩,⟨⟨(R Z651 u93 93),(R Z4887 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),(R (R Z5592 u100 100) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2402,Z6296,Z2402,Z2402⟩,⟨Z3776,(R Z7491 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4284,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5046 u78 78) u114 114),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5721 u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2962 121),Z6610,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4596,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u118 118),(R Z5306 u115 115),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1977,(R Z5827 u114 114),Z1977,Z1977⟩,⟨Z3359,Z6895,Z3359,Z3359⟩⟩,⟨⟨Z523,(R Z4793 u114 114),Z523,Z523⟩,⟨Z1320,(R Z5439 u117 117),Z1320,Z1320⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6092 u111 111),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3609,Z7146,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4933 u78 78) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1586,Z5616,Z1586,Z1586⟩,⟨(R u44 Z2472 44),(R Z6364 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3875,(R Z7592 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u124 124),(R Z7743 u28 28),(R u65 Z19 65)⟩,⟨Z775,(R (R Z4979 u78 78) u100 100),Z775,Z775⟩,⟨Z1638,(R Z5654 u100 100),Z1638,Z1638⟩,⟨(R u54 Z2726 54),Z6452,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4355 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5241 u114 114),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u44 Z1829 44),(R Z5759 u124 124),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6741,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z387,(R Z4666 u124 124),Z387,Z387⟩,⟨(R u71 Z1171 71),Z5351,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z5954,Z2041,Z2041⟩,⟨Z3427,Z6971,Z3427,Z3427⟩⟩,⟨⟨(R u44 Z561 44),(R (R Z4845 u100 100) u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1375,(R Z5469 u117 117),Z1375,Z1375⟩,⟨(R u44 Z2257 44),Z6176,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3661,Z7308,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4105 u78 78) u117 117),Z35,Z35⟩,⟨(R Z807 u78 78),(R (R (R Z5000 u78 78) u100 100) u124 124),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1666 1),(R Z5673 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2843,Z6512,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z302 7),Z4467,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u29 Z1032 29),(R Z5262 u114 114),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1902,(R (R Z5784 u117 117) u124 124),Z1902,Z1902⟩,⟨Z3255,(R Z6783 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z453,(R Z4720 u117 117),Z453,Z453⟩,⟨(R u84 Z1219 84),Z5375,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2095 57),(R Z5992 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3495,(R Z7043 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z598 u108 108),Z4868,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1426,(R (R Z5497 u114 114) u124 124),Z1426,Z1426⟩,⟨(R Z2342 u111 111),Z6244,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3733,Z7377,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4236 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R (R Z5023 u78 78) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R Z5692 u100 100),Z1723,Z1723⟩,⟨(R u121 Z2949 121),(R Z6566 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4558,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1088,(R Z5290 u124 124),Z1088,Z1088⟩,⟨Z1954,(R (R Z5807 u115 115) u117 117),Z1954,Z1954⟩,⟨Z3322,(R Z6875 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R Z489 u78 78),Z4776,(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u121 Z1265 121),Z5402,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u108 108),Z6044,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3564,(R Z7097 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z663,(R (R Z4894 u115 115) u117 117),Z663,Z663⟩,⟨Z1553,(R Z5597 u100 100),Z1553,Z1553⟩,⟨Z2413,(R Z6312 u28 28),Z2413,Z2413⟩,⟨Z3833,Z7505,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z163,(R Z4292 u114 114),Z163,Z163⟩,⟨Z935,(R (R Z5056 u78 78) u124 124),Z935,Z935⟩,⟨Z1787,(R Z5730 u124 124),Z1787,Z1787⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6632,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4616 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),Z5314,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5834 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3376,Z6901,Z3376,Z3376⟩⟩,⟨⟨Z535,Z4800,Z535,Z535⟩,⟨Z1336,(R Z5445 u100 100),Z1336,Z1336⟩,⟨(R (R Z2240 u108 108) u111 111),Z6112,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3615,Z7158,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4940 u78 78) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,(R Z5621 u117 117),Z1598,Z1598⟩,⟨(R (R Z2501 u108 108) u111 111),Z6380,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨Z3883,Z7613,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R Z7690 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R (R Z4946 u78 78) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1604,Z5631,Z1604,Z1604⟩,⟨(R Z2506 u108 108),Z6408,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u84 Z181 84),Z4319,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z945 84),(R Z5204 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1813 u100 100),Z5737,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u57 Z3022 57),Z6656,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4631 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R Z5323 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5842 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z544,Z4828,Z544,Z544⟩,⟨Z1341,(R (R Z5452 u100 100) u124 124),Z1341,Z1341⟩,⟨(R u44 Z2246 44),Z6124,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4072 u78 78),(R (R Z7760 u28 28) u111 111),(R u65 Z24 65)⟩,⟨Z782,(R (R Z4985 u78 78) u114 114),Z782,Z782⟩,⟨Z1649,(R (R Z5659 u100 100) u117 117),Z1649,Z1649⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6468,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z270,Z4432,Z270,Z270⟩,⟨(R u84 Z1010 84),(R Z5249 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1873,(R Z5764 u117 117),Z1873,Z1873⟩,⟨(R u126 Z3202 126),Z6756,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4685 u114 114) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R (R Z5357 u100 100) u114 114),Z1182,Z1182⟩,⟨Z2058,Z5964,Z2058,Z2058⟩,⟨Z3445,(R Z6995 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z577,(R Z4853 u114 114),Z577,Z577⟩,⟨Z1386,(R Z5477 u117 117),Z1386,Z1386⟩,⟨(R u44 Z2262 44),(R Z6196 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3689,(R Z7333 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),(R (R Z5008 u78 78) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5679 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2860 120),(R Z6534 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4478 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u117 117),(R Z5271 u114 114),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1923 u117 117),(R Z5791 u115 115),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6819 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z462,(R Z4742 u78 78),Z462,Z462⟩,⟨(R u120 Z1224 120),Z5383,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2117 121),Z6004,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3505,Z7057,Z3505,Z3505⟩⟩,⟨⟨(R u29 Z609 29),Z4876,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u84 Z1437 84),(R Z5505 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2377 126),Z6260,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3752,(R Z7434 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4252,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R Z5035 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1737,(R (R (R Z5703 u100 100) u117 117) u124 124),Z1737,Z1737⟩,⟨(R u121 Z2955 121),Z6580,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4576 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5296 u124 124),Z1108,Z1108⟩,⟨Z1965,(R Z5817 u114 114),Z1965,Z1965⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩,⟨⟨Z499,Z4783,Z499,Z499⟩,⟨(R Z1282 u93 93),(R (R Z5413 u117 117) u124 124),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2189,(R Z6062 u28 28),Z2189,Z2189⟩,⟨Z3574,Z7119,Z3574,Z3574⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4925 u78 78) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1560,(R Z5604 u117 117),Z1560,Z1560⟩,⟨Z2425,Z6332,Z2425,Z2425⟩,⟨Z3858,(R Z7568 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4008,Z7713,(R u1 Z12 1)⟩,⟨Z761,(R (R Z4954 u78 78) u100 100),Z761,Z761⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z5639 u114 114) u117 117),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u54 Z2567 54),Z6420,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4332,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5214,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1817 u115 115),(R (R Z5743 u115 115) u117 117),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u57 Z3033 57),Z6688,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4645,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z5341,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3412,(R Z6936 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z548,Z4837,Z548,Z548⟩,⟨(R Z1363 u28 28),Z5456,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2250 44),Z6138,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3641,Z7273,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4084 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z794,(R (R Z4991 u78 78) u100 100),Z794,Z794⟩,⟨Z1654,(R Z5664 u100 100),Z1654,Z1654⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6492,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z289,Z4444,Z289,Z289⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5253 u100 100) u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1888,(R Z5770 u117 117),Z1888,Z1888⟩,⟨(R u126 Z3209 126),(R Z6761 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4695 u115 115) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u56 56),Z5365,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2071,Z5974,Z2071,Z2071⟩,⟨Z3456,Z7003,Z3456,Z3456⟩⟩,⟨⟨Z584,Z4859,Z584,Z584⟩,⟨Z1391,(R Z5484 u117 117),Z1391,Z1391⟩,⟨Z2295,Z6208,Z2295,Z2295⟩,⟨Z3696,(R Z7353 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4216,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R Z5014 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R (R Z5683 u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2914 120),(R Z6544 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4486 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5279 u114 114),Z1076,Z1076⟩,⟨Z1928,(R Z5796 u114 114),Z1928,Z1928⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6843 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z476,(R (R Z4749 u78 78) u124 124),Z476,Z476⟩,⟨(R u120 Z1228 120),(R Z5391 u114 114),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2125 121),(R Z6018 u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3521,Z7070,Z3521,Z3521⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4882,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5589 u100 100),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u126 Z2388 126),Z6276,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3759,(R Z7447 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4268 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z895,(R (R Z5040 u78 78) u124 124),Z895,Z895⟩,⟨(R Z1760 u100 100),(R Z5713 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2959 121),Z6602,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4590,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1119,(R Z5302 u114 114),Z1119,Z1119⟩,⟨(R Z1974 u118 118),Z5822,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3353,Z6892,Z3353,Z3353⟩⟩,⟨⟨Z518,Z4789,Z518,Z518⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5433,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,Z6076,Z2207,Z2207⟩,⟨Z3593,(R Z7130 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z713 7),(R Z4930 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1578,(R Z5611 u114 114),Z1578,Z1578⟩,⟨(R u44 Z2459 44),Z6356,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3864,(R Z7589 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R (R Z7738 u28 28) u111 111),(R u1 Z16 1)⟩,⟨Z772,(R (R Z4962 u78 78) u117 117),Z772,Z772⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5649 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2720 54),Z6432,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4344,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),(R Z5235 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1823 44),Z5754,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u121 Z3060 121),Z6731,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4652 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R Z5346 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2024 u111 111),(R (R Z5862 u114 114) u124 124),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3422,(R Z6961 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u44 Z555 44),(R Z4841 u100 100),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1370,Z5465,Z1370,Z1370⟩,⟨(R u44 Z2254 44),(R Z6160 u111 111),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3647,(R Z7297 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,(R (R Z4995 u78 78) u100 100),Z804,Z804⟩,⟨Z1658,(R (R Z5670 u100 100) u124 124),Z1658,Z1658⟩,⟨Z2839,Z6504,Z2839,Z2839⟩⟩,⟨⟨Z296,(R Z4456 u117 117),Z296,Z296⟩,⟨Z1023,Z5258,Z1023,Z1023⟩,⟨Z1897,(R (R Z5777 u114 114) u124 124),Z1897,Z1897⟩,⟨(R (R Z3232 u61 61) u64 64),Z6772,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R (R Z4715 u117 117) u124 124),Z436,Z436⟩,⟨(R u84 Z1213 84),(R Z5371 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨Z3472,Z7037,Z3472,Z3472⟩⟩,⟨⟨(R Z595 u108 108),(R Z4864 u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1422 84),(R Z5490 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6232,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3727,Z7364,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4224,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R Z5020 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R (R Z5688 u100 100) u115 115),Z1706,Z1706⟩,⟨(R u57 Z2946 57),(R Z6552 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4532 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1082,(R Z5286 u114 114),Z1082,Z1082⟩,⟨(R u54 Z1940 54),(R (R Z5803 u114 114) u117 117),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3319,(R Z6860 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z486,Z4773,Z486,Z486⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5398 u115 115),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6032,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3548,Z7083,Z3548,Z3548⟩⟩,⟨⟨Z653,(R (R Z4890 u114 114) u117 117),Z653,Z653⟩,⟨(R u126 Z1541 126),(R (R Z5593 u100 100) u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z6300,Z2404,Z2404⟩,⟨Z3821,Z7494,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,Z4286,Z141,Z141⟩,⟨Z907,(R (R (R Z5047 u78 78) u115 115) u117 117),Z907,Z907⟩,⟨Z1765,(R Z5723 u124 124),Z1765,Z1765⟩,⟨(R u121 Z2963 121),Z6612,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4600 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u118 118),(R (R Z5308 u117 117) u124 124),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1981 7),(R (R Z5828 u115 115) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3372,Z6896,Z3372,Z3372⟩⟩,⟨⟨Z525,(R Z4795 u117 117),Z525,Z525⟩,⟨Z1322,(R Z5441 u124 124),Z1322,Z1322⟩,⟨(R (R Z2237 u108 108) u111 111),Z6100,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3610,Z7147,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4935 u78 78) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1588,Z5617,Z1588,Z1588⟩,⟨(R (R Z2478 u46 46) u64 64),Z6368,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3880,(R (R Z7594 u28 28) u111 111),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4048,(R (R Z7745 u28 28) u111 111),(R u65 Z20 65)⟩,⟨Z777,(R Z4980 u78 78),Z777,Z777⟩,⟨Z1640,(R Z5655 u100 100),Z1640,Z1640⟩,⟨(R u54 Z2729 54),(R Z6454 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z247,(R Z4356 u117 117),Z247,Z247⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5243 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1831,Z5760,Z1831,Z1831⟩,⟨(R u126 Z3195 126),Z6743,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4668 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),(R Z5352 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z5956,Z2052,Z2052⟩,⟨Z3428,(R Z6972 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u44 Z564 44),(R (R Z4847 u100 100) u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1376,(R Z5471 u124 124),Z1376,Z1376⟩,⟨(R u44 Z2258 44),Z6180,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3663,(R Z7310 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4108 u78 78) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z808 u78 78),(R (R Z5001 u78 78) u100 100),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1672 1),(R (R Z5674 u100 100) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2848 u56 56),Z6514,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z303 7),Z4468,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u29 Z1038 29),(R Z5264 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1919,(R Z5785 u117 117),Z1919,Z1919⟩,⟨(R Z3258 u111 111),Z6786,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z456,(R Z4734 u78 78),Z456,Z456⟩,⟨(R u84 Z1220 84),(R Z5376 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2100 57),Z5996,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3498,Z7044,Z3498,Z3498⟩⟩,⟨⟨Z599,Z4869,Z599,Z599⟩,⟨(R u84 Z1428 84),(R Z5498 u114 114),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2344 u111 111),Z6248,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3735,Z7383,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4240 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R (R Z5025 u78 78) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R (R (R Z5694 u100 100) u114 114) u117 117),Z1724,Z1724⟩,⟨(R u121 Z2950 121),(R Z6568 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4560,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u54 Z1089 54),Z5291,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1957,(R Z5810 u115 115),Z1957,Z1957⟩,⟨Z3324,Z6884,Z3324,Z3324⟩⟩,⟨⟨Z490,Z4777,Z490,Z490⟩,⟨(R u121 Z1270 121),(R (R Z5404 u114 114) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u108 108),Z6048,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3566,Z7100,Z3566,Z3566⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4899 u117 117) u124 124),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u29 Z1554 29),Z5599,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2415,Z6316,Z2415,Z2415⟩,⟨Z3835,Z7513,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4305 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R Z5196 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1788,Z5731,Z1788,Z1788⟩,⟨Z3018,Z6636,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z341 7),Z4618,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R Z5315 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5837 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3378,Z6910,Z3378,Z3378⟩⟩,⟨⟨Z538,(R Z4807 u114 114),Z538,Z538⟩,⟨Z1337,(R Z5446 u100 100),Z1337,Z1337⟩,⟨(R Z2241 u111 111),Z6114,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3616,Z7176,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z733 71),(R Z4941 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u93 93),Z5625,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2502 u108 108) u111 111),Z6384,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3886,(R Z7633 u28 28),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3988,(R (R Z7694 u28 28) u111 111),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R (R Z4948 u78 78) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1605 u93 93),(R Z5632 u114 114),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u84 Z184 84),Z4320,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z948 84),(R Z5206 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1814 u100 100) u115 115),(R (R Z5739 u114 114) u117 117),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u57 Z3029 57),(R Z6664 u111 111),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4633 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R Z5325 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),(R Z5846 u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨Z545,(R Z4832 u114 114),Z545,Z545⟩,⟨Z1355,(R Z5453 u100 100),Z1355,Z1355⟩,⟨(R u44 Z2247 44),Z6128,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3633,Z7241,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4074 u78 78) u100 100),Z7798,(R u65 Z25 65)⟩,⟨Z783,(R (R Z4987 u78 78) u117 117),Z783,Z783⟩,⟨Z1651,(R (R Z5661 u100 100) u124 124),Z1651,Z1651⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6472,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z271,Z4434,Z271,Z271⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5250 u100 100),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1876,(R Z5766 u124 124),Z1876,Z1876⟩,⟨(R u126 Z3203 126),Z6757,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4687 u114 114) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),(R (R Z5359 u100 100) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2059 120),Z5968,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3451,(R Z6996 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z578,(R Z4855 u117 117),Z578,Z578⟩,⟨Z1388,Z5480,Z1388,Z1388⟩,⟨(R u44 Z2264 44),Z6200,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3690,Z7334,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4204,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R (R Z5010 u78 78) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),(R Z5680 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2877 u115 115) u117 117),(R Z6536 u28 28),(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4479 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5273 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1924,(R Z5792 u117 117),Z1924,Z1924⟩,⟨(R u126 Z3293 126),(R Z6839 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z464,(R Z4743 u78 78),Z464,Z464⟩,⟨(R u84 Z1225 84),(R Z5384 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2119 121),Z6008,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3506,(R Z7058 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u29 Z615 29),(R Z4877 u114 114),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1443 u124 124),(R Z5508 u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u126 Z2380 126),Z6264,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3754,(R Z7444 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4256,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),(R (R Z5036 u78 78) u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1743,(R (R Z5704 u100 100) u117 117),Z1743,Z1743⟩,⟨(R u121 Z2956 121),Z6584,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4582 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,Z5297,Z1110,Z1110⟩,⟨Z1968,(R Z5818 u115 115),Z1968,Z1968⟩,⟨Z3341,Z6889,Z3341,Z3341⟩⟩,⟨⟨Z503,Z4786,Z503,Z503⟩,⟨Z1288,(R Z5414 u117 117),Z1288,Z1288⟩,⟨(R u44 Z2194 44),(R Z6064 u28 28),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3575,Z7121,Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z4927 u78 78),Z705,Z705⟩,⟨Z1562,Z5608,Z1562,Z1562⟩,⟨Z2426,(R Z6340 u111 111),Z2426,Z2426⟩,⟨Z3859,(R Z7578 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4012,(R Z7733 u28 28),(R u1 Z13 1)⟩,⟨Z762,(R Z4956 u78 78),Z762,Z762⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5641 u114 114) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2579 54),Z6422,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4334,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z5216 u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,(R (R Z5748 u117 117) u124 124),Z1819,Z1819⟩,⟨(R u57 Z3034 57),(R Z6708 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4646,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z5342,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R (R Z5856 u114 114) u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3413,Z6937,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z550 44),(R Z4838 u100 100),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1364 u28 28),(R Z5458 u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2251 44),Z6144,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3642,Z7293,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4086 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z801,(R (R Z4992 u78 78) u100 100),Z801,Z801⟩,⟨Z1655,(R Z5665 u100 100),Z1655,Z1655⟩,⟨Z2825,(R Z6494 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z292,(R Z4448 u114 114),Z292,Z292⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5254 u100 100) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1893,(R Z5772 u124 124),Z1893,Z1893⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6764,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4704 u115 115) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5366,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2072 120),Z5976,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩,⟨⟨Z589,Z4860,Z589,Z589⟩,⟨Z1392,(R Z5486 u124 124),Z1392,Z1392⟩,⟨Z2308,Z6212,Z2308,Z2308⟩,⟨Z3708,(R Z7355 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4220,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R Z5015 u78 78) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R (R Z5685 u100 100) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6546 u28 28),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4487 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5280 u115 115),Z1077,Z1077⟩,⟨Z1931,(R Z5797 u115 115),Z1931,Z1931⟩,⟨(R u126 Z3306 126),(R (R Z6845 u28 28) u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z480,Z4768,Z480,Z480⟩,⟨Z1235,(R Z5395 u124 124),Z1235,Z1235⟩,⟨(R u121 Z2126 121),(R Z6020 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4883 u114 114),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5590 u100 100),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u126 Z2391 126),(R Z6284 u111 111),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3762,(R Z7448 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4276,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),(R (R (R Z5043 u78 78) u114 114) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5717,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2960 121),Z6606,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,Z4594,Z334,Z334⟩,⟨(R Z1124 u118 118),(R (R Z5303 u115 115) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1975 u118 118),(R (R Z5824 u114 114) u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3355,Z6893,Z3355,Z3355⟩⟩,⟨⟨Z519,Z4791,Z519,Z519⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5435,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2230,Z6080,Z2230,Z2230⟩,⟨Z3595,(R Z7132 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4931 u78 78) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,(R Z5613 u117 117),Z1584,Z1584⟩,⟨(R u44 Z2461 44),Z6360,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3866,(R Z7590 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4024,(R Z7741 u28 28),(R u1 Z17 1)⟩,⟨Z773,(R (R Z4964 u78 78) u124 124),Z773,Z773⟩,⟨Z1635,(R Z5652 u124 124),Z1635,Z1635⟩,⟨(R u54 Z2722 54),(R Z6440 u111 111),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4348 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5236,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1825,(R Z5755 u114 114),Z1825,Z1825⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6738 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4660 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5348 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2030,(R (R (R Z5864 u115 115) u117 117) u124 124),Z2030,Z2030⟩,⟨Z3424,Z6964,Z3424,Z3424⟩⟩,⟨⟨Z557,(R Z4842 u100 100),Z557,Z557⟩,⟨Z1372,Z5466,Z1372,Z1372⟩,⟨(R u44 Z2255 44),Z6168,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3649,Z7298,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4096 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z805 u78 78),(R (R (R Z4996 u78 78) u100 100) u114 114),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1659,(R Z5671 u100 100),Z1659,Z1659⟩,⟨Z2840,Z6506,Z2840,Z2840⟩⟩,⟨⟨(R Z297 u78 78),(R Z4462 u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1025 29),Z5260,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1898,(R Z5778 u114 114),Z1898,Z1898⟩,⟨(R (R Z3233 u61 61) u64 64),Z6773,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4716 u117 117) u124 124),Z440,Z440⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5373,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2086 57),Z5988,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3488,Z7038,Z3488,Z3488⟩⟩,⟨⟨(R Z596 u108 108),(R Z4866 u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1423,(R Z5492 u124 124),Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),Z6236,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3729,(R Z7367 u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4228,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R Z5021 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R (R Z5689 u100 100) u117 117),Z1712,Z1712⟩,⟨(R u57 Z2947 57),(R (R Z6558 u28 28) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4540 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1083 54),(R Z5287 u115 115),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u54 Z1943 54),(R (R Z5805 u114 114) u124 124),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3320,Z6864,Z3320,Z3320⟩⟩,⟨⟨(R Z487 u78 78),Z4774,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5399 u117 117),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨Z3550,Z7084,Z3550,Z3550⟩⟩,⟨⟨Z654,(R (R Z4892 u114 114) u124 124),Z654,Z654⟩,⟨(R u126 Z1544 126),(R (R Z5594 u100 100) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2407,Z6304,Z2407,Z2407⟩,⟨Z3823,(R Z7502 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z156,Z4288,Z156,Z156⟩,⟨(R Z915 u114 114),(R (R (R Z5049 u78 78) u115 115) u124 124),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1773,(R Z5726 u114 114),Z1773,Z1773⟩,⟨(R u121 Z2964 121),(R Z6620 u111 111),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4602 u115 115),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u118 118),(R Z5309 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1984 7),(R Z5831 u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3373,(R Z6898 u111 111),Z3373,Z3373⟩⟩,⟨⟨Z526,(R Z4797 u124 124),Z526,Z526⟩,⟨Z1326,(R Z5443 u100 100),Z1326,Z1326⟩,⟨(R (R Z2238 u108 108) u111 111),Z6104,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3613,Z7153,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z4937 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z5618,Z1589,Z1589⟩,⟨Z2495,Z6372,Z2495,Z2495⟩,⟨Z3881,(R Z7596 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u78 78),(R Z7749 u28 28),(R u65 Z21 65)⟩,⟨Z778,(R Z4981 u78 78),Z778,Z778⟩,⟨Z1642,(R Z5656 u100 100),Z1642,Z1642⟩,⟨Z2732,(R Z6456 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z267,(R Z4364 u124 124),Z267,Z267⟩,⟨(R u84 Z1007 84),Z5246,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u44 Z1833 44),Z5761,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u126 Z3198 126),(R Z6745 u111 111),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4670,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5353 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z5958,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3430,Z6985,Z3430,Z3430⟩⟩,⟨⟨Z573,(R Z4848 u100 100),Z573,Z573⟩,⟨Z1377,Z5472,Z1377,Z1377⟩,⟨(R u44 Z2259 44),Z6184,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3665,Z7320,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4116 u78 78) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,(R Z5002 u78 78),Z809,Z809⟩,⟨(R u1 Z1677 1),(R (R Z5675 u100 100) u115 115),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2849 u56 56),Z6516,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4469 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u29 Z1041 29),(R Z5266 u124 124),(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨(R Z1920 u117 117),(R Z5788 u124 124),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3259,Z6788,Z3259,Z3259⟩⟩,⟨⟨Z457,(R Z4735 u78 78),Z457,Z457⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5378 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2102 57),Z5998,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3500,Z7046,Z3500,Z3500⟩⟩,⟨⟨Z603,(R Z4870 u114 114),Z603,Z603⟩,⟨(R u84 Z1431 84),(R (R Z5499 u115 115) u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2345 u111 111),Z6252,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3739,(R Z7401 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4248 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,(R (R Z5027 u78 78) u124 124),Z864,Z864⟩,⟨Z1726,(R (R (R Z5696 u100 100) u114 114) u124 124),Z1726,Z1726⟩,⟨(R u121 Z2952 121),Z6570,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4562,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u54 Z1092 54),(R Z5292 u114 114),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1959,(R (R Z5812 u117 117) u124 124),Z1959,Z1959⟩,⟨Z3325,Z6885,Z3325,Z3325⟩⟩,⟨⟨(R Z491 u78 78),(R Z4778 u114 114),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z5406 u114 114) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u108 108),Z6052,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3569,Z7107,Z3569,Z3569⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4900 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u29 Z1555 29),Z5600,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2417,Z6320,Z2417,Z2417⟩,⟨Z3837,Z7515,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4306 u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z940 u20 20),Z5197,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1789,(R Z5732 u114 114),Z1789,Z1789⟩,⟨(R u57 Z3019 57),(R Z6642 u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4624,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),Z5317,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R (R Z5838 u114 114) u115 115),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3380,Z6917,Z3380,Z3380⟩⟩,⟨⟨Z540,(R Z4809 u117 117),Z540,Z540⟩,⟨Z1338,(R Z5447 u100 100),Z1338,Z1338⟩,⟨(R u44 Z2243 44),Z6116,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3618,(R Z7178 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z736 71),(R Z4942 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u93 93),(R Z5626 u114 114),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2503 u108 108) u111 111),(R Z6392 u111 111),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3922,(R Z7643 u28 28),Z3922,Z3922⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40141 ok40141)
