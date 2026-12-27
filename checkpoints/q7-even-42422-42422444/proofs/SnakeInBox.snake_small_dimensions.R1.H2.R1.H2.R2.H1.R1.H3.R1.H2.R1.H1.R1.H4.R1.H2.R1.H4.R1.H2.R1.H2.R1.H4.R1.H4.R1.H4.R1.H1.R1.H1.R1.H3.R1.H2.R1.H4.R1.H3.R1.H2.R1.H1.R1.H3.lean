import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s33619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 7305766433879904206896) (lf 57349)) (node (lf 10625756967207314882576) (lf 128651921014870) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 1153027620231151800) (lf 9150485875051465343020) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500755045) (lf 1103464381473275916) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9740205143286557491204) (lf 105557411430411) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 1144000075715018776) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 981883681256456244) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 6272640657369000624136) (lf 2023635) (lf 2023635))) (node (node (lf 663569) (lf 1144000076588236828) (lf 663569) (lf 663569)) (node (lf 12953460909) (lf 125351037239320) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 8043735284817523802176) (lf 14698586323) (lf 14698586323)) (node (lf 2105537) (lf 7231817308207136849932) (lf 2105537) (lf 2105537))) (node (node (lf 1677893641) (lf 1026920777309929483) (lf 1677893641) (lf 1677893641)) (node (lf 136901614297269) (lf 8412670146501176623132) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451359) (lf 1026937269984690260) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 8191210135125922136086) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335429) (lf 3244399) (lf 12348883024) (lf 1335429)) (node (lf 12013887651) (lf 125353386082400) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 8412697176895033917484) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139978) (lf 6124949611188743929864) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 80999653353768227677749252) (lf 125353386082328) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 98961818288152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291233317385788735498) (lf 9150639001836842729524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800663) (lf 7453277314084833198088) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 94567328907308) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 7379472334386467536924) (lf 12148170915) (lf 12148170915)) (node (lf 14295802005) (lf 9150566950839874437184) (lf 14295802005) (lf 14295802005)) (node (lf 3211529) (lf 891789697402585100) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 981890280943468608) (lf 1286173) (lf 1286173)) (node (lf 12013887643) (lf 1035913683048071196) (lf 12013887643) (lf 12013887643)) (node (lf 7181492323) (lf 125351037239382) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 8191102050933888303130) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 107759119499332) (lf 2483101701)) (node (lf 15369347237) (lf 1117018060974129252) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182403) (lf 9150638997438796218412) (lf 125908377182403) (lf 125908377182403)) (node (lf 110621361574202983892762670) (lf 6051207670890045292552) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 647185) (lf 810733704162213916) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 900825483422728216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120959836651660) (lf 8412670160794827784246) (lf 120959836651660) (lf 120959836651660)) (node (lf 25233924200) (lf 882780300735184904) (lf 25233924200) (lf 25233924200))) (node (node (lf 83418980732527781374738436) (lf 98965106901044) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002857885867424759956) (lf 8412526031313100505116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 954873078608461896) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 7453178241490100633620) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 109960223260744) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 8043591158634331406380) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1117012562409160794) (lf 7047258149) (lf 7047258149)) (node (lf 3227975) (lf 8781541976481743814682) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221666949) (lf 9060401163) (lf 13221666949) (lf 13221666949)) (node (lf 11745419427) (lf 1144050653854679160) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 8633941016587685855284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17181819056) (lf 6493947543058389352456) (lf 17181819056) (lf 17181819056))) (node (node (lf 1302663) (lf 981870490002604060) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1117002666804314136) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 8486529194683838267446) (lf 14966972615) (lf 14966972615)) (node (lf 141304358887647) (lf 6124985642184786214924) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 30238650343447) (lf 1116991672695062580) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 8043645193033766928412) (lf 135802505339063) (lf 135802505339063)) (node (lf 990912328639266970) (lf 1117002666804510792) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326235) (lf 7305604289999667413014) (lf 3326235) (lf 3326235))) (node (node (lf 14966841503) (lf 1026937269984591883) (lf 14966841503) (lf 14966841503)) (node (lf 12819292335) (lf 7379562415175108132908) (lf 12819292335) (lf 12819292335)) (node (lf 108203214782563847118798918) (lf 1144050653250650208) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 999900283486847014) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548869) (lf 3539297) (lf 909831590682116158) (lf 548869)) (node (lf 2885984291) (lf 139646433148939) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 1621361843598311524) (lf 134699570298892) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 900799099506311300) (lf 116557292929048) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166211170440) (lf 900814488306286616) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259970569) (lf 1026919677798645812) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 819749699509993516) (lf 11879456905) (lf 11879456905)) (node (lf 12953460909) (lf 139646433230872) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 8634031095177303195712) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 8191048000041778364428) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 1116992772206690358) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 981870486714236956) (lf 12953526453) (lf 12953526453)) (node (lf 139652943790286) (lf 1144030862041153620) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211569) (lf 891795194960723990) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335431) (lf 3482023) (lf 7453376422963449479230) (lf 1335431)) (node (lf 55528894275619) (lf 126450683084811) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 9371927868729675431980) (lf 1613893) (lf 1613893)) (node (lf 1071985919098699946) (lf 7453115184498247565320) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9731940485) (lf 126453166161944) (lf 9731940485) (lf 9731940485)) (node (lf 24741897609229) (lf 1035926877187244056) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698504387) (lf 864791190456238134) (lf 14698504387) (lf 14698504387)) (node (lf 7986667575) (lf 909828288926007304) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1116987273641295883) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 774704904257503260) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1053947873035288640) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 6124994653782087483412) (lf 3326217) (lf 3326217))) (node (node (lf 1946329101) (lf 1026926277217255488) (lf 1946329101) (lf 1946329101)) (node (lf 103366039781530) (lf 8634103132980131954716) (lf 103366039781530) (lf 103366039781530)) (node (lf 15772459235) (lf 139646433230934) (lf 15772459235) (lf 15772459235)) (node (lf 3326271) (lf 828759098794573850) (lf 3326271) (lf 3326271)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 108858631127110) (lf 4630618117)) (node (lf 99517413499013) (lf 1144039658134208523) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 7379517383576880857140) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943791) (lf 828744803935240200) (lf 16040943791) (lf 16040943791))) (node (node (lf 385031) (lf 864776894657298443) (lf 385031) (lf 385031)) (node (lf 3288719399) (lf 105559559241752) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 1026920777310191670) (lf 5436465223) (lf 5436465223)) (node (lf 2105589) (lf 891787499989942280) (lf 2105589) (lf 2105589))) (node (node (lf 99516339626117) (lf 981883680853491723) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638307680295) (lf 7084369465202851627036) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275482) (lf 109957605933128) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211543) (lf 882806691967041556) (lf 3211543) (lf 3211543))) (node (node (lf 778271) (lf 1053952273028038728) (lf 778271) (lf 778271)) (node (lf 69823350956079) (lf 8633886968994110799916) (lf 69823350956079) (lf 69823350956079)) (node (lf 134155788370116) (lf 9371972930014716657754) (lf 134155788370116) (lf 134155788370116)) (node (lf 3162443) (lf 828753601907441700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 188423) (lf 85770966892568) (lf 188423) (lf 188423)) (node (lf 15503646887) (lf 810733698323546136) (lf 15503646887) (lf 15503646887)) (node (lf 127007486189767) (lf 8412616116499787612212) (lf 127007486189767) (lf 127007486189767)) (node (lf 974947) (lf 7453178234893030866952) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1026906483658555403) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 1117009263874179096) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 9371981917422762115126) (lf 53331750412361) (lf 53331750412361)) (node (lf 140204310388927) (lf 7010429357724455305228) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 47832447049751) (lf 1144013269854748683) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 8633941003393546321948) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 9371972920119112007752) (lf 14832853149) (lf 14832853149)) (node (lf 3178785) (lf 738672809240461334) (lf 3178785) (lf 3178785))) (node (node (lf 6509813785) (lf 1053958868151468043) (lf 6509813785) (lf 6509813785)) (node (lf 17114325151) (lf 864785692898099244) (lf 17114325151) (lf 17114325151)) (node (lf 131407143526567) (lf 9150639028225121796196) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 8191246172719034187814) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548875) (lf 3424615) (lf 107764488208452) (lf 548875)) (node (lf 6644097059) (lf 1026940570868416602) (lf 6644097059) (lf 6644097059)) (node (lf 5570617411) (lf 9371900847131911159852) (lf 5570617411) (lf 5570617411)) (node (lf 7449960523) (lf 134700107169812) (lf 7449960523) (lf 7449960523))) (node (node (lf 352267) (lf 5771558923) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 94564442800152) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490512009) (lf 1144013269855109172) (lf 13490512009) (lf 13490512009)) (node (lf 2007253) (lf 8781397851398063046664) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 900814488306286599) (lf 1812111379) (lf 1812111379)) (node (lf 12953460881) (lf 1144039658134208536) (lf 12953460881) (lf 12953460881)) (node (lf 186922681647124) (lf 1026926274868330560) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163))) (node (node (lf 120407194837147) (lf 900825487650652224) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116998273120780468) (lf 1053928081825906716) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 139652943691934) (lf 8634112170965712289876) (lf 139652943691934) (lf 139652943691934)) (node (lf 3375413) (lf 82470352060438) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3506547) (lf 104460584615998) (lf 1597579)) (node (lf 11611185315) (lf 128652189450336) (lf 11611185315) (lf 11611185315)) (node (lf 11953868501719538221060) (lf 1116987273641721900) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1957999) (lf 6124985639985762959368) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 136348770959384) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292621) (lf 864791188308672536) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314768067) (lf 7822320307239519846454) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114783975) (lf 1071957875511640072) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465171) (lf 819754097288069172) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140480991253) (lf 9150359765465805717532) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104419007622332438) (lf 8634103152771341254720) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260685) (lf 7453160227091591118868) (lf 3260685) (lf 3260685))) (node (node (lf 103914386137229) (lf 1053947874981527616) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548461) (lf 9150620974244193681436) (lf 1548461) (lf 1548461)) (node (lf 15504007363) (lf 1144039658134208598) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 909828290133966874) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9463472261) (lf 3506559) (lf 1071965570348154950) (lf 9463472261)) (node (lf 1368103) (lf 1117019160754192486) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 8633895980591412068404) (lf 14295801989) (lf 14295801989)) (node (lf 17114718415) (lf 7453160220494521352200) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187979) (lf 954848888546885643) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1116998268757737496) (lf 4228243499) (lf 4228243499)) (node (lf 6375989323) (lf 8412697182392592056374) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 909801898499457032) (lf 1810621) (lf 1810621))) (node (node (lf 810733704834072708) (lf 98965375418420) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512784544503578662) (lf 819740900531290140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 1117002666804428872) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326231) (lf 7305793440084505690132) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 116557292945492) (lf 4228112407) (lf 4228112407)) (node (lf 11732696719620923834398) (lf 7379517379178834346028) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1892455) (lf 1035953265466703968) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 891802893152731172) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1237127) (lf 94567328481304) (lf 1237127) (lf 1237127)) (node (lf 11879637157) (lf 954848888546885656) (lf 11879637157) (lf 11879637157)) (node (lf 1035937878814244998) (lf 8412670159695316156468) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811059) (lf 8781343808202534502408) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 1053928083772227612) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 125351037157400) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502259728) (lf 900825484362317888) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153061708850118846) (lf 666609716033650700) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 819742003734659206) (lf 900819985864507403) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135801968320663) (lf 8043681221830785957916) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826911) (lf 9372062992111659581512) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8191102048734865047574) (lf 3162407) (lf 3162407))) (node (node (lf 6509797393) (lf 119856096297046) (lf 6509797393) (lf 6509797393)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 9371999958209550696550) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 7305703380186586021930) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 108864000032838) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 1053962166686400523) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 1053936877918928940) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 5460866824533992112136) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 9060483096) (lf 1400971) (lf 1400971)) (node (lf 11611234467) (lf 1144008871808172056) (lf 11611234467) (lf 11611234467)) (node (lf 58829979639883) (lf 9371972909123995729972) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 7453250292487068925960) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 981879285827190828) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 1144042956669141016) (lf 3691405347) (lf 3691405347)) (node (lf 14832804051) (lf 981890278326222912) (lf 14832804051) (lf 14832804051)) (node (lf 3514795) (lf 8191120057635816423436) (lf 3514795) (lf 3514795))) (node (node (lf 10671579283) (lf 954868683447631936) (lf 10671579283) (lf 10671579283)) (node (lf 12684976283) (lf 8486484144393913319452) (lf 12684976283) (lf 12684976283)) (node (lf 1859683) (lf 9371999948313946046548) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 6272640667264605274138) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 891820485338775620) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 139647037456480) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853827) (lf 9371972904725949218860) (lf 117111478853827) (lf 117111478853827)) (node (lf 13503584176538450182190) (lf 666607517010395144) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6346382602072256233604) (lf 774704900767711243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103915460010125) (lf 1026920777309929496) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832722061) (lf 8633977046484216512566) (lf 14832722061) (lf 14832722061)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 46732801155093) (lf 900818890580885556) (lf 46732801155093) (lf 46732801155093)) (node (lf 169328347742228) (lf 7379508363183486566428) (lf 169328347742228) (lf 169328347742228)) (node (lf 1736904) (lf 9371981922920320254016) (lf 1736904) (lf 1736904)) (node (lf 3211535) (lf 6272586620770541846548) (lf 3211535) (lf 3211535))) (node (node (lf 990895282651873428) (lf 1144019867529101376) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 7084360466799689891884) (lf 12953559197) (lf 12953559197)) (node (lf 8634112179769926238370) (lf 1144050653250650198) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 882790196339834906) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 98965106622475) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1117021358502264843) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 8043645206227906461748) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485231) (lf 8781325793804024987656) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695889) (lf 85771235803164) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 109957605818392) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 1035927976699232310) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640414) (lf 8781650052977196253192) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822230220957683957892) (lf 1035926879402246196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091763) (lf 9371765730346996776988) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 8634058121173113978952) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 81370840432660) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 116557293027412) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 8412535047308448284716) (lf 12953575583) (lf 12953575583)) (node (lf 57731273252903) (lf 1053968763756265568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 882806693175001126) (lf 3244369) (lf 3244369)))) (node (node (node (lf 40133852209157) (lf 98965375057944) (lf 40133852209157) (lf 40133852209157)) (node (lf 11879637129) (lf 1026906483658555416) (lf 11879637129) (lf 11879637129)) (node (lf 44535120453701) (lf 98962489655348) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 7305649318299359805448) (lf 2007267) (lf 2007267))) (node (node (lf 139273) (lf 1116978477548142603) (lf 139273) (lf 139273)) (node (lf 11879702701) (lf 1026940568519524376) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 8633977051981774651456) (lf 6107619411) (lf 6107619411)) (node (lf 2105599) (lf 6051225687487578062860) (lf 2105599) (lf 2105599))) (node (node (lf 819742003734659206) (lf 100061329932299) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 9150485866255372320796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 1053958868151484500) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 891813891356016662) (lf 3309863) (lf 3309863))) (node (node (lf 6510092313) (lf 125353386082390) (lf 6510092313) (lf 6510092313)) (node (lf 106115691421873) (lf 900814489917128748) (lf 106115691421873) (lf 106115691421873)) (node (lf 1071983720075411622) (lf 1103464381204840456) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211615) (lf 891806191687614506) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 891809488611885104) (lf 90117)) (node (lf 10625756967207314849808) (lf 136348502523990) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1153027620231151792) (lf 9371846803936382615596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 57731273498697) (lf 1103473177566429196) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9740205143287027277830) (lf 105562444922904) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 810742494416699416) (lf 12416589961) (lf 12416589961)) (node (lf 57729259986953) (lf 8412697181293080428596) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 6494001586253917896712) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 810742499986800684) (lf 5436219409) (lf 5436219409)) (node (lf 11879686289) (lf 126450683084824) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 954868680561950784) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 7305604284502109274124) (lf 3162371) (lf 3162371))) (node (node (lf 1261021641035644936) (lf 1035927978913873974) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526455) (lf 8634031075386093895708) (lf 12953526455) (lf 12953526455)) (node (lf 69825364418639) (lf 1035944469373648980) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260715) (lf 855766399552307222) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597573) (lf 3285391) (lf 130854232637520) (lf 1597573)) (node (lf 15235113123) (lf 125351037239307) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 8486484153190006341676) (lf 14161633475) (lf 14161633475)) (node (lf 130857656139946) (lf 6272523563778688778248) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9887580933094851559428) (lf 125353654517784) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1417261) (lf 981883680853491736) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 9371999930721760002100) (lf 13893198019) (lf 13893198019)) (node (lf 8523800631) (lf 855785093397463048) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1035922479140667403) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7822194192156302082076) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 9371927879724791709760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 891789699013197836) (lf 3227913) (lf 3227913))) (node (node (lf 1946378261) (lf 981890277923356683) (lf 1946378261) (lf 1946378261)) (node (lf 104466222563498) (lf 1053928081825988636) (lf 104466222563498) (lf 104466222563498)) (node (lf 6913024067) (lf 126450683084886) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 6494019610548032061466) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 999906876395864132) (lf 4630585349)) (node (lf 12148056197) (lf 1117018059967332363) (lf 12148056197) (lf 12148056197)) (node (lf 14295834821) (lf 9371999926323713490988) (lf 14295834821) (lf 14295834821)) (node (lf 16040943847) (lf 6124994647185017716744) (lf 16040943847) (lf 16040943847))) (node (node (lf 253963) (lf 819740903148535836) (lf 253963) (lf 253963)) (node (lf 846773498580074636) (lf 954868679756480536) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14765555852) (lf 8634031089679745056822) (lf 14765555852) (lf 14765555852)) (node (lf 16712130745) (lf 7453376393276635529224) (lf 16712130745) (lf 16712130745))) (node (node (lf 99516339626131) (lf 98961818288139) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 8633886960198017777692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 8412670170690432434248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 8191093040436098662420) (lf 3195157) (lf 3195157))) (node (node (lf 253979) (lf 1026930675263766600) (lf 253979) (lf 253979)) (node (lf 35738356211759) (lf 810742497369554988) (lf 35738356211759) (lf 35738356211759)) (node (lf 57731139018789) (lf 1144034160576036954) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260743) (lf 84669375315994) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221798021) (lf 9060483083) (lf 13221798021) (lf 13221798021)) (node (lf 12282290339) (lf 1144050653250650123) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 9150449850652492824628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1949872) (lf 7010456377123196321800) (lf 1949872) (lf 1949872))) (node (node (lf 1433735) (lf 85770967449628) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 1144024264971190296) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 8634103147273783115830) (lf 16040714439) (lf 16040714439)) (node (lf 141304358887615) (lf 6272559594774731063308) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47830836387863) (lf 1116991671687872523) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 864776896805077020) (lf 101717107859607) (lf 101717107859607)) (node (lf 999919527894007962) (lf 1144024264971386952) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 7453178242589612261398) (lf 3375389) (lf 3375389))) (node (node (lf 999903581552459926) (lf 1035944471588290644) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 7822284272944942678060) (lf 12819292319) (lf 12819292319)) (node (lf 108203214782563847118798886) (lf 8634112179761805312100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424597) (lf 101166210678822) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 104465953325118) (lf 548871)) (node (lf 3422855203) (lf 139647305891926) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 8486457131592242069548) (lf 4765294659) (lf 4765294659)) (node (lf 1621353597059760200) (lf 1103503963892465676) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1138699) (lf 116553869885451) (lf 1138699) (lf 1138699)) (node (lf 101166882275464) (lf 954857684640038936) (lf 101166882275464) (lf 101166882275464)) (node (lf 57729796874249) (lf 1035926877187604532) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108019663920054450) (lf 7453232278088559411208) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 96766755176584) (lf 864785695515344940) (lf 96766755176584) (lf 96766755176584)) (node (lf 11879686289) (lf 1035953265466703896) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 8781343810401557757964) (lf 3227907) (lf 3227907))) (node (node (lf 10404368998033204142090) (lf 1116992771199516683) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 136902151184565) (lf 85768350122012) (lf 136902151184565) (lf 136902151184565)) (node (lf 122610177917086) (lf 8634103163766457532500) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244337) (lf 8191246163922941165590) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597575) (lf 3359091) (lf 891817185193279550) (lf 1597575)) (node (lf 29140078338053) (lf 126453166162016) (lf 29140078338053) (lf 29140078338053)) (node (lf 55531042021443) (lf 1026915279752134700) (lf 55531042021443) (lf 55531042021443)) (node (lf 876645) (lf 8190984947447971807240) (lf 876645) (lf 876645))) (node (node (lf 95118293082253) (lf 128651921014808) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 1053941275965161496) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246211) (lf 8412580088802280210486) (lf 15772246211) (lf 15772246211)) (node (lf 17114800375) (lf 101164197216264) (lf 17114800375) (lf 17114800375))) (node (node (lf 7748434236364146507923) (lf 1116987274916986924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466531) (lf 8412490002516081475612) (lf 1466531) (lf 1466531)) (node (lf 65426780905495) (lf 1116998268757999680) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178765) (lf 6272568606372032331796) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 1035933476472012864) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104465551409306) (lf 9150611967044938924060) (lf 104465551409306) (lf 104465551409306)) (node (lf 15369789635) (lf 1035953265466703958) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7305703371390492999706) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 1071965570347958342) (lf 2483200005)) (node (lf 125905692565637) (lf 1053968763756265483) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 7822239241346715402292) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114718439) (lf 7010438362724686807048) (lf 17114718439) (lf 17114718439))) (node (node (lf 647199) (lf 864776899690758172) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 1026926274868150296) (lf 4228259887) (lf 4228259887)) (node (lf 6376005711) (lf 1035927976699150390) (lf 6376005711) (lf 6376005711)) (node (lf 2105565) (lf 8781541966586139164680) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670533) (lf 98962489376775) (lf 117108525670533) (lf 117108525670533)) (node (lf 30239992635415) (lf 7379517370382741323804) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224209946) (lf 1026930672914841672) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227927) (lf 891813891221798932) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 69823350956063) (lf 9150395803058917769260) (lf 69823350956063) (lf 69823350956063)) (node (lf 134155788370084) (lf 9150639022727563657306) (lf 134155788370084) (lf 134155788370084)) (node (lf 3195211) (lf 7453250307880231714852) (lf 3195211) (lf 3195211)))) (node (node (node (lf 319495) (lf 85763786211339) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 819740897712504856) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 8633977045384704884788) (lf 127007486173379) (lf 127007486173379)) (node (lf 974931) (lf 693629114774667272) (lf 974931) (lf 974931))) (node (node (lf 1695919) (lf 1026906486276390940) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 1144030862041055256) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502259728) (lf 9150639002936354357302) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140204310257855) (lf 7231790286609372577804) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84022336846697872777953286) (lf 864791193073483830) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642742935) (lf 9150449837458353291292) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810645) (lf 8634112164368642523208) (lf 1810645) (lf 1810645)) (node (lf 3244321) (lf 828753600967917590) (lf 3244321) (lf 3244321))) (node (node (lf 6510092319) (lf 1117009263874179083) (lf 6510092319) (lf 6510092319)) (node (lf 140200551833775) (lf 8412580083304722071596) (lf 140200551833775) (lf 140200551833775)) (node (lf 127008828350631) (lf 9371999957110039068772) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408215) (lf 891803992664358950) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286739) (lf 3457383) (lf 107764488405060) (lf 286739)) (node (lf 11208532131) (lf 1026940568519524363) (lf 11208532131) (lf 11208532131)) (node (lf 6644359235) (lf 981879282807259180) (lf 6644359235) (lf 6644359235)) (node (lf 7181262891) (lf 1103503964429336596) (lf 7181262891) (lf 7181262891))) (node (node (lf 614411) (lf 9328836632) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1026915279751708696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 8486529193584326639668) (lf 13490495625) (lf 13490495625)) (node (lf 2007221) (lf 6494019600652427411464) (lf 2007221) (lf 2007221))) (node (node (lf 5570207763) (lf 954857684640038923) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 1117019159478976536) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1035933474257289280) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 8781388846397831544844) (lf 3326211) (lf 3326211))) (node (node (lf 10537361555) (lf 900825483422728203) (lf 10537361555) (lf 10537361555)) (node (lf 12819341483) (lf 1144000075715493916) (lf 12819341483) (lf 12819341483)) (node (lf 1144036915530023070) (lf 9150621005030519259220) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391797) (lf 999881587628425238) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3252619) (lf 8781650082664010203198) (lf 1335443)) (node (lf 12148056227) (lf 136348502524000) (lf 12148056227) (lf 12148056227)) (node (lf 11953940559313576148996) (lf 1144008871808598060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 69826438324327) (lf 828743704423596040) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10537246853) (lf 139647037456408) (lf 10537246853) (lf 10537246853)) (node (lf 95119232770189) (lf 900819985864507416) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 900819986804178998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17114783927) (lf 7305766411889671651336) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801122323) (lf 819754097556504628) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347856932) (lf 9371720694350722990108) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248573974) (lf 9150611986836148224064) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293453) (lf 8191029990041315360788) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 1116998269764829248) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548445) (lf 9150638988642703196188) (lf 1548445) (lf 1548445)) (node (lf 15504007331) (lf 1053968763756265558) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 101165405175834) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 111057654382666) (lf 10000343173)) (node (lf 56628540137507) (lf 1144040758250029158) (lf 56628540137507) (lf 56628540137507)) (node (lf 15369543813) (lf 9371765743541136310324) (lf 15369543813) (lf 15369543813)) (node (lf 17114718383) (lf 675614716265152520) (lf 17114718383) (lf 17114718383))) (node (node (lf 1187975) (lf 954848892238331932) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1144019866924613656) (lf 7449468971) (lf 7449468971)) (node (lf 7449731147) (lf 8634058111277509328950) (lf 7449731147) (lf 7449731147)) (node (lf 140753864720572) (lf 999873890375827464) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 954848892909928580) (lf 1026919680147488820) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578646) (lf 8412535038512355262492) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733373595) (lf 1144024264971305032) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 8191237155624174780436) (lf 3408153) (lf 3408153))) (node (node (lf 6375596055) (lf 116554004594699) (lf 6375596055) (lf 6375596055)) (node (lf 11732696719070564040734) (lf 7822239236948668891180) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 57731273482279) (lf 1053967664244621408) (lf 57731273482279) (lf 57731273482279)) (node (lf 3342667) (lf 828755801064947750) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 98959536357383) (lf 1368199) (lf 1368199)) (node (lf 12416508069) (lf 85767678558232) (lf 12416508069) (lf 12416508069)) (node (lf 1035941177416278150) (lf 8634031088580233429044) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 679987) (lf 6125057697579801018376) (lf 679987) (lf 679987))) (node (node (lf 139277) (lf 1053928081825431563) (lf 139277) (lf 139277)) (node (lf 11215908654132681342992) (lf 126450683002904) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 8043681241621995257920) (lf 1728595) (lf 1728595)) (node (lf 1153061708849987774) (lf 8191020978444014092300) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 86871553228934) (lf 954863185621057590) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 900805693824106524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034775) (lf 981901273039814740) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 7453250300183650320406) (lf 3211559) (lf 3211559))) (node (node (lf 6510092317) (lf 9060483158) (lf 6510092317) (lf 6510092317)) (node (lf 4362592305) (lf 7822320301741961707564) (lf 4362592305) (lf 4362592305)) (node (lf 135805189808295) (lf 9372063010803357253738) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391835) (lf 891813892698193962) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1106053) (lf 3391851) (lf 1071965575314260038) (lf 1106053)) (node (lf 11476983971) (lf 1117012563415990362) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 1116987273641639980) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 5534653800828964536328) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 6442647563) (lf 1663115) (lf 1663115)) (node (lf 15772000427) (lf 819754091852234776) (lf 15772000427) (lf 15772000427)) (node (lf 12175256455500754599946) (lf 8634112153373526245428) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 8191120055436793167880) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 981879282806915083) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 6641602571436743295004) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 8412697187890150195264) (lf 14295916741) (lf 14295916741)) (node (lf 3547567) (lf 765688909446594572) (lf 3547567) (lf 3547567))) (node (node (lf 14698143899) (lf 105562176667712) (lf 14698143899) (lf 14698143899)) (node (lf 12819259563) (lf 8634058096983858167836) (lf 12819259563) (lf 12819259563)) (node (lf 6913040483) (lf 1026940568519524438) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 828753601236353050) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3449251) (lf 909834882237677636) (lf 1089541)) (node (lf 125906229436579) (lf 139646433230859) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 8634112148975479734316) (lf 125907571876035) (lf 125907571876035)) (node (lf 13503516619794991923246) (lf 8191020976244990836744) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 139275) (lf 774704907143184412) (lf 139275) (lf 139275)) (node (lf 846773498580123812) (lf 1035927976698888216) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14765605060) (lf 9150485880549023481910) (lf 14765605060) (lf 14765605060)) (node (lf 206716307161192) (lf 7453367386077380771848) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801187861) (lf 954862086109429812) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 7822230220953321111580) (lf 103916265447573) (lf 103916265447573)) (node (lf 2031828) (lf 9150639008433912496192) (lf 2031828) (lf 2031828)) (node (lf 3244303) (lf 828747003763834900) (lf 3244303) (lf 3244303))) (node (node (lf 990895282651873420) (lf 954873081225707592) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 7379508371979579588652) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1026940568519573594) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 891797393983979546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074117765) (lf 100064618266635) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 1117021359777448042) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687883331) (lf 864790090944610356) (lf 56630687883331) (lf 56630687883331)) (node (lf 9372022478413690945710) (lf 6051225685288554807304) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302667) (lf 981870486713761799) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 1026930672914726936) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1053942375477149750) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640382) (lf 5534689831825006821388) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087519248516) (lf 1035926879670681652) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101717107957927) (lf 7379562406379015110684) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867210) (lf 9150566955237920948296) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 6125012669280108625942) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 116554675683339) (lf 14966579355) (lf 14966579355)) (node (lf 17114341567) (lf 8633895976193365557292) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 1144040757645852768) (lf 61029808365639) (lf 61029808365639)) (node (lf 3260753) (lf 891813892429758502) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9739988966106397196292) (lf 100064618266648) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 1035913683047514136) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 1026919677798563892) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007251) (lf 7453223270889304653832) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 1116978478823964700) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 1035947767908483096) (lf 11879702701) (lf 11879702701)) (node (lf 5839151171) (lf 9150485886046581620800) (lf 5839151171) (lf 5839151171)) (node (lf 17249067201) (lf 6125012663782550487052) (lf 17249067201) (lf 17249067201))) (node (node (lf 1677910037) (lf 981884783385329718) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651826838) (lf 9371846795140289593372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 981901273442500692) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 101165136740374) (lf 3326247) (lf 3326247))) (node (node (lf 6510092305) (lf 126452897726550) (lf 6510092305) (lf 6510092305)) (node (lf 106115691389105) (lf 8412616112101741101100) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 1103473177297993736) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244383) (lf 891813893100847152) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 891809490222497840) (lf 155653)) (node (lf 1335331) (lf 136348770959446) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 8043735273822407524396) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755017) (lf 1103486371706159116) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13490004101) (lf 109960223064088) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275492) (lf 819749693805658136) (lf 101166882275492) (lf 101166882275492)) (node (lf 57729796874309) (lf 8634058110177997701172) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 810742494416699403) (lf 9731940489) (lf 9731940489)) (node (lf 1450157) (lf 128649974775832) (lf 1450157) (lf 1450157)) (node (lf 14295916691) (lf 8412670166292385923136) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 7453178237092054122508) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 1035927976698888203) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 9150539909450900865052) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 1053958868151566420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7305793441184017317910) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1138823) (lf 3309935) (lf 122058139566174) (lf 1138823)) (node (lf 8338730055520019054755) (lf 125353654517856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 8634058105779951190060) (lf 15235375299) (lf 15235375299)) (node (lf 130857655943338) (lf 6493884492663606050824) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9887652990688889487364) (lf 126452897726488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131685) (lf 98962489376792) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698537163) (lf 7822284278442500816950) (lf 14698537163) (lf 14698537163)) (node (lf 7986798679) (lf 882806691161735176) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1035922481624170540) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 774704903586414620) (lf 1499315) (lf 1499315)) (node (lf 52232641470535) (lf 1026926274868412480) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 5682272796012252938260) (lf 3260681) (lf 3260681))) (node (node (lf 1946378253) (lf 105562176749632) (lf 1946378253) (lf 1946378253)) (node (lf 104466222563482) (lf 1116978477548699676) (lf 104466222563482) (lf 104466222563482)) (node (lf 7181459523) (lf 128649974775894) (lf 7181459523) (lf 7181459523)) (node (lf 3277119) (lf 828755800259641370) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 909835983359918150) (lf 1409392645)) (node (lf 15369412773) (lf 1117018061242564708) (lf 15369412773) (lf 15369412773)) (node (lf 15369576645) (lf 9372062976718496792620) (lf 15369576645) (lf 15369576645)) (node (lf 17114718443) (lf 6272568599774962565128) (lf 17114718443) (lf 17114718443))) (node (node (lf 385035) (lf 819740903416971292) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 105558888153112) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 17249018041) (lf 891787498379329544) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108525670547) (lf 98965375336500) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 9150395794262824747036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 50033349713947) (lf 8634031099575349706824) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 828753600833699860) (lf 3227925) (lf 3227925))) (node (node (lf 253975) (lf 1026930675532202056) (lf 253975) (lf 253975)) (node (lf 35738356211743) (lf 8412526040109193527340) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778560549) (lf 8634103167064992415834) (lf 6778560549) (lf 6778560549)) (node (lf 3293511) (lf 1071941381092147226) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 125353386082315) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 1144050654123114616) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 9371810779537410097204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17181819056) (lf 7231817306008113594376) (lf 17181819056) (lf 17181819056))) (node (node (lf 1695879) (lf 85768349646859) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 116554675683352) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 9371972910223507357750) (lf 16040845519) (lf 16040845519)) (node (lf 141304358756543) (lf 6493920523659648335884) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 47832447000599) (lf 1116991672963498036) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 8412580074508629049372) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853205) (lf 8634103157169387765832) (lf 14832853205) (lf 14832853205)) (node (lf 3391773) (lf 8191048005539336503318) (lf 3391773) (lf 3391773))) (node (node (lf 6509813789) (lf 1035944469373550603) (lf 6509813789) (lf 6509813789)) (node (lf 17114325175) (lf 864785692227010604) (lf 17114325175) (lf 17114325175)) (node (lf 108203214755541699262988326) (lf 9150621013826612281444) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490133) (lf 1071957877524906022) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3506533) (lf 999903583229689918) (lf 155659)) (node (lf 2886000675) (lf 119855827910746) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 8634031084182186917932) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843598311496) (lf 1103473178103300116) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 106507) (lf 116557561364504) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 94563771711512) (lf 101166882259080) (lf 101166882259080)) (node (lf 13490512069) (lf 1053941275965521972) (lf 13490512069) (lf 13490512069)) (node (lf 2040053) (lf 747672310303211528) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 864785690750451723) (lf 1204243) (lf 1204243)) (node (lf 1581233) (lf 1053967664244621336) (lf 1581233) (lf 1581233)) (node (lf 46734814781461) (lf 9371900858127027437632) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 6272631652368769122316) (lf 3252619) (lf 3252619))) (node (node (lf 10404368998033136959498) (lf 1116992772475125814) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622837) (lf 1026906483659030556) (lf 16711622837) (lf 16711622837)) (node (lf 139652943790238) (lf 9150611997831264501844) (lf 139652943790238) (lf 139652943790238)) (node (lf 3309873) (lf 891795196571336726) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1204363) (lf 3391859) (lf 8191246185913173721150) (lf 1204363)) (node (lf 55528894341157) (lf 128651921014880) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1035922479141093420) (lf 55531042054213) (lf 55531042054213)) (node (lf 876589) (lf 5534689829625983565832) (lf 876589) (lf 876589))) (node (node (lf 10537279629) (lf 136348502523928) (lf 10537279629) (lf 10537279629)) (node (lf 3288703013) (lf 1116991671687872536) (lf 3288703013) (lf 3288703013)) (node (lf 15772377291) (lf 8633941017687197483062) (lf 15772377291) (lf 15772377291)) (node (lf 16712130791) (lf 999900281473581064) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 1144008872412823596) (lf 1220629) (lf 1220629)) (node (lf 1466515) (lf 8486276978811053899804) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672326) (lf 1144019866924875840) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 828744804740546580) (lf 3195149) (lf 3195149))) (node (node (lf 86322065875085) (lf 1035933474257109003) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581245) (lf 9371972895929856196636) (lf 1581245) (lf 1581245)) (node (lf 15369789603) (lf 1053967664244621398) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 7453277323980437848090) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 999907975907491910) (lf 4630683653)) (node (lf 125906229436549) (lf 1053968765970890854) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 819754094670823476) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911055) (lf 7231799291609604079624) (lf 16040911055) (lf 16040911055))) (node (node (lf 647215) (lf 900805696441352220) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 1035933474257109016) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 1053942375477067830) (lf 7449747535) (lf 7449747535)) (node (lf 2105533) (lf 909801896888844296) (lf 2105533) (lf 2105533))) (node (node (lf 117110136348821) (lf 98965106982964) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 7822239228152575868956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1035937872303800392) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 101165002522644) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 1117002668079775816) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672815) (lf 9371756731943835041836) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099004218327990436) (lf 9371999951612480929882) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3244363) (lf 891813892295540772) (lf 3244363) (lf 3244363)))) (node (node (node (lf 581639) (lf 85771235328024) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 864776894657298456) (lf 127005875364007) (lf 127005875364007)) (node (lf 927851487757353094) (lf 9150485879449511854132) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 974899) (lf 8191047997842755108872) (lf 974899) (lf 974899))) (node (node (lf 7600842271574581133446) (lf 1035913683047514123) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 119852807929880) (lf 16040583343) (lf 16040583343)) (node (lf 1513254010252492816) (lf 9371999931821271629878) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140203773386943) (lf 7305577262904345001996) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517438318590189256710) (lf 864791193341919286) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322663) (lf 9371810766343270563868) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 9150639012831959007304) (lf 14832803997) (lf 14832803997)) (node (lf 3277089) (lf 7231871356900223533078) (lf 3277089) (lf 3277089))) (node (node (lf 4362313753) (lf 1144030862645379156) (lf 4362313753) (lf 4362313753)) (node (lf 140200551833759) (lf 8486367059599694495788) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805726941383) (lf 9372063007504822370404) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 999890383050244134) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548883) (lf 3228009) (lf 108863999836230) (lf 548883)) (node (lf 11476967587) (lf 1035947770123173978) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 94564443144236) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 134702523793446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 119855827861528) (lf 1155211) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1053936877918584856) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514207752328) (lf 8634103146174271488052) (lf 110514207752328) (lf 110514207752328)) (node (lf 2023543) (lf 828755799051681800) (lf 2023543) (lf 2023543))) (node (node (lf 1812127763) (lf 94567060389932) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 1144040757645852696) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 1053947873035206720) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 900825487919087680) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819341467) (lf 981870487116922908) (lf 12819341467) (lf 12819341467)) (node (lf 6510338129) (lf 9371981933915436531796) (lf 6510338129) (lf 6510338129)) (node (lf 3506485) (lf 1071939182069088278) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1597587) (lf 3375481) (lf 891820483728162884) (lf 1597587)) (node (lf 15369281699) (lf 136347495694347) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565910847266820) (lf 8486529189186280128556) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 69826438291535) (lf 7010429355525432049672) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 11610988677) (lf 139646432641035) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 954863182198259736) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832722117) (lf 8043681236124437119030) (lf 14832722117) (lf 14832722117)) (node (lf 16577781943) (lf 7453340364479616499720) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 864790093561856052) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856916) (lf 6715425576528734748700) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711852233) (lf 9371972915721065496640) (lf 16711852233) (lf 16711852233)) (node (lf 3326221) (lf 675621314945531924) (lf 3326221) (lf 3326221))) (node (node (lf 846763051944411276) (lf 1116998268757737483) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 9371999917527620468764) (lf 12953559221) (lf 12953559221)) (node (lf 15772442819) (lf 1117019159478976598) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 8191210137324945391642) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 9059893259) (lf 122052770775120) (lf 11074084997)) (node (lf 56628540203047) (lf 1144040757645852683) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670170696942895236) (lf 7379562419573154644020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773485287) (lf 8191029983444245594120) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1302673) (lf 85770967367708) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 954873077803057176) (lf 4228243495) (lf 4228243495)) (node (lf 6375989319) (lf 9150566945342316298294) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 74773770665992) (lf 2089087) (lf 2089087))) (node (node (lf 954862087519248530) (lf 1026919677798285323) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437512780695877238806) (lf 8486322014807327686684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066955) (lf 981894676372734024) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424537) (lf 891794095449096212) (lf 3424537) (lf 3424537))) (node (node (lf 6375858207) (lf 981901276059746388) (lf 6375858207) (lf 6375858207)) (node (lf 12953575607) (lf 8043600165833586163756) (lf 12953575607) (lf 12953575607)) (node (lf 61029942616135) (lf 1117018059967332448) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 98965106622488) (lf 1630343) (lf 1630343)) (node (lf 11208532105) (lf 981870486713761816) (lf 11208532105) (lf 11208532105)) (node (lf 1035941177349128326) (lf 9371900851529957670964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1666396739890462770) (lf 6272631650169745866760) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473613) (lf 1053928084040663068) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 139646433148952) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 5839167571) (lf 8412616123096857378880) (lf 5839167571) (lf 5839167571)) (node (lf 1153061708313116862) (lf 666609717644263436) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 100065692762246) (lf 954863182198259723) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 8412616103305648078876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 116554675699796) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 792716004769005590) (lf 3227943) (lf 3227943))) (node (node (lf 4362280977) (lf 6443155467) (lf 4362280977) (lf 4362280977)) (node (lf 175926223028272) (lf 900814489246040108) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846534) (lf 1103458883646619656) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3440987) (lf 7453376411968333201450) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3441003) (lf 111063023091786) (lf 1138821)) (node (lf 12013854883) (lf 1117012562409111563) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1144008871808516140) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 5682227753418909384712) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 9328918552) (lf 1155085) (lf 1155085)) (node (lf 15772016811) (lf 864790088797028376) (lf 15772016811) (lf 15772016811)) (node (lf 12175328513094792527882) (lf 9150620987438333214772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 8781415865796572561416) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 94567060471852) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 6715389547731715719196) (lf 12282405043) (lf 12282405043)) (node (lf 14295916693) (lf 8486484164185122619456) (lf 14295916693) (lf 14295916693)) (node (lf 3383707) (lf 891813890684928012) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 105558888153099) (lf 14698111123) (lf 14698111123)) (node (lf 12819259547) (lf 9150566931048665137180) (lf 12819259547) (lf 12819259547)) (node (lf 7181475939) (lf 1053962166686400598) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 7231871359099246788634) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3473785) (lf 909834883848290372) (lf 872488965)) (node (lf 12148121765) (lf 1035953265466703883) (lf 12148121765) (lf 12148121765)) (node (lf 14295802051) (lf 9150620983040286703660) (lf 14295802051) (lf 14295802051)) (node (lf 13503584176538449985582) (lf 666607518621007880) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 253969) (lf 810733703893778460) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 1053942375476805656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13557596300) (lf 8043735279319965663286) (lf 13557596300) (lf 13557596300)) (node (lf 206716307161192) (lf 882780299124572168) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46732801122309) (lf 954862082686615563) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973625493) (lf 8043591149838238384156) (lf 101716973625493) (lf 101716973625493)) (node (lf 2031816) (lf 9371999937318829768768) (lf 2031816) (lf 2031816)) (node (lf 3260687) (lf 7231817312605183361044) (lf 3260687) (lf 3260687))) (node (node (lf 8117414155484147122316) (lf 109960223178824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 6778806309) (lf 1035947767908532314) (lf 6778806309) (lf 6778806309)) (node (lf 3162439) (lf 8191246166121964421146) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221601413) (lf 105562176487435) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 1144042957273284714) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687948871) (lf 8412580087702768582708) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248936113) (lf 6125012661583527231496) (lf 17248936113) (lf 17248936113))) (node (node (lf 1433739) (lf 981870489734168604) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 1035937872303685656) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1116992771199860790) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 5682263784414951669772) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 1053941277911760948) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7822284264148849655836) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253867162) (lf 1026930672914923592) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 6272586621870053474326) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 116557561462868) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 9150404810258172526636) (lf 106115691372703) (lf 106115691372703)) (node (lf 56631493189671) (lf 1117021358502264928) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 909828290939273254) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886702104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 1053928081825431576) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 1053941275965440052) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 8191093033839028895752) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 1144000076319801372) (lf 5435957257) (lf 5435957257)) (node (lf 1450159) (lf 1053962166686400536) (lf 1450159) (lf 1450159)) (node (lf 5839151123) (lf 9371846814931498893376) (lf 5839151123) (lf 5839151123)) (node (lf 2105593) (lf 6272586616372495335436) (lf 2105593) (lf 2105593))) (node (node (lf 13745439023113) (lf 100064618610742) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8043735265026314502172) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 8412697198885266473044) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 999900282413105174) (lf 3162411) (lf 3162411))) (node (node (lf 10625612833327407104016) (lf 126450683002891) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 869299194305118384) (lf 8486403088396713525292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720617126) (lf 1103486371437723656) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3318163) (lf 909828291610361904) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 909823888732012592) (lf 286725)) (node (lf 2617548835) (lf 139647037456470) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620096901296) (lf 954857685445673004) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 66527500738633) (lf 1103490769752735756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13490069641) (lf 109960491499544) (lf 13490069641) (lf 13490069641)) (node (lf 96768164659336) (lf 864785690750451736) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535120437257) (lf 9371927873127721943092) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 810742500255236140) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 136347495694360) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 8486457142587358347328) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 693631313797922828) (lf 3195139) (lf 3195139))) (node (node (lf 10404098780955983101962) (lf 1035927979182309430) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622839) (lf 9371900838335818137628) (lf 16711622839) (lf 16711622839)) (node (lf 105785658223678075989245982) (lf 1117009263874277460) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 8191237156723686408214) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3342703) (lf 130854232637544) (lf 1204359)) (node (lf 1351717) (lf 126452897726560) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9150566939844758159404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207784521898) (lf 7305541231908302716936) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9887652997286160605194) (lf 126450682494987) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 26941055131661) (lf 1026919677798285336) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 8043645207327418089526) (lf 15772278987) (lf 15772278987)) (node (lf 7986798647) (lf 891813890416492552) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1053936880133685292) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 8043555121041219354652) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 1035933474257371200) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 6051207677487115059220) (lf 3293449) (lf 3293449))) (node (node (lf 15944730714125) (lf 105559559241739) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222497946) (lf 1144000075715575836) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504023779) (lf 136347495694422) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7453250302382673575962) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3416479) (lf 999907975236288582) (lf 2483134469)) (node (lf 15369281669) (lf 1144039658738401380) (lf 15369281669) (lf 15369281669)) (node (lf 13490495621) (lf 7084369478396991160372) (lf 13490495621) (lf 13490495621)) (node (lf 16040943823) (lf 6493929528659879837704) (lf 16040943823) (lf 16040943823))) (node (node (lf 647179) (lf 864776899422322716) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 981890277923356696) (lf 3288719403) (lf 3288719403)) (node (lf 5436465227) (lf 100062001283126) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284664) (lf 8191246156226359771144) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136283283) (lf 981883683873701940) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 9371756723147742019612) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 9150539933640156676168) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 7453250299084138692628) (lf 3162391) (lf 3162391))) (node (node (lf 516127) (lf 1053952271081603079) (lf 516127) (lf 516127)) (node (lf 69823350956087) (lf 8486313016404165951532) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134550210374361710628) (lf 9150612001129799385178) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3342663) (lf 8781650062872800903194) (lf 3342663) (lf 3342663)))) (node (node (node (lf 73735) (lf 128651921014795) (lf 73735) (lf 73735)) (node (lf 15503581351) (lf 774704900767711256) (lf 15503581351) (lf 15503581351)) (node (lf 127007083520195) (lf 900818887292551220) (lf 127007083520195) (lf 127007083520195)) (node (lf 2097328) (lf 7305604282303086018568) (lf 2097328) (lf 2097328))) (node (node (lf 1433759) (lf 1026906486007955484) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 1026937269984591896) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998051014) (lf 9150620988537844842550) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140204310388959) (lf 828743704692031500) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832446984211) (lf 1144013270459334708) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015642841255) (lf 8486367050803601473564) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810651) (lf 9150611991234194735176) (lf 1810651) (lf 1810651)) (node (lf 3440925) (lf 8781343815899115896854) (lf 3440925) (lf 3440925))) (node (node (lf 4362330137) (lf 1053958870097805396) (lf 4362330137) (lf 4362330137)) (node (lf 17114325167) (lf 8043645201829859950636) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 9371981942711529554020) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 891803991053746214) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 286731) (lf 3359079) (lf 891820490707484740) (lf 286731)) (node (lf 3422871587) (lf 119853210615819) (lf 3422871587) (lf 3422871587)) (node (lf 5033746499) (lf 9150539918246993887276) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 1103486372243030036) (lf 1925227) (lf 1925227))) (node (node (lf 221195) (lf 9060401176) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 981879282806915096) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 1116991671688233012) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 8191102041038283653128) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 864785695783780396) (lf 1543675923) (lf 1543675923)) (node (lf 1450129) (lf 1117018059967332376) (lf 1450129) (lf 1450129)) (node (lf 186922681647172) (lf 981890277923536960) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260675) (lf 7010501415318493364236) (lf 3260675) (lf 3260675))) (node (node (lf 10671595675) (lf 1144014369970962486) (lf 10671595675) (lf 10671595675)) (node (lf 16711688377) (lf 1035913683047989276) (lf 16711688377) (lf 16711688377)) (node (lf 1144036915530023070) (lf 9371972926716181774420) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326257) (lf 8781541974282720559126) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1335435) (lf 3424627) (lf 909831585313407038) (lf 1335435)) (node (lf 55528894275589) (lf 128649974775819) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021381) (lf 1053936877919010860) (lf 55531042021381) (lf 55531042021381)) (node (lf 827437) (lf 5682263782215928414216) (lf 827437) (lf 827437))) (node (node (lf 11611021453) (lf 136347495104523) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 1144013269854748696) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314800843) (lf 9371810780636921724982) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 101164197412872) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029715) (lf 1144008871808172043) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 8633850931400998748188) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 8486529200181396406336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 7305586274501646270484) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186389) (lf 1035933476740448320) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548469) (lf 8634112140179386712092) (lf 1548469) (lf 1548469)) (node (lf 15772475619) (lf 1117018059967332438) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 855785094605422618) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 8781650087062056714310) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1117019159478976523) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 8412535051706494795828) (lf 15369674949) (lf 15369674949)) (node (lf 16040911023) (lf 7305586267904576503816) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590002182) (lf 954848891969896476) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1053947873035026456) (lf 3154468903) (lf 3154468903)) (node (lf 5302214727) (lf 1144014369366655030) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 8191264170624869285896) (lf 2007229) (lf 2007229))) (node (node (lf 117110136283269) (lf 98962489376779) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437260579116744491030) (lf 8043600157037493141532) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765570287405265141786) (lf 1053952271081717832) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293463) (lf 101165002719252) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 1144024265575612488) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893667069982) (lf 7084369473998944649260) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 134155788124324) (lf 9372063002007264231514) (lf 134155788124324) (lf 134155788124324)) (node (lf 3260747) (lf 891802891542118436) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122439) (lf 94567060045848) (lf 1122439) (lf 1122439)) (node (lf 8486322024707295297670) (lf 900805692213133336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 954862083492184116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811091) (lf 693629116385280008) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1035913685531148316) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 6443155480) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076880) (lf 7822320312737077985344) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1153061708850118878) (lf 7453151215494289850380) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 900805693153017884) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810589) (lf 9371999941716876279880) (lf 1810589) (lf 1810589)) (node (lf 3326241) (lf 7305658333195195957270) (lf 3326241) (lf 3326241))) (node (node (lf 6509797401) (lf 119855827861590) (lf 6509797401) (lf 6509797401)) (node (lf 9371810785588483047582) (lf 8633941012189639344172) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 135805726941351) (lf 9150639029324633423974) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 91266445082662) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548899) (lf 3309929) (lf 999907981276201030) (lf 548899)) (node (lf 12013838499) (lf 1035947767908483083) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 1026915279752052780) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 1103490773510832196) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1269899) (lf 119852807421963) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 1116987273641295896) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 9150611980239078457396) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 7305676339897124077576) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570224147) (lf 94567328825388) (lf 5570224147) (lf 5570224147)) (node (lf 3557187603) (lf 1117021358502264856) (lf 3557187603) (lf 3557187603)) (node (lf 186922681532436) (lf 1116998268757917760) (lf 186922681532436) (lf 186922681532436)) (node (lf 3449251) (lf 828755799320117260) (lf 3449251) (lf 3449251))) (node (node (lf 14698127515) (lf 954868683179196480) (lf 14698127515) (lf 14698127515)) (node (lf 12685041819) (lf 8412697168098940895260) (lf 12685041819) (lf 12685041819)) (node (lf 193520556818512) (lf 9150639019429028773972) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522869) (lf 7453223280784909303834) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597603) (lf 3408249) (lf 8191246189211708604484) (lf 1597603)) (node (lf 99517413499043) (lf 136348770959456) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490495683) (lf 9150611975841031946284) (lf 13490495683) (lf 13490495683)) (node (lf 69826438291503) (lf 7305577260705321746440) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11611119757) (lf 774704906874748956) (lf 11611119757) (lf 11611119757)) (node (lf 103915728511117) (lf 100062001020952) (lf 103915728511117) (lf 103915728511117)) (node (lf 13624713357) (lf 8412616117599299239990) (lf 13624713357) (lf 13624713357)) (node (lf 1144050661371723958) (lf 8191210127429340741640) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 46731190542357) (lf 864790093830291508) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 7084360458003596869660) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16644735176) (lf 9150620994035402981440) (lf 16644735176) (lf 16644735176)) (node (lf 3162383) (lf 6125012668180596998164) (lf 3162383) (lf 3162383))) (node (node (lf 990878240020267148) (lf 1116998270033264704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 6715425585324827770924) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 1117021358502264918) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 882790194729222170) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 85770966892555) (lf 1071978764487688286) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 1117021359509012586) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (node (lf 140203773485263) (lf 675614717875765256) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433745) (lf 85767678558219) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 109956934729752) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1026920777310273590) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 999873891047030792) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087049461892) (lf 1026919680415924276) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 8633895967397272535068) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066907) (lf 8412697192288196706376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162395) (lf 891794097059708948) (lf 3162395) (lf 3162395))) (node (node (lf 10671579287) (lf 981901273039798283) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 819749696624312364) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616103) (lf 1144039658134208608) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 855785095410728998) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 98959536357387) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 85768349646872) (lf 12416589991) (lf 12416589991)) (node (lf 1646665) (lf 981883680853770292) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 6493992579054663139336) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 119853210615832) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 6107603027) (lf 8486403099391829803072) (lf 6107603027) (lf 6107603027)) (node (lf 17249067257) (lf 8781316788803793485836) (lf 17249067257) (lf 17249067257))) (node (node (lf 100066162565254) (lf 100064618528822) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 8633977032190565351452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001999) (lf 1026937269984608340) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 882806692101259286) (lf 3260711) (lf 3260711))) (node (node (lf 6509764625) (lf 9328918614) (lf 6509764625) (lf 6509764625)) (node (lf 106115691421881) (lf 8043681230626878980140) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720846502) (lf 1103463281693196296) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490139) (lf 891806190077001770) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 122058139484240) (lf 1204357)) (node (lf 15235080355) (lf 1144034161180262490) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 981879283209945132) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 6051162634893771505672) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 24740957921293) (lf 125351036649479) (lf 24740957921293) (lf 24740957921293)) (node (lf 15771984035) (lf 954862082686615576) (lf 15771984035) (lf 15771984035)) (node (lf 12175328519692063694858) (lf 9371981916323250487348) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8523800679) (lf 7305703361494888349704) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 94564442800139) (lf 14161191059) (lf 14161191059)) (node (lf 1482931) (lf 7084324429206577840156) (lf 1482931) (lf 1482931)) (node (lf 14832803989) (lf 8634058116775067467840) (lf 14832803989) (lf 14832803989)) (node (lf 3178761) (lf 101164465651724) (lf 3178761) (lf 3178761))) (node (node (lf 8043492070650799079562) (lf 105562445103168) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819194011) (lf 1026906483659112476) (lf 12819194011) (lf 12819194011)) (node (lf 6778806307) (lf 1117012562409111638) (lf 6778806307) (lf 6778806307)) (node (lf 3522871) (lf 747682205907861530) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 999906875724660804) (lf 1409359877)) (node (lf 11611185285) (lf 1035953267949748324) (lf 11611185285) (lf 11611185285)) (node (lf 15369543875) (lf 9371981911925203976236) (lf 15369543875) (lf 15369543875)) (node (lf 13503584176538181550126) (lf 5682272789415183171592) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 385041) (lf 810733698323546123) (lf 385041) (lf 385041)) (node (lf 846773498580123788) (lf 1144014369366392856) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14765605004) (lf 954863183003811894) (lf 14765605004) (lf 14765605004)) (node (lf 25233924214) (lf 8191237149027105013768) (lf 25233924214) (lf 25233924214))) (node (node (lf 83417800140907063963435012) (lf 954862086377865268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424759972) (lf 810733701276532764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16644735176) (lf 954873077937373256) (lf 16644735176) (lf 16644735176)) (node (lf 3293455) (lf 7305604288900155785236) (lf 3293455) (lf 3293455))) (node (node (lf 990895282651824268) (lf 109960491614280) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12684992669) (lf 810742496698466348) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1053962166686449754) (lf 7047258181) (lf 7047258181)) (node (lf 3211591) (lf 891797395594592282) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074183301) (lf 116557292929035) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1144042956669141003) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 8486367063997741006900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2097390) (lf 6272586614173472079880) (lf 2097390) (lf 2097390))) (node (node (lf 1695883) (lf 981870486713761803) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 1053952271081603096) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1144014369366736950) (lf 16040714443) (lf 16040714443)) (node (lf 141304358953183) (lf 6051198665889813790732) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 47830433718291) (lf 1053941278180196404) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091735) (lf 864776896133988380) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253801626) (lf 1053952271081799752) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 7010456384819777716246) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 1026937272333533268) (lf 14966579351) (lf 14966579351)) (node (lf 140200686117047) (lf 9371765739143089799212) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029808136231) (lf 1144042956669141088) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 101166210482214) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9740205138888510980100) (lf 105562176487448) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 1116978477548142616) (lf 11879620745) (lf 11879620745)) (node (lf 57729796874311) (lf 1144013269855027252) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023651) (lf 8781388844198808289288) (lf 2023651) (lf 2023651))) (node (node (lf 401425) (lf 1144000075715018763) (lf 401425) (lf 401425)) (node (lf 12953460911) (lf 1144034160575987736) (lf 12953460911) (lf 12953460911)) (node (lf 6107586627) (lf 954868679890862144) (lf 6107586627) (lf 6107586627)) (node (lf 17249018049) (lf 828747003226963980) (lf 17249018049) (lf 17249018049))) (node (node (lf 1677910025) (lf 100062001020939) (lf 1677910025) (lf 1677910025)) (node (lf 12416639157) (lf 954848889352650780) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451415) (lf 8634058127770183745620) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 101165136936982) (lf 3195179) (lf 3195179))) (node (node (lf 10625756948515482959888) (lf 126453166162006) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 9445602264933595545776) (lf 8633977040986658373676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870067985174806694) (lf 1103463281961631756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 101166881570864) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p33619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45760e6806b069a45728d7c7d509dd46b633f862688eb01d423a51ab87620e9a3d3c6f90de910163fe87a687fb101436683fc982715e460947d38f561f4a8d4c43709751d5e4218756a1f743ec12f51a7821e05ec0b5512588fe449289cd1390529469615287868e7b0b9c32d425980d60962067c73d019d1dc63b880a4a3470fcc0fe51a1861e464a86cc7bd0e3d1cde06790d90e6d467e17e80eca33b1d643df519ba11617fa8c0c40f230136766e68dbf0af2367288ad115019d43e616790f88f9721143e5519981320b6c076519780ce033c39b88430e3e01fc0039176a32b0c2c0765117819e445c0b644b3813612ca8c9c07305ba03b28c8c48709d52d6e1f98b5aa31f0d343bc473f819e1cfc3fe88250c7d1e063918780a31b03ec267917aa313131c033840f2311462e0339189890211823a0c741019d0f4e36b83d2a30f033c39b88430e3e01fa8c2c5210a7d460e033817f02d9460630a84a0a2ff1654839517d8e461f628bdc4830e1b019c38651798e6e033a8bbd0fb04b120b6423882d0ce943de07d90f6a0f7017c83d517380ce45ca8bac0f90107019c0415173808201ea8b8c17f01f20b243bc516f80ce43d288dc3f305ed441e2ca84f08ef3019c88d87fd0ef2095c0098007220d446e03387270e9e446a88ad11504b91e9641187a48eef006406787770e0d1e163fe8784a2db0b8432d516b80e2077c0b95169839a023c8b447b990661ee23e3c7ab0f8d45a61e781870f4e1ff43af47718ee2033a39cc739019d44260679109030d41ce06784f120e61cda8b3c2e10cbd459621d9070a2c744dc0fe516180ce03c4050807d22bf1c8c397515d822a05aa8adc4f90ae615228acc5731bad0a460488290a24f1f743d587348e671e143fe8732856b025408382b5224d455e27b90ee8e331c643f251558d2e1af28a9c84d0fe7211c3f94839907620e28a8c73f019d453e3f7880710a11f8642387e0a29b05ec19a514b85ce19828a4d0df0665451e35085790db9100e1868402a28b1e5c3d99143908241821ffc30d07fd4506199913f8f2e1ecc42086bea27b18bc69848499096212487047438e862114390513b89ca163a38ac1050e2943ce06a80db21e544e606787770efd1df6421877c8eeb20cc3ba51378ed61c8e4198722a25701ac895513580d2033c88b816ea267105c2615131866644be86f86bca25b1dfc88c82f4a25700fc03d512981fe1e1a396c8450e59449e02d80b8a23f21143bf5115a22a1dd2888c06b223d1f060e181a5019e028c3b8c73710861caa38ac09500a202e2388c7c7019e1c543a047058ee21de438287110e3e1f14888473b8e76033a386c0cf0e6e1cec382870d0e3e1f04888d11100fd449606784610e76448e41987c0a2431de43fe87c4a23f083412c511d881e14a42324787819e1cdc382878705e9446e03d800502d544664228788a227444c067474b90661d2a88bc74b222b20cc39d51138e7a420c0b5478d8e221e32888c00908c11d1e42187468e1301a4384510f80d2010407c817f21eb01ec06790f50e3d1d76411875ca207440c3b8510d839605aa885c8430ee11d6642287588f7b210c3de51098eb21dde42287388e13045406787370e721cec38287090e1a1da43ac874b03fe06242b9816c82e304640b8474d8e9a208c3bb510782d601ec882c7472207210c38f5101908a1d0a87fc30d080d41f604d907ca1fb1c443bc481b908e206a87dc779019e1c4439f50f9841a095a87bc2f3019e1e1c87ac8430e6d43ce02c80b8a1e314840ab5089a0d21aea836c24521111e7e34b906c8e371be432586f0843f1c6c3cf421d843a087c34550ef8a2243b63f286bf0e331c6441f50eb8d2e438438ec71d109143a618690e78e02199a872c0ad0985438e34c86050d75438634b86dca1bf20dc3c9c8470f25437641b86bea1a71a4c869471790721c5c3d783f48fd31fa438ec71d106a1afa86dc2ef07e9436638287d509d9435e27a8510a1ab1a9422c852ca1a70c741a050d1825a0cd2867c68d0dfa1b1a866c6730669432e34b86bea193085c01c50c78fc61442862c4f70a91430e35186dc8f33212c3cc50c19092212c3c850bf862a0cd285ec5670da542ee0b28352905f20bc33a50b98ece1f8e41d87e28fe31fc44258762a16f04a4093868aa16b1f7c859c84b0fe142c63f8884b106942be38b879d06a542b633a87f5107620ba855c7df2153212c3f450a7874a0e9c19582a085ff0c4417f80ec8b7300cc01a85b8a14b088c17382a0a1471aa4850c1650a5d427e1dc86d2a13b0b8c150509b8ad6113c25d50998ace12b425d50978b2e20e441d88028b931a3c2e450958dee1b1a849c6a3078e0d42848c4f50a1d423e1d283a90132085417282a0a11b0f6c1d2508b8136136c20e84b2a1131a4c1c483b5067d421e1d883a88f43210c3d0446d80ea11b2842c7c32107208c3a65081875e0c7c19f421981be039401c4217842e0864345507f80ea136c236507d89ba12ca83dc33d02a141e632f866705c241de27280eca0eb131c277507390861f522c6c693048a173a2c4c58d01d21622838c24d047600e2837c56f0da5202e423880aa0db1af4835c6db20d320d4833c84b1091419634d86bea0c704a40cf50618d3a1afa82fc5030a0a00e282ec66d0665416e10d82e304dd41662b984f90a8d) (ReplayFast.packedGroup 6 0x49de37e86d2a4eb0c7c1d452738afe153a938c5010a4549be05b81bea4db1c041868660a4d70c541e38352a4d308d401c5267889e1732928d2511451499614d9086a4c716a4310526187820e9292fc567095a156a92ec5a90892172292cc3130669494633c8a5524a2496292dc5ad0071496633c8a550d2e1afc41a90670db218c432f88a70e0207e44d652578d9a197a2a5c5750a9549560478093244a494e27b90c7a18e1fd2928c57913f948fe2b4923ea1ff1c0487f524f888a130a926c7010da519e637c8678a497052c29152498b5a16ac01c52478a2204b40df52458a02156a921c68f0da519e633c8a28a32b0bec8ca524187621b4a91fc1970ab948f632980eca47727942ae523987661b4a91bc14d0685292e41c9060947b04ec0d549e5872a1b4a33cc679124615bc476492383de229a33cc9e50cf228f434786d30762248c3168a4b0b52191431183930de119e6315862f1496248c32283b105361b4c33c8622a46b0a6c31152338b52172a918d0b3244948be14d83a2a45b085415049e593fa1aac52786b3130a19dc04989e5135a418441b87f320b2285c91786d30ad248b2917c3b3245b07cc47649e593fa1aac52786950cee1a0c04789e5142e48ae8ad9229a44e1fd24f2c9fd075a423436981970aca23b44f284f50d7e20dc3f08511026e229a913c8390d7d489627b854ca44701ac3e2912321fa1cec00782589f6b024c26988069f03159c2b04f65882a12342364f5f9ebe072c7c04f5f9eca3d7c0e98fb49ecb07440e681d51ec93e060e781cd1f0148862078483243f118486cd0d900fd48760348529105e42140b7521b808603ec244807ea43316bc310440585960fcc8a88405079d485e86c807ca42b03e40798e288aaf155c83142178d16085c01c85ab049d458e1f981c722c5484e0e8834d02d5484638f807ea25716dc895520f806a047408f8475241b179c2f6868aa41715b436951dd839e4772904c421083e1a2a884c09105a24422903c3bd067d44e604882d1227148168818258a2bb0d348ae874d04ad480e88a8258a403055c2b681ba856f0adc0d88714a3ff194437751fd89ee151a8fdc20722e6440c12b51f9863a0cfa8fbc491011147d62708474a3e7132c40351f1807a121c03e915fa2be028a8f7c65d0da547b62d485c8a3d7191431251e387de0ecc8f151e98a8206320c3c115030d479e2b586d2a3cb0fbc8f1c32507510f661ec80eca0ef078483b51e18816117a8efc64701d9477626a9106a3b70dbc1b4868aa3b30b242eb863aa0ef0bb483b51d789c211ca8eac5a90c4d474e89b81fea3a3138423651cf86661e4c3d683f48e1f05b4841870e85730ae436951cd8d9a199a8e5c52902dd47263ac8186a38f189c2d485b7049d471620a8474a387174423a51c18dda164a8dfc217049d46f6391807ea3771c4c3c851af900e46ba8dcc5d9234f102c230519183ba05c28c6c2ed2317138c07651838eea1f628c0c6ed05da0fba8bcc03302460d0412751778fde19d28b8c723010545860d087148833106c20c868aa25b073c403510d80f644148865121899a13b288ec2ed0dc60fba149c2c7054a08248968292a23720142cb437b82fe44321b9c3730d060dea88ad12108c1443e1a3820d21f21dcc88f82948e13073c3844771811a1dc2883c06b22ed212e03591148f8303cc3e0484781264632382c06d0e0921160e2910e908703f48c8483b8996441a419c2cb223520c60499180905f134488e482b811a4582414c1c5234d209e0e29182904b07148b848238992462a03fc06700fd01ee033807a8103019c040407d80ce01f20c3c08f030d095e0358256814b0234052429381220a4a0c4c08f03110636047818c88c301b423040a1811a028224ec0930939117e036845e88cb01b4232446380da118a0c5c08f0315096e035825a84bf01ac12f425d80d609720b7c06902dd05b6034816c82d701a40b5449b8126126a24fc093093d028e04680a2814f0234053429581220a52250c0930941207e41d882e902320ec40847ed90761fb23cec83b0f391d5641d87548ecb211c3b2470b90661c2a40ac83310291d164198744900f210c8bc470390861c0a3e4c843103d1ece42187c88f631ecc3d847978f661e5a402c80710091fde40387f68fdf201c3f747e5900e1f92409c82910251c4e4258712901f212c40747ab8f56209a40cc7ab10311ffe3d587fe8fbb1eac3ee47bb8f561eea3fec7fd1049205e3fe88168edb208c3b64707908a1c1a3dbc8450f6d19d641886748e2720ac33a40198e260062387c70f00311c2e38580188e0f1c1c00c47038e0600628b1c0f900ce458a87cc06b21f1443608a8069221946d60e191b4a14b0264852509d8132427284ac68d2129172e34785ca86871a4c1a1426f80e609ba150c099054111be03a846e82ef01c40bb417980e205e2044c06f011102e604a80b882eb01c40ba417380e205ca2e7c68f0b9d173634785cc8a471a4429143418d260d021a2c69306890cfe349833e8d8f1a343635063812e418a0cfc097033d11c603a847088e701d423950818d26420283fc41d20fd416e039905aa36f1dac0fe5163a2c601ea0b8c07102e146d604781110346061a895c5b5007106de07d912a836b06dc36881b4a3670eec15d51b1834a068c777511982460eaa3bfd1190efd)) (q (ReplayFast.packedGroup 6 0x26ac2b688090b2d38d61df90b890130c5407280e100e601bc40088090f261ec419a8333025a089c14382ef07ea0f04379858b076638d24d5c875062a009c00d81571112165c400879306660ecc4d58895269715a471ac197037126ae11387e109ee143c2e284292695059e0b3933b070e1aac977838d00ea01cc0378027003621544d581f9129a4d449a98157268a4d7c71a813926b238ec37685fca6a71aac03a807100de14d44f989c102ca393c22c8743144d4d46039807100de390c0b289f293571aac99d92ef070e21540b3838d00e601bc013801b126a4d744d5935302ae4d149af9350a6a701d4038806f0a6a266c4c8816526a54d7e03a806f004e006c0ab9345027238dc2ec8e3ca6bb1aac3a14e3580e201bc013801b02ae4d1409c8e2d069a38d242ac97d100707e44b543c38f260cd20f5c22705de0a1a0b3d35d004e006c99d838d02ce055c35592ef070e4d140f5874326b107ae07c806526be226442a887f10f621d4447808303d60c5435384f50e3e165c40088030f261f843ce87ed066a0ccc287852d007e04cc205845d25560f0c403535f80ea01cc038817f03023ca479785d91e694d760b384770a714d6e1d981be82cf1aac99d92ef070e14d40b35359944e4d5e45281f913554d0e4f9903183f2266a3a1c07500e6192c2fe41678e86059c7f7c9c1110a3e460fc89908e8701d4039807120aa3fbc8248f9102fe21ec9a1834d0bfa1bb481841678a1601d4038848309123e2481a80f902fe148444c887f10f6223c7aa81f302ce00fc0a0874300f54d562418f90a6a711647275351827238c29a7c3af0da541be1de906e919f22f4467534d8ad21b4a9a5c5cf11414d26039807107ca4d1e192837ca68b22244ec81f9132d42ae29790ab0a1d4d0e452888508b2223a9a0c07300e20c741bc43c387860d4299fc07500e64cf62d385faa6771aac84a533980e601c41ef8372a66f13d499a90ab21454cd609c90d6a667185414a53318e4a1f0c240845f001201f2997c2c9220d1c163828258a65b1a143448224a6570a84994c325264f0ec41d2532583ae05ca991c20726430b5c12c531f89d64c768de87d8a63701440828088a6331ee43e6531789c611ba8ffc6f923fd4c5606c80d70dda196a989c76903f94c4608881a703114c3e35986f0a61b0ecc837530b8a8606321e9c1d505b20f4a399c2c70e654c2603481d322a14c1e212868aa60b0b3c12f5303824a05e2980c05f0b994bfe3f187aea5fb05cc1be52fb875a0e9293ec3ad24f94be697c92fb14f204e45c052fb826a04ec57352f9954e2d0409b8c70919f21a4444813b10e922f697c88bd0272233a97cc137026a24ea97bcabb0c022ae297ac3ad0da54bce32586b10ddd4bc634c86baa59b19ac33692cca58b1acc1ef92c4a5df0e3c97052ed8b4e1722975c323028e0d0a974c5750a8d11361df80b7057d10ee21d844d00714b9e7428fd908fa3f6a3b8c03d0ee14816902807ea5cb1f7c854852ea35b026c04c91ac941718b4495471b8d621c6a4fbc62f1489257e4af88ba93e327c44fb857514154b8e0b28f7ca5c31bfc36352df8cea1f9428752d78ada0ee496b52dd8ade12fa4afc09b0132257a96dc30d0ccd4b6612285ca9e773cec0d28ee6a5af1a44926513fa27e0cd296ac24105794b4e18a8135066945168a283348e7f134c39f4f399e72069479c80950132068c77152d189ee1442963c09b012e1594963493fa5a224fc43c813b111924fe09b8135127d4b4643688c10272234a792cf25034a3b6a85dc6a921754b3e27b8139259b1444965c33525931e5c3f35201812a00b400e8097240206d2963c5010ac14b1637d86f286030edc1804f39812a026404b8efd03523ce2961c305057d4886267922092bf18b447a91d50c5e23aa180c09501320c02483c9070c5a257a960c09b013247aa180c301057d4afe34e92bea15f42bc42752bf86a64af635f821f10814aee2ba8548a573207c4274a29876e28a295bc6450cc94ad6882816aa5670884111868aa5631b34364832b255f1a2c11183a8a55b02441639150a55701ac1038702a553045488b52a78126134440352a585aa075439d52a38d3e1b6a950c4e308e54a7e02a80889093212441a5217a52603b404b83a8a1b3485c22f4f8f9f1a3e3c2eb8f6e86af132424090d908c50d3e1a7866d06ad0a4e30a8292a53b150c24d4733854e02843998290a53717c413752998eba1cc405141878396061a94bd17d09d94a5630a863ca527026417280eca523043c08a8edca51f1c1c3904e599cb21854728511780d2445a3c0c78105214a361068290a517018c01c528984120aa414852878b624a1635a868a860f0c1c1db877f815e0afa179c2c705e61dfc148528389ae1754230528183ae04840bc527b89b649ea93ec3d524a30c941d150b98ade49ba52ac4f5228e1444527c7e3109d28a61808406942f08f419f49fd8dfe1b4a0adc69722ad05560ad801f02a926b62d48985888a1722491c4f5035642e428848ed8782451a33cc67911da248c51448a78b9210a42874679a4fa285c9288a4f0cf229540478093250226b41dc86ff145215d42a587f50fee1fb442889fd114e13e48a390a3078226141c28400a50328a40fc88a6a4ff0b941f7527d876615a49288a4f24ef1a3493b527b883a11ba93cc0b70585) (ReplayFast.packedGroup 6 0x1df41cf928d1fed3c8e1c5807500e2122c7c6838b091601d40398feb035e06841c5848b1f7e06a403a8fd11e453fd62b384be9fa30384013819f071606bc069801b01723fd415a82b10916121c03a9029206e12dc8008fd11ff2024c83750378916121c8c2502980ea132c2639001096e156481b500180ea41127fac1c50916060407c80751fe240047fa91d3098e4112800cff101c2009c0cf848700ea12dc2ac90370b2a132c43191d29feb02440498ff5073e463c8144ff180ea0b2416a82cf20020e7c7f851d3838a060407c803f00ca43d27dfc1a300ea3efa837c2cf108940d60e290348fd31a6c3f4852c9eb316549544f57835203cc051438b871606ba75ec5c91c2f1a14291438b80de01d40388e4f08ee14f40b38ec502f6165444c41af871606bc362c07500de1b1475c8ec5090a3b22362c33b1d8211e476a433b88fe3af20d7c4771c2e12247ac838b255201d49b880751eae15c403a8071004e006c9c58f8d02fe226429e86c520de147428f86d3111e0cec2b98151112a06bc2ae5039869a209281ac17f23a601ea7c2c2ab01493d4681a848b2071385e03a838b1eb2403c7a880711f0a05fc03a90391c2e009c00d9381115a1b141c6906f02a2147c91c53818c0a181c45292ed1141461603a90389eb30e2c23e84810906410271cc34710950e2e23b838b230a38e27aace2d09063cd271cd3811eaa38e42418f589c7301bc71c53819eaa01bc240847f1c793d5603a806f270e4e047aa5387871611dc8c2d1850d8a4e1a9cbc7e70f2e0ce21c5c06f27320e2c9cb8eaa87174e64240838aa73301bc03a8ea7202a122c80c5397890640829cad0bf12ed4e4e1069106a7230b3c9445111859e4442424c84922a94e3e34e912f217d4e36015801b0d221a3c22a538b804e006c349869102ad4e260cb832507494d263599348a70f14848375385906e4e0e3c990bea70338dc2458f56841f08441078712a6ff16bc9beca2126f718ac5164ebd88f63af29bcc5a70b9541be013801b02ae054c349906e8f83023c3e0537785aa463a9bac793067117f6227853e8bf317f433f85f8a6e705fc7bb5371a6e2122423e9018a6e3403c2419012a6df11f48084ffb802211927f9cff3054e3fea9b6c1a903463c0a9b5c8e70c5623c29b4c71921214d9e37c86d2a6bf1be492153518d2e1b629a2c4ad0c414d0e05b84c2a5cb081c99752a982ce11dc29e47438d621d0a90fc40f093542ae0e592a89fdf072c3c34e2f92de38640d28e2e92df06a40d18e1c90ab1c0497a401980321f1c2324513a6c63a9a1c5c07500de3a9c23f8eae83d70e1c9a84167871607ac0bf838b02ce25bc0f5807500de21547f781810a6a12549a2842926861aa427a92e50a25425600b8007243d0e2e0b380e112de07ac072807500e201bc9af8e55071616447f79343212a14d424a9345085213d49b3807100de395c03a8e4f00e6390c2ec80e101ca39542c883470d5242ac29785fb0bfa1fbc2cc86ed0cea0d24725535f92de07ac42a8165268521560b3896f03d6009c00d8fef10aa14d49ae8157201b0e1c7f6416781c225bc0f5816701ca4d7c1c58591212a40349a1936102ca4d9e1c38854a6c301d4038806f1cae11fc727500d80ea01c4245848102fe3e320f5c1eb201a1b14333865f0c8a22ac182862d10dd07ae0f5900da6764d44070896f01c60fbc072887f0b2222cc43d83c720194d2e1d9934a92df0e3c4b786ff0d8e1ab41c588a526a601cc9b08fe09fdb01c40378feca6cb0ee490553638902121c80750578e3e1ef422f496f8dfe01d4037838512de14d424a8429071e1b1c34a86ad07164d4c82b90ab26c3176481250ab9306278c4fd84f502ca42aa1c2c6af070a4b824b7c6ff12de0e3c9b0535f80ea01bc9af904d09163b1a9b0c16700de1b1c1c5935326bf120423f8ed692df25bc9af807125de0e3c1c58f7ca6bf05944de535d8d5e0e049a051cf862a473a971c3c106f90e2e07280e10d5616420b3c0e501c2059c2c8838a9fdb1d34719807100de3cb60bd8e488e9b05fc0c08f2c8803097c3a6816e871710041c5935f26ba4d84362868d25c63fb428f86d2a6c301d4037802700364b8c7638ed71fda148419d8ebf02a211ec1dc8feea5c705fc1c792e2a6bb1004038935d02fe3df29afc38b0a714d760378eaca5c701d40388f931f16120c7f74fed80e201bc9ae438b8802059c29a8fed01c203942c8802700363ccc0ab838b07024b8a799c07100de3ccc9aece5502f638ea799c07102fe060479952e381c203942c8905701c601c4013801b07de2154971817f03024d7479952e380e201bc72a834d1d6d3fb620080e102ce03942c8935126b23fb407080e50b2201c44c192e313f54d761c68156a0af01cc038806f1d1e05fc7b85047a08e41342eb904ea08f17642ef90569fdb01d40399055208e17647f653598d5a433a9a9c075202d26ae88d86dc8803059c44c88b313564d4443d93590dfe10041e0935288030eb4200535990f622640b388b310fe0f1c9a9d0c32237446c428535180e601c435790b9864a0de24d5c16703d722cc36181ea90a70f1c861880987ea1ec442941eb80e601bc1c692ef070e21d443f887b062a0f1c35186dd109a214c3c987b1066607ac1fa41678d561bdc99d838d25de0e1c0b3889910fe21ec43a81f310d2))) (q (q (ReplayFast.packedGroup 6 0x4f3a9bec69b21dd26ee14c82971375463e03184c29aef111c2614cc996d234548c78d3c998304ec28887e70f2e07cc85f8cac939334ec0f98bb293771c0437c86fd094a026c2548567076227241e089bb0072485c9e883e326d618ac52e8d771b1a363c6c093d3198129769be8a5d173e335c4ef8dd494bb4e1452e8b8d27a62d4a52ec13b14aa144452e8cc8a70b2eac8c78daea6fb34d46eb81f317594dae8a28d851b32365c6bc93d3198545165008a47174637744ef8cda971f4e148304a47948e2e3c5c893d316ad2e3e09d8a550a22333452ec7e70f2e42fa523cbb3231e36da500cdf319da2ed44efc315027645124ddc3c100de01d40a08a010c56291c52e89bb13be125252ec62b028201d40378a5d171e493c4e04b8f80ea01cc9b586970bf61afc41b88350fc2419c28886db228e04ec3198b8ea6d7280c8c788f694bb4df44fc918f26d5291e03a806f139e493c5234a01945a29744f388f1231e28029e7c5670aba19ec1d886d30d124c9c14c82970a121a1438086f90dfa37d404d84a90ace0ec44e483c1094a18ac9e7801b01da0f8c9e88c891932325c63d8c4f27a7451c525884ea7a3114c12585cca79f026c01c806f00ea4efc49c924f888a12526facc8d168607cc63049c981a602bc6fa4771861241ca0bec9c902fa1dc46fbc5670952026c6fb93cf0282493c4e053cf853206742b38039279b114c2614df7853206743668567094a12a404d937d1bed4f2e3158a208ee3159c1d886d3053206741d8817d1392159c25284a90136130c9e593c50ee200e253bc139027629da9e5c68f26f905f64e489b102f94e362ec90889c2709042e64939828224e2708c2410b9d383e12085ca9c1b07bc5654e0b85ce198a702c62b162d26c614c819d0ace130c254809b1362111422980390e02050446681f3132126c62b384c30d9a1294254809b1c0a0a640ce8567098612a404d844700721c044d84e09a72e145a703c1411375277e04d8445088e00e44ef89e69c0b115400d806306064f12701cd051c0318ac6844dfd8c56353a534c1f914d137ee35586f29bf3046c0ac417d9392159c25284a901360a8c1d8819d07420e7c14c86d30cee1bcc0be8df7a78a37d601c882b89861dc6031830386060b0a0bec677003601c4039815906fa01d4039807100de019434784c3271a11dc9e5817d1bea1dc445e882b0276277e31589de905701cc038806f1056230c6fe8dfb069a37e23b8ce131c22383c7068df7099603dc0ea82d50ee137d64f388f114ba280409d85791c2505f67028df51bfe381c7048e0b1c02380c0ea817d01fa1354087852905aa445a9e5c68f277d2726252809b056612dc05789c9278a28b431585cf14414f266c0862b1b094f1e644862b19194f1614b819b01d931c6638862b18e5272615985cf056227229e1d0cd0a212726333809b0e020a5c0cd80ed1363272431589b0939326a40f988e6936326c40f988f0938705044e4862b1385314e34b869d18a54f063158c5ca77f254c315895ca63f03f498f5109839a442289cc1cd227145e608c9178a66303f4998473381ea1cca952c06b25490d5e07e8356a43b074c90e515d85aa4572907c4e3241d4e0634393809f0b011c7c2433b89060cea985c1cf26154ef607b80a2a4e713e493951f181ee47c29ddc2d1052120ee080883a906703fc4194831899e20c2417c06d105d20ae01e882aa75b15a49d653a18aca4e82837c4c720dd40de0ed9036a773076c7df5001820e40027abc0451ead4d0e2b7934294531c04514532582424c9294dc2eb25354ede1e390c2a30307848c0482980d220a2846c3ad21194e1e18f9386a5e71be497953b583b6155a852c61b21494ece20b8522a7630a0c33153af8bbe1c129d6c1970abd4eae0cb855d0d120ea29d4c4e505ce03b29d3c4e11ec94e962a58a18a7471a0c1d153a1832e44029cfc6c70bee17d42708f6504e617329cec32506e94e6e1c7933aa7331ab49775387875e0e8a9c0c3a507560ec48525095a12a096a9b8c6870bf54d860bf9376a6ab441403e5321863e0ebc1d24705a12a1c12982c4e503c24702954c20d26094a3602f8158a47312043c042af87520abc84751d398d2350c09d8b74a31f04ec52a5185840e0b5412b51018a02157284ec5b30071422634b90890db141ce3808664a0df103424d504587de0eb41d4504184364272027c04f090a170c219503789ba15642c750358b6a12ac310502b842609ba814c29b0575400e165810320e540061588ff980ba02e27fbc08f022a072c3bb4ff18bbe4c827f5c56f037d06be0e38848828301c403781af02823fac9b08e529fd701c424093549fcf15ac2914f5189ee143a0d7c4770a7a06bc0bd81411ea2059a7e8c71d0db13f3e0ff876f0fba13ba7dfc559033d3eee0e280ff222d3e26148878525593d6623e90409ea314a44474f2383a63c86294816c8f033d44243848920910e2e13e85ca836f0ecc0dc414182823d641c5848b036e06bc07c803f206a1df603a80711f1905060db838b035e01c403a8f89021e060407c803f08ee01ec39091010282142c29c41b7871606bc0c080f901a601d40398071003606840d481a31e463f9c7c48f211f76071405c82a3036e0ad41588fcf1fee45cc10382cf0f0106de03880751f1201cc7f390031fe206dc8c7871f2056) (ReplayFast.packedGroup 6 0x26c4e1802b28b6417ca2b53b3813600e40a893b29c1b38345b25457938615ac1d8927728ae14f2a2dc56b08a202d4261545981d20fbaa2bc56b0886130c15880b5287a00d4259945589be198aa29c1f314f951462e682b30985513e0cf80d9006a12caa26c5791b3549ce5d481f31a6148a66ee8da51b7e377c34d922924e5512e0cf80e9096551262b584512495511e34b9226a88b0e0c1b95443876e27f2a20c52302360542a1fc56b088650f408d8522938714042b589c30ab950ee37b8dfa93871294254809b032e0674a1c8501003650f42b589c3089e50ea4e5c141139526460a08990a87b15ac221943b82a2148aa1cc19d053215ac9e28039015e50de22884c2a86b03ac2595247a48e1b02a19d2f1193d4efe18a83369c0719cc2a64a47888a4d0a015c02b277d05f60be8a4718e20a6405b83bf0ade49bca0d8e03284a509ca15942f0c563604a18c697016e0efc2b784970d7e20dc3f99430a85f1a5c05b83bf092e15bca03c4f7280d455e09c9156a85750ac3158d8ea85718ac5888139259a455aa13c3bf0ade49dca13942b0c563632a15c62b077e15bc93b84971baa13dca1554278c5637b2a12c29924de509ca1794250c5635f2a12c697016e0efca12542f8c563722a13c3bf0ade49dca0bc62b1b8d380e0be8a47282e15bc1df80b728360a6493792772116125ca13942d1b32365c3b88d8b0ade380c6c28575285e50c62a58185037550be3fa87f7107221448aa93b70c02330ca0e8d90a85b505c84584f7077e15bc05b8497285a50bc34b9406a85f02dc1df924720c233b435f8699283a37c2a16c4f7077e15bc93b84971bba37cca15d2e90fea1f8c2889429825a38d2a13c56f077e02dca0d927718e235fc6e68dcb0d2e5096a1286bf106e491c3c98673066550961139423860a0b0aa10c4b3084a384aa0fc6a3078e1b6aa0ec2690bf1506e9f393e5073e12cc0de9419806a008c0ab4c71853249bc63854078d7e20dc3f087f30a2248940968185037949be1df80b7268610fc93793bf81ca12ca923c56f248d49be2b7809b087e114c01c81930375491e41b87e1248d31c605b83bf092e31c4a03926f0c564efc64c8c8909ee15bc9fe87f50fc6491a937d407277e125c65183bf0ade3234929812d24dd4efe9df809b282e0efc2b786f927ca3d0c8ca8664a82f137c25984172685501ea038c848bff1ac42ff5415884a105c2e45413844608542e554118d2e48a49fe540f888a4bb2a06c4f70d7e20dc3f087f30a22068c912540b83ae04840cf54098d7e4f0e41b87930fc24f0aa01d2c90a21334e8a486c09983334c27b8cc099a704ec6e58b8f19a527264e486bf106e1fcc0f99402a4a7494c9fe504f8afe413a9f6d3ed27f9501e3158c82a80b1ab42fa504f88b2413aa01cb9b20b22e426b9c5750af235caa00c13b02722a02523d3f5148d4ffe1828664a6eb4dd441b53fd89ee4ba29fdc50f0a5a11e42cb53f98d5647fa9fac4df27e70c1433153f1a72e145285ac4f725d242d428753ef8fce1ec41fa53e5a3fe1be49f253c1878221228a2c1f3168d36be6e48db109ee36ba664ccc91a5129b609d813914d9291e1828a46a15b42b46ee50b18aea214a523c17d0966105c21285c902fa291c1598b80a15b15d46e54f4387d24f9a523c49702fa4f64259802b082e00d40118159148e0ec494382c30972026c14b80af01da056c1e083e907c62cec7a190ad0c5642c46c08dbb09ee2972858d3f50ecd42b685683150c5632aa7a1cf43216236146df84f7228942c685893f2a463419c9db50b194023d4e0f98b9b1766078c5ab4b3b9bea4f049ed9231167a2d145a38b351676078e27b906121624ba20adc29907620a5c993932b27ce078c189815d27e23d4c856862b27de36046dd8dd7173e056c6ea53ef82ba4fba856d3df1c064fe45b08b6b16da2d9427b86970b3a42b497453f9827618ac6558b8f1a653d4e7a18f531b0a2e8c6df8ddd1bbe056e09d815a9ea73d4c9f9c1f317053d4e0ae93f314013d0e6848d3d16d234a46988d1f027615d47a185c51ea54fc66fa93c10c564fc29fbc1030e6d4fd60f98a5d09ee2e5a9f7c1f317562eb49f78b52a7e707cc5d993ef16ad4fc664c8c97189e4fbe1e392be948f0c140be8a4717014fb627b813b218d4fae3158d04a7bf18ac69252878dfa199a5c0c4b3082e2e02918c62b27bd2e0626186cb0ccd291e0be84b3073e0e840c28417084a108c9ec83b1092e027415984b90b9a4f8c9f38a470cce1b2437e868b0d2a1fc631587f10ec636043b3c1f317011d8e3b18a3d172e2eac91492248ec71d9c3b188392166489435f8dc68fe334945b28d351a0a1fc468d4a47a7ce199c36486fd27d2291c5c181f31b09291e9f486630e7a4a1c500923117362e8c5ab84f7078e291a918ca3d03e61d8c9188dbea7d32da46948d3d1a12347c3f8c54b0fe228f29f3c6f90de64f9633b86d2a7c737d431593e198ba2d049efc1f319114f7663081f319194f6e3158c88a7b31c041848666a0e7137c839417da7ae05f24fec68d13f94f5e05b83bf0ace065c0dd417d82fa26ea9c2c4590bc143be2d086330c2d36be6f6938517592e366d88b8d1b5e04ec34b90eea7ab08542e653d38276435a9e7c0e300714e1609d937c9377159c2ae85090d121a14340867b09e60ec499386d31376)) (q (ReplayFast.packedGroup 6 0x4f5c61a8bd90f221684a54c3150d4e1c4a91dc6f90f4e1bbc34086772475529e64b942aa94b18bc5e453fb861e199a9c2c5a10c664e126fbc56727f637daa51cd09294318b45f1525b8b9e172c229925aa1b70f0486d4c7385f631caa4fc62d18215276682862f17c537de17d8df72931526e40a873aa9335264a4d862f1b15526e31694999812525e3158c0ca2cf459c3334df7a92e37da8b6d16d0ccd525e2b393fb85f6026c52e94830a711fbe40287ef0fca1a849fd54958c5a2cc29fdc4f50af24feaa49c3b30ace065c2ae86850d12423c2e684b70375520e2b38445290617242e783b3032e5246343908ea91f18b4622548d87161b1aa45c6b506f152262cc82270b95500e27a9403217d521e35c853ea90b2f343168ca2a907111426185c90e2a1a1c9278075042d31c62d386b518e1085e3478445098617242e786850cfe016c10b547fa45218aca3f522996562ea26fbcdf723ca159c17d922928e651fc1d99277290318bc62054739bd22ea41d99276a45337dc8f2856705f618ac59583b324ee50aa6fbd1e505f648a4a398df6a8fb2cbc3178ba89bef159ca3e8df728fd1fc63f89060a8ff18bc597547d9bd62ea46e986970766065c35f855d1b5a20d4344857920ce0e941e090e0a2830c548a0547b861e03b2a3cc62d17d551ce91491e505f651caa3bd13328eb18ac59554738c56159c5958df7832e0ecc6fb81b8965718b4595522985f6502417d93eaa2670ecc0cb9132a3cb0beca0d92290ace325c8f2944f0c5e51c60f98c2ea89f07cc6e951e5a89e18bc8f254518e021bf469d51e5988247945f7544f9bd24794698542f8dfa4fb2a13d2cb266948a617d94270c56159c3169229285b07cc615542b8c5a30daa13c2fb284b325ca0d54218c5a30aaa0dd3eb28132f243178c94a33f0c3c8cf53f583e607b455253ed8d5e0e1c36353eb8c5618b45e253e98d561bba639cbbd0c5a31ca9f1c6310cbd4f5e85f8bd88aa70eb42a953c585de198a9d5c22d27470c5419953838ad20ecc9d5530788464c1a9b5c6fd0cbd4bc69bc85f904e2198a914cbeb186e47961d689fca2931b1c13b8660a26715747a9c67b0da53c261e090a69e0f18ac3168c089c270eb419283d5074937de0968c4e9beb1bf45c04daf9ba633263178c2e998318049784c978276313a638c2690bf5313e966940893d30c144f44b8d860a089c15d4b83827607cc1fa8cdb27061eb25c0c4df0cbd2cee26f866494bb14240ce855c94330c5489f45538e020f6c9f386f30aa62806341908c90b30f9435986f28ecf433428a4763860a199a17dc3b10ace02ec9d581e3876202ec3b181e310b20bec07484b3084a1d9a4f4c241057526c615a85ce8ecf105c70941e381760ec40f1876389724b0a335c19f23c90ae69d186f283c702ec42c82b903c61d9c5c18d8503e634220f1c0bb05f6216407484b3082e0ae424b81e313620ec493b8f431376130c04e866b078218ac52e84f709ea366a335c3b1074e061431587631b5e19ac3508b8c936302ec1d889bb10b226c24ddc32507c60e8a4d8c3b11e8649dc15c849713620f04664936b0cd613dc4e48dbe93630ec493b8f430572280407484b3082e125c1d38185098648a404e8f5327d1078e42c82fb07623d0c93b80bb0572125c4d883e303c526c61d88f4324ee0ae424b83a3064a078e6fa93db0c56320c64b8c9903c6313a17dc3b10176216415c89b1074e0ea433e83252482447437c83ef05f6198a4d8c8591362067a3b3c7670c5636023b3d3eb0c561d9a4d8c03527ea12ca15cc3b10e020c2415d82bf20e612e415c84b30cfa00d484389238746219e0ec819e90cb05044e044b5a32a12d411c82ba90b3159c1d8882ba4ee14ea3f8c315229112d68ca803902fb02d415f415ba32a0aec15f80b5046200e205dc0bb096a056c14c926e82b712d405d80b7077e15bc0be8c7128361fc4a129427285650bc0ad47f1943250b44f444b5a7ae02ea0adc62b13c1031e2118129043212ca05dc0c70d96219406384b51056508405d40c7817620ac9fa84b3084a105ca2840bb90b220ac845817d01764fd40ad84b3015e44ca05dc0bb0022000c063808f011a12e425a8f031e0e3c24780847909da1f643dc843102aa3b742ca8a77129d056e42c93d9105600ac1d8829702fa023c046809b092e4fd493b8305096603b42118425082e3d0c26182b30cce1b240ad839b07c61a2c59d86950fe228bc4798cc113d1056e2598035004605641d8802b01360a5c076841724ee125c0ad485fa446118242cc82b10b21b2c42f80350966219626f93fe90bf216425c882b033e0c140748b8090b320ac9ec839f07420ec40be808f011a125c9fa927727ce12cc2118425082e130c15893e30cce1b2434586950fe228bc50c8a5f11e64fb44f4485781aa513a415c299076205f4047808d013612a42b389bb033a20ac34786d310ca02d401c885910be215c430813b1245219643389ba905726ec0ce8567094a12a414c83b102fa026c4328039278a02d44154867936237da432c8650c56219aa37d46702f951b641b87f320b151ae0f9946983da2c02a33c9c328ae15ac015945b07620a64a32c0b728be4d0aa31d3750d7d51860a28038a8bf026c20b85210072064c0de504f8c66413a86fd0df0d8151762b5844f09860acc2e754578532) (q (ReplayFast.packedGroup 6 0x1c7659d828f05f602ec3168697180e302c60285750e3a48ea59dc28f0176527a595c3ef0745078e31581e29393425c8aa4857864a0eaa3d3c09b01d603a4251803907de0cb41d141e385f60a3c6be8d8f1b1a36043168c092862078a147c2fb051e1be45ab828f0df20bec015809b0f4e37ec9fc83e707d230d407647a7851e310c5958c6b0f4e44f45f747a785f60a3c5958c432812334ca4082fb051e31ac59587a70ade4bcc24b8857139236fca068ba28f4f0bec1478c6b1656310ca0492f30f4e215e34c869b1b651e9e669802b0f4e12cc20b88570ca600dc1508df7092e272466447a78df2216424b84df23fe2cec9f287a70d2a0bbc1d983c113922e0c5d14cd3a5e600ac04d84971b8a37a46f18c970d322ea41d9856f280e4f9c7a193e5015a0f9c0764c6b85f6310c6694b2b96560bec14786f916ad2cae14786f910b24bcc6218c6b0d1a4c3459593ea986b0c3c9434b2b8c562cac316813b182e13d461a4c6b98d60bec1478c431b9a00ac2598037082e215c32982a11bee18aca538b2a9bef1be41d9930d0ade0ae433e8f431946485a42bc4b3082e00dc37c802b01361e9c37783e707d21a0c33b82a101da4c3442b86650752041c36884c29b9b1be45c04cd38df20eb41ed86f50572137c3298cd30965328e2b790e498d70a3c9f58c4385f600ac04d83b118d637dc7a193e523292c8ea3686ba851f310c17d92cb051e310c37e868d1646328c986947c994744cc6214c8582721442621c28f16460bec6bc8c43282a12cc26f865f2116310ca0a84b309be4bc4075802b0136125c36586cd0e02328c9298c8509ee37346ee94511bde4ff42ba869f0fea1fdc3f18851276e1b7467583c1064a0e8c28782a1085237c62d693d49b9b1a5c6e68d290cc60bbc35f809b092e20dc42087f30f6248941fa81851e11373624b9410990b32146e58c4f025a06e40df8193016649a492d4ca3892e37346518df3176a49bc6f84c43892e310c6509251185e36bc34b93fd0aea1fdc42893dda7c61b62928cc250c5e3712621d25118864f74664862f282231029eec62f1849494e5d18b9b28222eca928c6cb1b8a37aca3994111ba50a3e1478b2305f6494492992cba82a37d425952538dfa1a349869474a4a30a3c899c6fd0d1a4904635c56f03c52ede0318454851f2c8c17d849718d61a3c899828f10aa15bc5db949521c650443168b28a1c718b45934bb78c5a2cca147d08b282a12cc26f92f117021b349298497051e438c5db8c238c5a30c25dbd3fd0aea1fdc428923b0c5a30f2147c497051e308c3168697185a43742d084f70fe6206c4169225176e43ba611c62d183d0a3ea08862d0d2e2f9c61185a10c661afc41b88351036419c30b941f0db60a3c5ea83c124a1494ea0a84b317021b34365908b09be4bc4a42948f24a6125c3168c3f166649be34c8c4f0d7e04b441b87f3244a06140dc52538c5a30a291dc6330d3e1b62899cc6b0177078c1d882fb24de02ec05b82390581382618a882d21b931ae6bc82fb092e31ac8998e08a3cb18b45f8513398e650443159420a1c718b46134e098c5618b46104df783c602ec2264d7983c602ec5e34c9b8272313a5e3c30508992c8e17d8b23178e505425984df24da505425984df26d6125c64d93dd0276325c6e592531bb9326e6518c971be52f1e64d8b2305f62f1a669c03705412f1ea04813b092e2f1c6504c2f988218bc6f44bc7978e18bc6129253185d32866f58c438c5e310a64dc1a103c52f1e6e292531ba52ede1478bb696472c8c09d81a105f6125c0f18c97178e505425984df26d6523c3168c3124a6309a5e3c49718d618b45e34c7d85420e8a5e3c13b0c562f1a639c62b285531ae3158c518c5a30e2615c325075226ec0cf4bc79842494c6154baf826e2aba591c1a105f62c8c0f18bae976f061418983a8975f1c045c8d3eb16af50545c084b28cd7067c3354b238342078c31689e7977225760f98bc28cd719ac1d348b78a523bca453d2cb0a2d154e40b87c4872b15e436c42fb81360bec254856714ba37dc37c92f310b2154c899923b0c620e5445388b729062c8c4f38d091b22330c6a28d790d4e0c544ae8b571b2d2576302895d11e12c8ea50862d16452d5e6fd925b0cce0f0411382ef239d2c8e591890383e6301a478c4590c0a2f1a45bc39505f65262453cc73072b37dc2b3923b0c621be4899885925e6297425482fb01364794a4188b7114e0e545c888f1175e2d5c5bb8459176e240c5d94bb7862a1814a3c895da912334a1cac6f910b20e5409d8c9719d6500c6db48a78df221649798c6b18fa25746288c9b09ea11644538903a6762f7492d48a79942438ca3c88370b321f8445348b79206159c37c913310b24bcc52e84a901362edc31688b697bb09f43334bc7a8ee1afa407c80f106922de45b8b2d163a2c942d086a7062a13d438987912746089c92d4bb78ace1be442c83950c5a2eda1cac13b0df21a3c3698dfb072a157434285cb0b92089c2148e08976f04ec5db90bf0f2a1e5c3f2884121ae418460d4bb78276313c5ee49038ace48ec3298631094a026c31686f910b24bcc4818bc7176e2eec5df85a108b251e45e58dfb07d24fec07654798d4e41843029477907a204c2f051e58ace37dc37c913305f64794a3e85670df251daa27d44f1a614f5e3159478986b) (ReplayFast.packedGroup 6 0x1e9c05b80bb042e1c723d3c2fb02b602ec10b87a7187e219e6d792730c5e2fbc0f98b2e8f4f32843358c2f076630fc24b8daf0d2e1e9c3178bef184a15d435f88351072419c60693b7064a2f6a3d3c6971b8a34c43d38575064a1afc671923110691e9e34b8c351b890bee10b8b570df2085c05d856b089e130c61f802b05f60ec4a2d9343136212d45c88523057630ac11c87a7096600d40a844b58056026c433829920bd0bee2278c3f05f637c46bc4217896a02ec2b285010aba4e840ad8c3f042e33545b48ba303f229f266acc3f0aca1bf43489241289e18bca388bee98e719fc4f4c44f0b911c5e3178bee896b02ec28085652742157438b853c82b712d405d866b02b525762ba944c8cd700ac37e86910ad64c346fa84b3006e00d40118423276512d605d85652742056c280855d0dfa1a4461f9241042e18ac31684b528e9085e2b28501089e173c147944082b7056c33580bb042e1a4437c856b24822d5c639421792ba085c05b80bb02b61c76a2d856b005627a49a1421792ba02ec335815b0e3a18ac10b4b3b99aa34841e38dce842f056c05d85030966137c28286890cd6085c59d942a842f02ec0ad866b0ad600ac845809b2856085c3168c27188a30f460d904f18011c7638e8c729bef15d49db471d9af20cac1d9856b089e1c7429184c3035a0ea24aec62b12b9369e02c81070171257633580bb12ba519c61f89c31baa34cc0f98baa99a715fc2ba8da69723517405d495d817630fc335815b05f650aa335c95d02b602ec348856b0cd61be49208b908cd702ec61f815b19a600cc01b84b301d603a46fb83b105322f1c3354df799a602ec4ae8df69bf741041d14df7a7d6113c6f8c5ad0b91334e05d815b0ad600ac66983b128b6519405d8cd312ba519c3158c3f13864f82615c3251856046c1d44cd3817625740ad8cd31af24faa6f1c56b016650da6e6c56b0136512401c8417098636ce0d685229b230ea41d282e5054135e61d98c3f0ad600ac22794150e3a35e426184b3064a02cc3d34d79876615ac22794150e3a130c25983a90166064c10c4cd3817630fc4ae815b05f64faa661cc6518d74514648495d8176257461fc6910ad621524aec62b12b927a66698299178d219e344850518d6219c843495d8176056c2b5895d0d2227a437c930d24822d5ca3a49e9817625740ad89e9187e36449eb856b089e2cec38e84c31af21a5c6614d799a721a646614c3f81762d944648d7893d3056c4ae80bb13d230fc6c8d467178d30fe0ad895d13d202ec61f8d912842366631681f91525364634b856b089e1c7466184c2987f31442b5844f16761c742618cc30d3218b461f4cc399861a142e449e9817600ac04d84971b2236641d8945b28ce27a434b8db3172e15d486588351072419c60693b7064a2d4a6d9c56b089e130c4d882bb044e08e482f8523025a518a4f4c9e91759366605d82fb28e9364605d8b9f11ca35e617d946f13851c76a0a94350e39334e1d9945e99870ecc291812d035a1afc1d4883706260f0a4aec62b12b931ae34485030a0a512c1d54c438e2a130a4aec15b12b9272e365865e92bb068405d8691092e15ac4ae92410df2515c4e189cb164a310c86588370fe606ac0f984f325d2346a621c6971b7643743f981ab09e6151c611c57f1b412c961d884b7258506ae3c987650ad6130c291809d025a0cd40d58313030a421a4f2c6870745272e6eb81f31a69270e1d889e892bb270c37c8b5712b9270e05d81a105f6257631684b5a85a4f5a17dc56b16ae113ca0a86cd098612cc07580d901d21c7405c801f0cd5056e05d86910aca215405d85010aca4e842ae8717094a12a417d815b14ba026c4ae89cb096925769d091e5292a07cc61148f18b5a08d42e544b583360ec4a1c84b485f7056c05d93a10c5a0bec4788939963e2fa40f78a8691e302ec28085652742157438b84a50952066c52e809b0762270c4c884b485f718b405d85010aca4e842ae871702b6113c9768523025a1a4449c82fb188627944ae8b2d16422ccc2d086990c6623c459249e58df227943794c438cfe1a549338b838d7e089c9ba495d8c5a07cc0f68a9085f702ec28085652742157438b84a50952066c52e809b0762270c25a886503e60bea49cc62d01764e8449c8b1b0c5a257249cc0bb0a0215949d0855d0e2e1294254819b14ba026c1d889c3127212d2466c5ad0472172a0adc15b119a02ec9d0947491cf09942d98224919b4f5c315862d28591c5e221943f0a46016426142fb80360504a1f88cc82b7129425480bb0aca14042ae819b14ba519c17d83b10c56026c4d4815a85f7159425284a90a0215740cd8a5d27420bec0f9862b0762026c473815a85f718ac1d8809b1442056a147c5650a02018c02f852281770bec14780bb0e2e2e0c9658d9697070bec38b941509662e0c14780bb05f61c5c59d8d910d32505425984df01d203ac6bf908b092e34245ab86cd0df236146cc85751886330c1f783c7109240b42ea903298870c9461ad227181b15d43fa884f0a96302e870818524c11c5e14780bb1b1635e43178c0c81770bec05d92cb0e2e44cc05d4b83861a41ca38ecdf105411c5e1478f06817702ec37c82fb16ae02ec1478c431e0d078e38b86bc81770bec14781e316761c7405d862d181d2cee84585a725e2172426f843f0965))))) (q (q (q (ReplayFast.packedGroup 6 0x15d4937915321852f26380930c978b15c4279923e952700ac5e48dd327fa2f24015940727ce4f845e28c4f02722a4a9f0c02b07664f841d98bd920c220dc3f087f327d630849fc8c16a7d70c7c1d98197211e4fac60b53e7a7fa00ac5e4940727ce18b464a8c4f02722c32a04c62d1a61501e604862d1b154f861f286b327c14ff65e492fd005630de61b862d1bd14fe618f90d722b604b40c2908f06854fae1a1812d21ad4fa689384ea97934e749f393e30c5e2f2462781390c562a525e4c62b17914f3e37c93cea7cf1a4c9ee53e58f661caa620c62f18814f8e31792fd188318ac6204f89858e3e229f0c37f1bf54f7637c930c9c131a7470453d58c5e18ac61253cf8c96197a9d9c30f0cc54e7e328858aa73b18bca4b44b58d5212d29aed2c90a2912d60b284b48ceb1aa418a8674896b12d42a44dd3a842374a664c62b19914b3e27c857f0a9137ee1928dfb273941ce1d9803320e546ee35491bb27454aee0598feaa55f0c5409c8334994318ac6504c5198a237aa92dc32d1b21304e2ba8c12a4a74edc86093a295db15d42bc8aec9b5f15d46d75251a55e3642918c569032e0ecc91f8561172231fa5dfcbcd14aa2efa913c42d1ea112d625a852ea31713742c5516589be4c1c25950a780ea462a838c38d267519ae27c85730cd6456a836c66704fe1252835d20908e9381e0dc81bb00b2055a372c315259d1b7e5ee85ca80570ecc01585690dca1b7a6bcc0d90b211b96015819707660c7c37246dfa4ee1b7a6acd06b0d7d00ae1d99253005530d634d922a92a3169c9cf492d83f22a3a362c4e50b150e0637d858b0de908ee0928174818f12d482c402b818e08ec35c86df0ade1114015424d909a4f3a11dc0c7276608ec928824d0dbe28cc6bc424d971a11141d986ff186a172404b85ad0b560e044a8423b84762e3437f86df063e41b211dc0c7276615bc222925104761b7c015c4bb0056093211dc3b3186a17242e780970326063c2d590a7047631dc0b3424d87660c7c89e824d214e4aec2e485cb03264592063c0c725fa1b7c3628a2d1af11b1606392fd0dbe35e4316891c818f1b1497e86df018e381c6bc46c5a5fa1b7c362892d20e23562496c92d20e235ba496c80114ae35e2362d2fd0dbe1b1431689191af11b16362862d125a35e2838c1411af30ecc18f86e50326093489e90a70b92172c21f90708d8b200431686c5180120062ba8697244e1fd4427926f21c206141e093208d8b15d41d9831f049a44f4372818524de1fd43f987e310023d442cb8429090e172436290a6870348c41d9831f270e0ea40ec81930476420492d8381005235e211dc23b20e24d746bcc3b3063e44f401c8d7901c60fbc9c3424d829209341a153b3865e4eca9e7c6a10af24f729e6c4f90ae6428a9d9d2fd0dbd49fe1d4927f07494dd634f8d4ca60304e4a1352fd87664b2e2b792769e130f6c78452c382724b4295dc6e5186a0cac196843aa563194432f5097a12e1afa942c057050d1b96372908f0b9549ce34785a7250949be27b92baa4d3091c2e750a78b5a16ac85352538ade4d7a928c56f01664f32899c3150d3a0d42372c6870b5a364236fcb8d0ade0ecc899819724a6494437283a5074e1a24343832d0132158436f80b308a64c040de5251876644cc0cb80c724a62e442b7859124a249a25c8c0db172149a625284baa4a7524c9d65133818e44cc928c4450a6d009604b802521b948c6a098d78a3cb40cc1d151458af24cda6bccd79214d44f604b802f1b2144ce2b783b326be15bc0638589017612ea872c6970d3a1a6467440c7889e031a4a8c951129a429a063c3b30ada4d7c06350df89f2428a063c56d0766031c28092c72742065c2b08b9118ff13742c84c7798ee321c2b98c7e98ef15e42ba8c769af3038c15040c78b12031a10bd1552865031e2b683b31af2085c0ad9267063e08ec126814d211e031c29150dd874a0e9c04c9032a1a3025c04c83a6a14f0ecc819803920e7064c6c84f0787661e9c0c983b30f4e3c1c0c78172a09f03642c5503386560cb401c502d812e02540de4f09874e0e9404c86831e1128065008df09e870b6c1504f098df60f6c85383a705ce1bc236fc19707662e3425486df0dca4ac49e790a69e0f0c941f286b31bf60df26fac3a3214a1a2a6f8c6fb07b61bca6e6c2730d8d36ce35a82690b4e17da4d8c4f30ce626c26d7c5791a1d35e62b683b3098217242e786850d0e36cc847480990121b6a66ac3d5064a4bf261ac5c92922173a617c57f26a130362fd85f7176b138c2364b9181ce07848534b8d8d1e4c325abd41f078e2022597c12d227d2c962bc908894fb112497649b1a1a2148a10bc685042d219e09681b88f4f0c941f283a48e3b1c5424a466b8fea1fb485144b58fda1fd2212c6f727d10bee34b869d19d9085e2b5844f0a4600ac34385ad084a3644259811b01d237340cf41aba1be0ce20adc15b017630fc17d81ab18c2323464a862f1792519c10b81f31685085e0ad8bc7179106ae17d815b017630fc2b5869103561be4920930d10cd06ae0ad80bb042e19ac61f871d03562ecc6ee81f31a7506ae05d82170f4e516c38e84b5187e056c0d59467164a26c469e81f3176926c61d8856b0a4604b434b8b8d28c506ae05d82170f4e516c38e84b502b62e8c6ef869728ce2c940d590dc8e3b) (ReplayFast.packedGroup 6 0xa42fc87430c62190c51c8a2d21121e7c1e081d5290a25f41e383cd134a0eb49e58683074627cc15085831fa20a8c18490f71ee94f2e99f93caa90b01d403980710d6a511c343837ca45f0ec49174cc98b4e01d40398cc8a90701d403985f8a90348d414d89e4a8fb21548c0547985ce4acc9954c9582f651e25f7c0b719290ed61da8bee984b15a461252518ad64942814c3b120513e1607a8f84984f15a4613542b875e50aa39fc0930e7d444e0349112880b071c2024709811e1c224a8c6ad12a144562ef91151fe151e60e29426a663121c021807ca1b305fc99884812106209c00a800521b151de182823d051951ce0298088942f0eec50b54718b9223c421d546f87761b4aa36c135227d48f6328923ca2db45b432f52d98b4e4b62a33c575218517f62fe9423877e02dc1209422a8cb025404d84c0a8bf025c04d8560a8bb025c04a81b4a8b70bf43278662a8af114c934545185fa192433145fd805616a42fe85c8804b0ecc04b809901b603748f18024a89f1ad41348c0c888316ac22085c8a89b1d64390544b8bde1a2aa23c6b50bf54e762b6939d0071367e030815699a7334c6cf8dc0a88300e40c990dc9e5b31bc7a88c809c671d347968e32a87f190c3115439812e02641d454379852198a3d4c09b0f51163e2c79037286b07841d254338d9a1982613c195184d50c62c8855ea85b0f043cf53bd80924ef2a15c31f06811ea620b80388c7b18f43d587a8a84f043c0b65421820e199aa09c37906ea50360ee8172837b03540de53f998fe15829f5c2ed0cb549ae351926aa15714a485553e7895212ea9f1cca70aea32a20c8c1910ab94f562b681970a0216442ae539d828a064c0db537d8d6a40143454a4f949e145a971c03f00f948c61bc922b824a1a2a8ddc14300710c8e19083230071401619390049853035c06c865a983b30cc61485731839401619480389fa3395c2948ec89eeb3dd429490049ab31a5c6ac4deb8d2e3f426cfc5791b3d35ce6b98deaa1ff4bac1a183210071428651c8a1f0ae6281a839c57121113c1e05b92dc9bd735d42bf8d7a95db2bb457b857f15dd37a657f8dd38ae62bd26d6c6b70d15366669085751a55362e3ce884e999b047408f868a99931ab42fd4ca186520dd264ac56f098130e61069138984f14242ae43d98dd21a2a1ebc3d707b114561988514984b065c2b04c2181ae03541f74c17882a11c2609c28b253e0a12604c6a12455219e2bf886697df0e2487f4bc587ca1c6a5c8d411067d2c361e383f4952713dc27a8d0e90cf13e48504801909e507a25ac6a1122a1b62201c7cb0fad0bee27c84b4837b03642c940bb8c5e309a015c1bd0056374c01581bd05f602ec2b68691161a21540fc8d30817700ac97e81bd05f637a45498deb0d2e362c1d98dad09ea15e405d832508063c1c6e2440385f606f40158d8b1b5a13d497e8de90766065c2b4886726f902ee01592fd037a0bec6f48a931bd61a5c6c580bb1b8a200464a9157161902ee17d81bd00562a4c6f58d8b25fa37a42b492310cf61a245e2885501750bee20182fb0cfa2f22201c1bd005636649eb42fb88060bec0de802b07662e44839862d1872305c6108c130d2e46ea5c8c40305f606f401583b3172218b46048c39182e308427a869718263c1a5c8c02b037a100c1d981970ad20e941e0862d181230e460b886714a9100e549869127b90bee01581bd25fa50aa0deccc9080618ac9718b9127c606f42b683250cfa00ac666885505f61afc650862f106a30945f78bdb20ce37da666c4030cfa4f720dec56d064a0c4c34483b3032e15840de812d227e1a6c34e8ccca5c72e44201832527d618ac54982fb06264f9c35f88370f261f849ce833327aa17147a84b9188060c7c5c841bd8ada148c25b81bca13b16c484e5251888612ea915d0a920ce13e42bf852f0dba05749714403880633228a7c197074915262bf8548952b1a840b293b7122b453c2974403922a4fac1d9862b24a22a542ba869708061afa54ac62f17de07e454a51bb89f23c1e2a486be981713dc2a4c837106a1fcc8338c0b0a912f0634d8bc12119321e080873688071c0441a906721c20f042014c198fc209325e0c18524552e4631594a4922b245496b8b90977f15b442a43ff87060ffa5c8c91517224f521ffc70107fd2ef68a39447109d2e462b48a93246219ec42a4915a4a224549ea93eb0d2e0ecc0cb8569074a0f04317862b183215e45c885c110912e464339462922b24548dd8b91122a2f0436a89150766065c2b483a5078218bc5de8867177d2e465c8891527f241cc7838c8697232e4483993d49723494436a891527aa02ee1d981970ad249fc5c880bb0abd49469fc869100564f7465051bba0e62f063178bc0a27b08b418a91baa0e7065c1d983a50d2214049d092310dd6494248ac91527d64fe4a06939c923310f42914915876605341a1908f030a4f8c48c856d20e644f497e862f186a2454a094919876605341a1908f032e15b4839913d25fa18bc48c9413848608cca08905f0a4610e429e54118466090c01c540d978a20049ea54078d6a09a42d884670bf52f1634b83b3032e0e9484783c1068604b435f8837106a1f848338511178a43829fec3ef05da0ba42fc53f9952600ac65053eba5fa00ac9f18c36903f0c54351881ea7cf2a4c3449230a7c3)) (q (ReplayFast.packedGroup 6 0x25ec292c6fb0d6619dc34083ad247e230c369856527a625ca1c0c1ab0ae6116c35c866f0ce614941c0831b0a750e0603a80710df61acc34a867f01ca03844bd8f7920ca4afc41e83c110260e0431885e10c021b7c508431b8df619dc18d434b835619dc4a089a50df60d2c2b9894712a613d418d893a92a725041a589a508b615c437d86950d7e20dc41e883510261e644e789d90d6624c435889590d2a19fc03980711ed60d541a7867107821bd431885e30c021b7c4a949d9a1521a5429886b312621ac44ac80710bbe17742ec89d8939f1acc4e0893086972694359893108b6250403a807300e20d2c4e789c11edd27ce27a852c939f116c4d2834b0d6624c44a086950d7e20d43cc89cf0ce6149c1aa49cf8d2a116c4a089a50d6624c435f88352152428c43a434b8d6624c4358895912821a5403889cf0bbe17742ec86bb106e20d44ec852706961c4a4e7c6b312621ac44ac807500e601c44e786e713823e3a4e7c07500e23e2c4e0c16510e926960d5894101ca038403a80710b22259c2bc89a51f1621d40b29353070624c24d2c1ab1282259c2bc845b134a06ac4a089670af201cc03880e501c216447b8806f1d1e05fc43a49a580ea01cc4be89590bf218c46f5497d8bbe4e324a6c071069a3df248ec0f903fa44dc03e445b88b61b0e29d81ab004e006c0b386ab0d86055c7f6886291c715a44fe4899835642842bc857513dd21960a0877c90c722cc2bc888e88b706ac0a0845b02ce1aac29a877d937a15e44e7445b8cee1c041e6d365071322b40d581ef11ed0c6e2b292f4841729842bc8a0283eb25dc2bc898e83d704ec28b41ab93e607d40d58a2703d6253410586b506fe4d020f5c1ab144e0c6c4be86b503ea07ac519869b00ea01cc2fc863111323dd40bd913e863706ac51381f501ca038403a8073062a17e43188389147216441e6834d06350e2603981ab144e01d42fc8389144219549bd43cd80e606ac51380750bf218c40f58f6d14650e260d58a2703ea07ac51980e501c201d403985a70bf24cfca2386310d6225f451c8591062a0c6c1a68d58863707d41c4831b134a507c6c59092871301d40398fdb0a523f820d5c1f5041607d40f58a330d3601cc038806f07120e0c1bf8141113226944a689c120ca20dc42087e10f6206ac3008a21145a1a1c33f837d07820fd4177817b17060a1a0d5c38903d628cc44c9065106e1f843c98383134a0dfc4a68141138207d434d807300e201bc1e6817b078206ac19a822706260a1c1be83050cfe2474516822d14410f36039806f03c60bbc0bd8287044e06aa1c4c3cd071201cc0388373078201bc14582ef060a247422d862f1441116e4d2886527de28b21e6c07300e21a1c33f8378871301cc037830d05150d261ea9444863707d41c1820b913205944be41f583d628cc34d807500e61afc41a90670416289c2fc863103ea25f4a4283c1063507d603980750416289c2fc863103d628cc34d86bf106a419c0a081f500e201bc1a483890d623de47248a391ab24d442c182d501f21c12105c1eb1466082c0a089c100ea01bc300924f14410e260f5853b113228cc34d86bf106a42a483388370f260394070807500e617e431883490d6228e42c8941f10ce269450683892742253496988e2869301cc03a933f21ed0c6e3a186db1471082e0f58a330d361aec41a90a903ea01c403788990a76082c1e68a2704a61df42ef845b1f063da43398349062a0c6c297879f129a15c451c8df1134a395c0a0886300e2019407c8cc9007e07b4471814d1e693da61e68a270efa116c0fa85dd0416094c0f58a330d361aec41b8793101620b427e8f9301f20504431807100ca3e54664803f00860cdc2e3894d144209147b44f9580824aac9084f9380e201bc72b4f83879a289c3be81f50bbe1774105834703d628cc34d86bb106e01c435b89d99f2a1ba43738f831f260d24292882c879b07ac1e68a32841707ac519820b079a289a105c97d03d614ec519869b0d7620dc0fa820b0efa17742ef89d9105a3dd60f58a3300e601c4189837d07824d247b6cd59147127660388f7f03d628cc27c8a0d0aca1a6c35d88370f260dfc4a68f751361082e4be889903d628cc34d86bb106a42a441b879303ea01d4038806f0d6628e44ec837f129a082c727853103024332105c97d03d628cc0fa86b3147227641c189a501ca03842c8853b1132177c844857f141a4e8410549d980ea01cc0388f7906e6177ca1641f580e201bc0398e4303d628cc34d88990a7a14ec23b8f6b030201cc038889900ea3dbc0378e431e5214847b6840b008607d44a68389029a2694105c1ed11c507d644c807100de01cc72181eb1466218c03289d912fa0e0c4d29463227e07d4105831719934a3c03f49d9862a4af41aa41eb80e601c4013801b199221940f58535113227649bf838d129a055c09c8f28a6ff07ac039807119923daa0f5c1eb26fe25f2664ccc9285e25f2664ccc926ff27cc0b2889899932264664894d071a01cc037828b00ea01c47bf8f790bb2289c35694830cba1b1a664c32f1992050429a89c099932534013801b13b2055c09c807500e601c479a8f2f0bb2289c3568cc921ef4dfc2fd4fd18df24c3a7bac7e102822704214909108862762516c9f30b9210a4224909113b10f3643180e300ea01cc038806f00ca) (q (ReplayFast.packedGroup 6 0x260c6f586312905176e832883520ce1a6c03a807300e215e48a38deb078218c41be8313208e176a2bbc15f04160e2410785990aed176e03a807300e23fa47b885db0a4e1c4a2ccc20b03560e242bc8deb0c620d1c35c926d072115de1058389116606ac832883521521a6c35c80e501c216440b2853b0b3215dc44c90df143d16662798501113214ba107c1ab20ca20d483386b901ca03842c88071041e0c6c29d88b302ca3df444c85010aed083e10781ab01ca03842c88073004e166466a898e8b33419441a906700ea01cc0388579228e37ac80b8fe1078218c44be83730bf2260a107c1ab20ca20d434d80e501c2164403a807300e201942cc877d03ea216c4c7896b1bd643ac7be90171fc207ec16c84d70796149c4be820f21f51df60d59065106a419c34d8315063644fc0968fed11650c6e03985790636451a2ccc07300e242e21c4c20b02be25041c4812d0b32281c0708073004e432c41b879319aa4e522ccc1ab2062223a1c4c20b01ca03842c883891e66223a1c4c141137a1ae444c853b0a0215942e94211804e006c29a81568417082c447820b1406057c0d5903125c206ac1058a03071e40c2105c1ab041625844b3857902cd082e46e886102be06ac03a807300e224d4354831502ca050410581670af21df429a89ed09ea04e499a8f2f1e521f7c38985990bba17ec529420b90c224d40a080e501c216440d58a61041614ec29e83890886084249ac8dd10c203940708591035624d41058f32926b06ac0b3900d03e923760d580270036055c46e820b0a6a219246ec027003621840ab852102a20394070859102be06ac0b38a610a7a11dc108898901c201cc0138cd503f226ca108c6a112c201d40398071062a05947b88f8b1f0e102c9d08a1b09f2219c25a87eb09ae4454108882c90c71a84857914690c306ac456886302cd0c6e4a68fe082bf0c6c0af88dd02ce218447ec8fd0355237618d815f10c206ac46e88fd83f222b246ec31b02be21840d586ab115707e44314861835626cc0b386ab13721e962bc899a82bf0c6c3d2899b06361e9443f893502be06ac35c86950af226e4359896b07220c545978fec8f4b057c0d587a50f8622542b9888e8f8707e40d547a582be1a042b881ab03f207cc91f88688dd7089c14343cf821e13f4297415f83560c6c1e7815f20610e064cd83c712ed057e18d83cf07021b5407086b901ca01c4037859102be0e44361cf7d02fe3ab20afc38106960d1c1e7831b0d2a06ac0f790eb1bd60b6407286d501c207e4463815f27aa26821e7c3810daa06ac18d868101ca038443f90eb078e21ec0f986b510d2229444785910f8648fc44a43818d720c6c1c083cf07221b0c7f6888e8d870e041e78695025a250450c8976879f1acc5034381863606ac1c086b306910e061e7831b03560d2434a81ab06360e0443a887f10f607cc18a8869227e04b49a543818d621ae41c88683004e006c7f6815108b60e043758677832e14461d983a488b707e449a43cf863603840d586b901ca01c42c583490d621acc1c88381126227047be438180ea01cc038806f1efa405c7f08ead0a4e05fc452895310f50d264dc81f911650c6e0d5845b06360d241c083cf140e287c45984f920ca30d441a81852152428c709898e879f1b0c1c08349063606ac22d86b907e21a54032851110c2223c35f90eb1bd620fc31882d9100a165c0f481f7099a033c3d28677068e0f3a33bc07500e617e435b451180ea01cc2888deb0c6217e40f790eb1bd60b6435c83f10d2a19dc35b834702be2efc46e415fa0ca07bc41a90a909f230d4297815f22d11446341851111291f0e34a867f0d7e37ac41b86310c661fcc45590590c43125c3104511a1d630d41e0818525f50e0636185650cee21521a5c6b90a750d261a486e724d90d2637d831b0696116c34a86770d0606ac0708027140206141a4819f07024bd42b689d5178227421c0c6bf106e1f843f990c513de4cd444a43498ace144218dc34b0356116c18d83810691149609d90be8a231bec33b92f48827045c087851087031acc2b886950d021afc41b87930fc20e0420986f50a4a006c01381650282221485f943d119d1bd64bb888f11aa1b7e18a946c88271a0c0708027033e42321c0c6b30df60ee41c0841312ee15cc4bd44138df61a541dc83810cee104c44789ef22ae4d944e844138ae6059444a43818cee4d321a4c1ab070222642b8834b08b61a54340923f11aa0d240fa831528da218a1a4c07300e20d221c0c45b0356419441b87e10af222642b8834b0cee1a0491f88fd0702435c4f6856510a90c6e2b881ab0d020c6c44c84130af215dc43145d38886148a2bbc1ef247e23f2209c31b113215c40d5868110c648fc0d581ef11a90e0609a886286370d2c22d831b0d6625dc18a86b113f61bec36a857107e21a5403a80710d7e4afc41e88350782204c3cc86f506aa18c412a841312a60e042e98f8c882707540a0866f07021354208845f0f861e941e843818d2a19fc03a80711ef2178430086df13f10c6e35986b1069606ac22d86950ae615dc1c08983142a0c5483292bf106a1e641aa841309ea0c6c4f1441385aa42a40a08531041e1c4c2099202870306ac2b9845b0ae20d2c34a83810d7e20d43cc90a90a6224ec18a835512a71774704493b8d2a1acc35f88370fc2) (ReplayFast.packedGroup 6 0xe3448b827704e61c2474f82bd1cf20a9443849178ba2025c04c8e97003a00bc74485fb22221a1c3b9911f122e39e4843824e922f026474b80952722389a384c0db005a0e1c0bc8e4f01323a5c04a827704e63a7c15e8e79054a24240b289168d5f037406d802d005e385c78086af1e520e3c1c6838702f209bc7278e890bae3b2c384802d003a05ec8788e368e13026474b820d059e036c01681791c9e025c73380951c4e026c761915d11063acc44e91811d8e07ec0d284d10e113ca604d809509793c067298efda5823ab652d862b1489394e53280df01b628dc2c88ec70af22812357d33b219e037c06e802f235a1abc32d826f1c933b2c2eb8e889c2f294406d802d285e261c45481791c9e05944ff4e138d9a1d8a704c6d10d9a111426185cf056a199a6f4c56b089e385c9334cd587620ac416f83a903b203b2664c3b117820a648f24bc18072067486e4bbf8132026c8ea4317877608f415d4131862e04c419a4b8385621c5255aca9b156a04ec535425b840e096a5b9c69d225e4e8a5b8c0fd2661194e329866095db2bb46f48b08965f1ad41be4ac58c8a4daa540c3a1276a37d2539c691077e482a529c3ed02e5108e2118555096528e632a85f492a31bdc4a88424946712b49d64a2d87220a12513c4e509ba4862510c1db2869287e35886550bed2866033806900da393a100c5950401285603380fb058e033a508c57526a1245627a86a1228e15e448a4a0d881a127498c843294030a6c1d383a30d0e049c9dc862693f716bca1f49f98f160bd24f7c11b023e15724f6c56d0a45278e1bf91f893b3190c90c498f8352263a4eac2d504b9238e2ec88e293a3135c9d749cf81e201fa4e0c38304d20a124dec1a303523c024d2c9a51dd926864d08ee0934b069479f49a1834a3cda4c7c1a31dfd25f6522892b045a25924bdc04100f925de08a818892e715040cf496b807a01f24b3c1df02ed2586048808f1df90bce10482a505e52566084866692a705ec77347bb8f761cd24a6cba114f607e45b34947954a2a842bc8aae92832dec5b9857516e124ee0298156926b05dc0ba80d5003e0222498c4db083a11d2471d22308c2237600888d5802e441a467c5791187230c0fc81f314e5230e56281ef16bd22f645e8d2d15a607bc5b648bd917a2e9c0f68b08917b07e40f98a80913318b431d489589b213342cb488589b2190243dc06900d60d5243ac74b0e1613eca134869895a3e02430c11902e9217e0ee8176878704e41e1485b8b821fc2401c64b0be91e8e26384ec8efb0ebc1a146fb8d3218cc36c46f5a5721b72375c56b09851b962d785f6880f0c341d6838f0dfe101a2edc0630f51174e9b490ca8b3301c486e8121007115de2ef85d72031032635190af2185031608184ec8033033406480c50031116e033918687ef00fc08881a301f20624a26807c87bf026417180ec879b133c207845e8637074c8e542118b52188a105c6450c4507a62b2910082831bec1dc815e803707a444781ab206205040f4888f00363fb20afc691241505060f4888f0416280c4a081f502be0394070807300e2084437d801b06361bcc2c583cd06fa521418989fb0d3244fca36813911aa27442b48140879b038407281f504221bec0af81e90416280c18d86f30b1625044bb869d0dea0ee42b48197074a19f497a431b94062504039806f07f60f7c4bb869d0dd6450200dc1f50df6009c00d815102ae4e2c9b2421184160c6c0fa4141828226f4039807106fa1a242e9420b83d225040a089bd111e07d40af81ab02ce14d44e8933b0dee15c437981f903de266c46a92c507ee25dc37288e313dd07a610581f503d2059c2b883cd0422057c0d58df108b508461e681650dee057c0b385710de60f040d585730d52050418a83530f361e4c3f09335042237c47c84211842214d44ea90bf269622f21e6c167035615cc0a08885112a084429a83cd0aee0ee44714577911221d44679402879b06ac2b9889510fe4d2c1a4c1f310d107a6105834703d221d44569065106e1e4c1a483912746089c039806f05110d2629d83cd0aca0d221e6c1f502be0394070858b1be10d261e681f483d314ec10581f50daa0d240f48577079b1a441e645778356039407085650a3e162c4a385731e650f3637d92f4871303ec03f41e983ea1b54105853b06921bec34883cd04160c540fa86d50a760d2437d81650d52057c0d59065257e20d41e0879921521bcc1aa857105aa428c29984fb028201c403781e903ee44fc0c08e531cae13242ec885e869305941a38141035601cc038806f07223fb422d8e491ed6148418a81f903d207dc7bb89b300864afc16a83d1237a1e8a105c1ab0692082c401934903e90d261a4857102ce0384072858b03ea06ac37d8389126221ec4c49065106e1f8499a81ef12e6230c3488565213d0e261c19338869307d40af8df103ea082c0d581f9269225aa18dd3490721083e37c86f2841707d49a4887a83eb057c0d5807300e2082c1c49065106a419c0fa8967228e0f0410793471261083e0fa81ab01ca03842c8820b0712259c832883520ce166418d41f584160e240af820f0aee07d40d586b901ca03842c883490af2176c6f583910c6249b21a4c98f11660e0c42d41f5835607d41c1877d0691216e0fc89b88efb15e46f5863129064d5a0fac1f5131e)))) (q (q (ReplayFast.packedGroup 6 0x2efc357802a8f832efc3e0862d03e61abc49047c183e628c204fc0dd00322efc06f865b005e09bc04f8e488def1bf437b409f8bb2027a37bc5a70d5a17ec6e69378857b1bdc15e45f5a676034400e85f48def026404b83ab074e1a0c34386cd0d8e0a042e545f58502022424985ce860309d49bc42bd977e296c505818b812a026496a401981ba034400e802f0032062c15e80890bea09bc37b8095003a026401781e70602093c399c3b1057d0c060f3896508ee22c4016801d145a0eb490088fb02a204d418046f7857a17d452880dd005e09bc13f83050506079c4be8fcd0bb23f222fac2bd148a02644fd89168a571a0c9b842bd8dfa037c06e82bd071a41c436386830d5a46b432d92570cc609fc19f42bd8dfa037c15e933b0d8e1ab48d6916c857b00740688089005a0af4a2e853512750af604c8283012a0a0415e827b003a034404484770a5614d449f452b803a00b40a880db02f20c0446288eb118222ec43688d9045a05947934301812a025c79c89a1134a1764888860d10321dea0d3cedf0b863baa0c5d42f21d226dc45881f9146d061e04c809707ca215a00cc18700323bf437b93ec830f006406e80db0132025c42b81e724fa0c948f19439210e1b3400e802f049e006404a809727da23ec4be8e5b034a387a00cc0190bea061c04f85d9147e069c0c5809b013218920d3c0dd01be036c04c8097034d027e06e80df01b6026404b809f034f196c07a8687208a0eaa04fc0dd005e09bc04d8e8b0132027c74885d50c4a29320c3c0dd005e09bc04d8099030e069c745809f1d2217548f58a4c834f036c01685d9130e069c0bc809b01324b044548a4d02ca396472241a78bb227fa0c3c1870bb228fc2ec92c1031718ac526418781ba00bc13780db005a061c0bc8e42830f0374017826f01363a2c26780951c42025c72e80991d021b5403680df01b6022c08a81cb030e3a3c3768e8705a2162c2a0818d0eba033c07b8e8c830f025c72e81cb01363a2c20784cf0a52150c2c387f90f96126a07ac09b0132189a04fce810c2a3a4200cc0dd01b6026404b8019013e03d434186b5208903d6399818701ea027c1e080190bea037406d8099012e062c3439045285e16bc2e8809b012a022c04c809714ca296c502852b0a523b3c7158e6d1d36133c207861503963b642f48e8f146e0b3c0d389aa83171ccc0c380f5013e00642fa80db003a00bc2fd818b06ce4ff418081e7273225f41278a050a5239f20c5c0990bf6027c00c80dd01b6025c0c54733813e006406e80db0136026404b87c10e66158a3e0c0191cfd1cce34086850d1217ec0c5c269208903d600c80df01b6164407a41878032061a07ac0f501b600b40b940f58ba217d404d80950062007404b8e3f1c363954728854309aa073c207849b0f9a1f3c891875d08c24c4423b847b1c5a39342908454813f00642fa806d013602540458099012e28e43998e951c9639fc7af80f51c7e386c7228e551ca2150c26a840f09360b442a187d10f9e1f4c3c2875d0e824c2c0c5809f00264eea0d3c06d01ee44920c3c0df01b6164a07ac73326b23a5472585d1012a00b404c809701ea38ac7368e9b05a21f043df911f0eb24a240c38e7d0342069c83d8e3a8f83026c767840f099e025c73680951c5601b4018801d08c211dc23d8ebf08aa148471d80450f8103d60e885d1013600c400e809909aa14a44178e9905a203d42328463081611dc75d8455258e27c207ac09b01323a6404a8e2909aa01b404587bf2246447c39d928901ea39ec13e8ea0905f174404a8097105e1efc3ac8e531c82387408a930a9ca7026404b8e5f022a394a720c5d1105e448c26a81d100da022c04b82d11c821cec07b8e6a9c97174404d80971d6a398c73f8e4b1c823ada74ac0db005a05e273fc0df01b61642720c1151c2d1cce35683870e6528e604c809710ae28e41048e41072139d618282bc9c83025c9904a398032299451c86b50e6528e64c68909041226da484c3c71d45006600c871a8e6709a42fd868706e91abe04c80972355082604c8097075a0e9a00cc6af00324cec52d809b01323a54754864b0c2a3ac20f3c099012e0ebc93a40198bea28e41ed87330daa174403680db005a026404b890900320e1c0f3827304ee05e472086ed0412397c7498e9d03860b3439f42098412396c73f81c305a61cfa720c013012e394c1048e5b1cfa385c7204e538132025c72f8e451d36385e417919d261524260f3827710e3025407980ff1c490066399840f099e01b406d8095005a026404b80191cbe388c43892f30dda17e474e82731cea09dc02381791d2639141668ff690e317441a3835d06be17e472286ed022a487474d40198e66103c26785d10032079e32585f8803301b406d8095005a026404b835d04e609dc0bc82bd03ce39847128e771c8e011c15481151fee21c448481650031079e04a81e7054e0a9470f41e790e2243c0f38f888e67026c04a80991c523a6470b8e5304e639ec9cc8277008e082415482bd1d4221c448781ed0e65394e04c809b1d32025c73485d101163a2c2fc82cf041a1bb48ee8ece9c2f026c04a921494731abc75649178c56296a384ce231cea0aac74946af8d6216bc51c45f58d5e1c2472986b10c96026474b809b1d863b2c2fa86150b5e296a384c6ad219e1ab404c8e97012a) (ReplayFast.packedGroup 6 0x442c38f807f007605cc092937c902b05e4981812324191e3e16681030f1e0bd42ea84c9102a208444c4815859a040c3c782f50baa11fc40a862f0c151e3e23f84c911461e3a454cee5059a040c24089d11dc222a4458c2731dcd22a677284810992040c76f804100fe1ca4451c7dd018922762648ef0912707040bb488d8d661be41f283af0de219146fd4317860a0c5a443c98f1e750a36815828c8ff30ec43fc48838fa22baa0c8c569032121f62b784ba90f34dcc752487181fa4c743d1486d88164a0a0acc05902b1219616b91968beb17d4160482fa24e13b240cc2d32529200e35686e58c861b9200ac01508bd1fe684381d907451f9e14d82be8fa350045d78b468f9f31345eb822d19ad1f06343861b20891e5e182822720511d3627b90c70a8d062e0c58ac521321622399c6a126e9062e37e865f0c8e459c333873303161d340ed947a8e9b2b142c485670e99143e60c850e8f07015c0444781890211e4760418b803a00c45df818b08a91d3625685610a3614e2399cac502ce21940d54709813218ac317892713f62492309c6cb097d0af60a682bc8c1309a414542bd877a15b481642918136026404b83a707561b4434485608033182400c86b903ce0a444ab86f7057a14fa148c60900320264300895b052227ec48346098032026c38486090dee49444518607110d1826304801d005a0cbc0d081510c2607bc00c809914622efc4fd8a250c0228aa309c1350c25182638486f70e12025404b8609036a15b429094648c130264475860913f618ac47a470986960062309c7090c263ce2384c09b012a025c8d88f408def15ac22794648beb007401785f48c130064477860111d517d6182824e869f1be432f42bd8136025422284bc81eb1a1407a40df81be036c04d80972861006600c80df013602547b284bc85230c14148401983ce17d41548019069e24ac15e8019069e27dc49542bd80320d3c15e45f580320d3c4b280db005a007445881790bea23ec0a88135012a025c0bf8f24869f0d3c2fac3b324010fe62418780869f00740168151069e24fc04a80970a6a060443683f9110d0d3e00e802d02a2025404b834f0932120c2fa8879110e14d4449888d113a435c3f387970c120e140f988828c1342fc43e45f581b6025401680970bea05cc4a2874d1e4a0e1c0b289328beb1bdc24180db012a00b404b81ed132a14d40b9899f13321d347928529266e0e1c4b6434f803a00b40a8886d11821bdc465834f0bea4fb21a7c86d01b600b404c809702f223143048315066a1e443ca87990fca0d3c1e083c707560e9c48086890da250eca2f818b11c24b44469434f80ee026c38480f902fe0d3c7988f2f1eaa0b3c26787048e131a9c0bf83528def036c0168385071e05e43a6460981323ce4795817f10d917d6366809e87f3120c24c418b81be036c963858a813f0c94a1c401980320fe45df818b013e037c04c809710ae0c940c393eb28660ea21fcc019013e50bc1828608857b2efc3168a5a8553026404b8325210d062e04f8c710031027e00c818b013e0aa413f937885530c34154937904e21f42154d3790e3609f437b898d136e2424532409f8032062c04c8097013e1f041d586fd0d061a1ca46409f803203742fa818b013e2efc01581e7057a00bc13780db005a00741f783f904fa054415489af11de07b445442a9812a026404b87cf0e12176474b8e79055238da384c0950132025c7408e731c620aa6154896f117518265df860887f300640c582bd01ba00bc137933b14a23a142ec8ea6813f00640c582bd0132025c10483f907b6027c1d445f5860a062a15ec099012e0af47078687210d0c063c993a2857b09fc141830d0b961a1c5df80dd01b6026404b83ab07de4cec304418b80322efc06e80db0132025c15e83010522062c2fa83db208a1a0c97786099416296a2fac29103ce0f0406e80db07de17d406e802f04de025404c898d12ca24ac52886a7062a28b4113828127461e443cc83510bb23fcc78e4499a6da2692148c09501321cca0c5c01903160c0438480dd005e09bc5df80db0136022c0168099012e05e44388499124a1e0c1488e9f1d423a4c7308e831c8e133c167820d0396441a148ca1900322efc2dd809b0116026404b82f1054e0a4472f8e991c8a18240e584cf29351e0e04d80950116026404b8e231c52389c70e8e251c42386c10684cf03964cba24cc0950f0612643e7ce270bb238823c1ce9f0bb23a0a24cca190136022c04c8097052217647408e8b1cba390c15382c7099e3fba148ca190136026404b8ec31d2e399c7448e4f059e083415381cb022a249c1488f890f0612643ae818c8e130374017830104de0af41e08019012a02640f3870907b625b449b89af062a1a9c0c58287121e089c19987910f320d442ec8e971c4e0a9c74f470986020af406e80db0132025c1f79045013f027c34192ef14a10c0615e801901ba036c3e787d103160c0438490e707dd1c261ed89b7121e4cec13987088fa3037406d8099012e4cf429586b120891f3e00c85a7057a037406d83f107de1ac44014709812a026438487cf1c3e0a9471247cf854e0aa473b42bd857a1f0600c8bbf14b61abc50542bd80320af410487c10dee26bc04f943b01be036c04c809707560e9c34486d128be162a3e0c0190f821f3c357895e8f9f)) (q (ReplayFast.packedGroup 6 0x5b670c80131dda03a406a849106f611b2014cef1020200a4770816d011e000c0068edd03ae076476d8ee902fe4d54909416d9de204040b680291dc2070430591971de60b5477488b701062756394890f8fba20ea0b6c5d100263bb40b68e190922004c77680e901aa11bc1bdc023011105b62e880131dda0704074837b02da11bc93d84151dde3bac049890e86f700a477082d504aa3ba445b89d506f505b62e880131dda07042468eeb0086116c049816c921f010c22d40139de2004c76d810103ae3b7404781c100523b8403581dd1dd20b540ef8ef3121e3864240897c921f00a4770806b1de2004c76d81010992075c76e808f0382077477482d50e761dd44f8890f068e24d24ffc47923c127c677880131db6075c76e808f038200a4770806b0202077477482d503be3bcc23b897c80273bc426480291dc201ac0e08101002614a477981e103b63ba476e929105aa0d34047873b2226448c3ba817f1c32243c23b84931dea46e4775490f80523b8406a929f13e1004e7788101099200a4770806b0382004c77481d91dba023c4ff890f0e76448c4a28462921f00a477082c91dca3bc4264810121b2243a4ffc029126e3b82009cef1099204040148ee105aa24dc009490f921e38624f8d1851dbd27568828082916f077445b486585ae2192305c0291dc207040ef81e11db64d84774416d92623bba05fc48b13a900a64518029038205fc76d8ee703ba075c0ef82771dd23b747798ef51dca023c05f8ef100ce122c2659002817f00a40bf8edb03be3bcc2ca8ef080533b9c13d860b13fe1d1c4f881c103ba07645058edb25223bb405f816d1dee00a494d4a0b838207740ec81e11db64a447908ef293ff1c7c4ff88a2940b0b3417b49ff9dea069c07480fb2436020c775848313ef3d9477649f191623b7c0d389a11c3201041a380fb00f61c7c3a3860b06f707740ec837b1db518e631c8ee893ab132c22d48b782fe3b6a3c5c52908c502fe3c580bf02fe228e4d08e188f17268470c817f0c15069e2be8ee4817f26840f08ef309b2076476e808f038203a470c80f9034e02fc77a437b86f63b72305ce1901f23ba42be8ee510661e2c458872322e63b7a2bec2771dcd069e855857d1dd902fe07480e71c3202fc16982d9059a3b8c7748ee5043607740ec81e11db63b749488ef302fe09c476f804100f6443438f8727068e1d1c40b826f1e4617447768f651dd6069c244860a8afb023c8b780431eca3baa200c075003203b494982e905be3b8c7708ee50122083420080fb11464cba1b3c2d7098a138426d863f1de63bc4777848b01fa20842be84f0854b03f422d402984363b8c1098edf005e00a41b385f1054a22dc776436784363b8c1098edf006e00bc01489d11dda14a4779907706ce042a4e8c4e308e926be0ee81789357120c2ec9094934b09e44848ee4934309ec77349958d7214f22a9c5530c19255e23b848908de10547754845881a013a200c0190bb2175c776918d1ded097e1718ee301220b7477282eb1dee01a416280eb01ce040c26687410e721eac3ac863b0c7e185436a86d71dde3bcc2c985410ab23b74948818c80270744034834d08021cec89a87750026097a200c00d001e10022f7c98d04050d5e76d836b1dd10a9604885f11dda01b407780d901aa035c06883571c3225b47788ee509920b1c15289570f0d0d5e2f88eed1dea03bc020848300fe0d5c38f42f5858e0bd21abcef106ae13242668eed0be23bda1abcef101de036406a80410ba202446ff89951dda0d5c42282d105a63ba477b85e90bde268476d852912b63bca4d0c36b02f2267e091922a908b019c42288071db6070c0e38edd1dd20dac94049959de203640208ef5091624942e882270e4e205c77a848b0c163d940d3497ba20601fa1b3cef1133e03bc0848e191de22654770809101b2035c6ff897b1dda2684137884505a23ba41b3836d20d525ee0848e1902fe071404880671de203bc06c80d509024364294897b1de61c7c391880712be0b4c774895b1ded268601b80d908e9267e26384c913333bbc4988eec932b02440bf81c5059e47ec4229377068e132c2668ee71dd23bcc77b898f87f646024c6c17f1265261e294893292fb132c8bf496f83c2256a45dc8bb1dbd25b6037810901d925960e382cb100d257e04882d10e75256e37685908833106494543639dce0d8c76d4957838207140e18edb1dba04840b9494588fe3bd249fc461126f176477a493382f23b6a45bd077116d249e0098256924b03f403f492185963ba248bcee5121f0a0c77349098f1e3bd217ac2a505e9241e1b18ee6920341ac776442389ba108a31cc35d1dcd0e4e0358741220e1f4c00b84a0855f0e6c36a8393055e183c32b86391ded23d6048939291df005c7f848eb8ab2422a451c5d722221dec3d588eb0c1e185477788a3211523ae8ec88e1899a3bc246cc5d71182234e048808f1dc6232e1cf8edc918b183c31d48c1859201ac88391510f0e081410687fd05463b8c31d8393073e183c1cd8d9090cb175c44c88649147070c0e488a291770a0477348a39de6156476e48159de217441648899003201dc1778dff232e132426684cb1dda3bdc7798075021641dc77490391db6077c40a907e9133000c00792049043024c2639196902b119c00c85e70ba201d440a834713aa) (q (ReplayFast.packedGroup 6 0xb40138013072603b407781cd1dd20dac77081211dba0b3c26982ff1dda177c44942ff85fe1b5417b8ef7005a009c009839301da03bc1b58ee100d6048476e82cf006a11d42e881c30e7d0bfe17b8ef709a600b40138013072603b4077836b1dc2048476e82cf021a1ba44be42f780260734774836b1dc204840928123059e37fc35885510c1e0bdc345861b0f82443c77142f78d620e4c6ff80130242048c09281cd1dd215443208eef005a009c07680ef1dba0b3c086836f07de0fc417f8ee505ee1e243ac930b0ec1190630c861d0c821a2a2a8c6b1005a009c009839301da03bc0e68ee906d63b84092812302420b3c01a8dff27d617449068eed1dea23bc7778a2509661544a3e8ef1068e132423f84ed23060972477c02d004e004c1c980ed01de0734774836b1dc2048476e82cf099e224e0e1808f10960d1c42f46e980d6023c0e788928d6300b40138013072603b407781cd1dd20dac770806b02423b74047812502460b3c08680351bfe1ba4376868b1de6073c3588eef09a2224e067875d26151ac630c8a248c831ba41b79044872718e41c944a181f238621c9c1cd1dd20e4c773835f11250e4e262836b1dc201ac0908edd011e0b3c00f80cf22a21cec3ae90fd22460e4c77b864109b63bb477885df11de131406c846110461282320c1211dba023c16784c506d63b8403580cf0eba0e4c77b873b22460364086801f1dde4c2c77984e11dda3bc42ef840f23121184250ce1908ee02221c9c10d072507360908edd021a1904358875d039a0e4e27284df093d0736358875d0c8218e40908edd039a0f041b58ee1011e049409182cf0066004c6ff84a10ba2483477689211dc617cc483860f0c3a3bcc77784d50a860e4a490c1cd059e043401a820d11ea44440c684cf0ee61504777911f052b12cc3078294920f17cc32a859089431ac43ae86410c72048476e81cd06d63b840868035120e289c2508eef133247a483e44a1806a190451389d11dda18e40908edd011e0b3c0e6836b1dc201ac0918125120e1d043e991510f0a0f04019840f094217cc771820d277618b489c44a180d6004c6ff860f09421504515868b0c362482515c6e70b25289e320863902423b741b58ee1006a049448386b10eba043477983711dba2664512c4b30ace15724ccc06b0c1e1874490cc391dc5241e4e888d5913a3bb2358c6410c72048476e81cd06d63b84035808f024a048c1678dff019e3bc426484c71dda3bbc90689308c8318e477b86410d611c3646a84648d63048476e808f059e07341b58ee100d61ac48a887fd120e3bcc38688858bae3bd2386c6d7059e2214307870c920f1ac401a91f51dda259c1b58ee10bbe048476e808f059e073471c46b189ae134c4cc46419dee0dac770806b0242004c2e889070d621c3432084c509b225f2320c60f0ba23bdc76e81cd011e0b3c8a880cf0ffa1d7432086d71de6289c0e6810d002647a42c9470d82423b740e683c106d63b8409182cf00661c32483c5d11dee048476e81cd07820dac770812502460b3c0198dff0d1616bc386c5f31dc6238447a45f3a64e0a821b5c907024a048c0198dff04de0dac77685eb8bd617cc345436b824a048c019826f02423b74167836b0c730404778436b934238646ff85e91dee135c2e8808f1dea120c449870c859f0b141b589211dee00cc16786390c8609ba4f8c013063625f62c88ef28c730b3c2be8ee5059618e249fc0350be22742490c921059d0dae167836b1dee248616681a6893f3bcc1b8d30b1ddd05be1b8816e86d70b3c162810d0066127c27184e509be3bc47768ef31dde24841378347128a0dac76d852906360dc684283cc86d700cc16782c5124209bc6ff8121024a0dc41b58ee928f227c2490c49f09c63bb426f8eef081e13947798ef1059e03340868035003e009c0168dff0ba23bd423f84610f7e1d64819930b0bd204a476e449f805a0b14013801301da0b3c01a801f006637fc819849f0bd209bc32d830f07ca248477245e98bd2512a24fc035005a009c00f9033059e0b1408680330026049428481291db612cc76e8eef093e17442f88eed10ae385c8e08ef290af4c9c82083aa893f09bc32d83e52656215a167c2c5004e00b401980131dc20b241678ee51dc624fc24f91950541127e77082d51dd224fc16b8ef7093e1d864b78ef2893f3b841678ee305ae3bdc30e8eef0c1e0b54774839f1dba0334086854326161d843e9849e927f3b8416b8ef709be3bbc2718eed081e13947798ef1059e3b8c16a8ee9019a04341cf8edd26161d6c8918945127d1eae0ea889306be3ba23bdc1c912f90d9e2eb82d704b21dec3ee87ab06cd286601980131266174450c82651dc128660e28101040a00bc00982d7143202440498ee31dde0b6c10a84db1dbe25b470c825902fe442c38f917294330b5c2668101040a441a4f8c2d11dc522de41d8ef288df0b2407f84e3038a01ac24889f10ba211bc93d91d7081210547778ef31dd64a9c3da88b693e30b2407f820704b21dcc87e87b713e23bcc26593090126282e83f8eee93e3138c9d3846d1dd6102445bc04f1de9182e04891a482db474420a8013083a13842c585670981004e0b680131de200a62458ef480273bc4080802909963bcc009860b1c31004e7788029098e3bbc0098eed03af124483f40298052) (ReplayFast.packedGroup 6 0xb3c086802d00260b8431c82af12da3864778817f09923b9c85591131de60d1c1a6898f1dd10abe0038ef702423b6c0e5808f017a3bb403482cf098a137c27287411dde3bcc77887c7055d0a560038ef702423b6c0e5808f017a3bb403482cf1dca03fc17987410f8e0a5426f84e51dde3bcc77882af881e14a44a2845e852b3b9407f81211db6072c167808f00d20bcc3a087ff0e72447c0608ee1055e0d34774834704ea001c77b8185006a007c013802d002625bc77982ff1dc60b940608ee1041a02f477681211db614a40e582cf006a1b542c385410a860a5477742ff817a3bb40908edb0026001c77b8ee504ea0abc0608ee1069a3ba44b78ef30a5200b401380ed01fe072c167808f00d20bcc3a087ff0e721d64086803505fe1b542c385410a863bbc30e84b285ff30a430e837085e7048476d80c11dc20abc1a68ee9068e3b9413a80071dee061405e8eed006a007c013802d0026131426a84cf01da3bcc77786ed262a1874172d03320890abe05e8eed113a3b940b08ee901fe001c77b81211db6072c04780bd1dda0b3c0868013226a14a477984e512b5058607f82af02c109d607f80071dee030477081211db6072c05e8eed059e043401a801301d60bb41738ee91dc60d3413a8161031a135426785411de63bbc25986592275001e31c80bd1dda135c0608ee10bbe048476d81cb011e01a416791510e8243f43e382e505e63b942a88ff11c32005c003846502ca43d2179c1211db603047708ee7017a3bb426b81cb059e023c034915121fa177c13e93231dbd0b9605e8eed09ae048476d81cb059e023c0608ee10bbe212a060c639055e048476d81cb011e02f477682cf01823bdc773827b1dea38642ea917a8183023c0908edb03960b3c034818501820abc0679083017a3bb4086803300260bac137834706520c6c0958ef30a121b12157c0bd11a905b637681bc8183030477a416182423b6c04780690809030605e8eed113a18e42e881211db6072c04780bd1dda0b3c773827b22f6386205ec1211db601a40608dff06d602f477081611dba072c167808f0c7245443fe87390eb217c477b85d1021a00d400f8027005a004c81985eb0a12063431f863b05fe183c84586d50b26127a0b0c127025217aa05ec16d1c320dac2e882f302423b6c01a834d055e3ba405e81d3039605847798edd09c20e7c771911122161c7c3c442af806a048476d82f3069a3ba4167836b0ba203040b68e1905ca0d1c0098ee707263b941fd8ef102020fbc03488f51dc60e7c76e808f220e465c8a8820708ee1ff476f82af08d90e4e1b585e709c60b3c07f80c10ba205b470c88f51dc6048476d82f3069a3ba401a839f1dba11b404783928bcf0b3c07f80c106d6174447a8ee302423b6c179834d1dd23bdc460808f11950b9616f82e51dca3b8c07f88f482db0bcc0908edb10ca1f041b580c102423b6c0e28ef1020217446ff8ee705060a047728edf1dea4b9446c808f1dee3b742f685e7216d03060608e1905e6048476d816d10cb3ba41a687c193423b820b6c0c11c321314013802d002605b407682ed11c23bda0b6c08702da1de677884cb1de503060908edb02fe1de406084c5006a1e26041847708d91de603b84c505e60d1c0908edb0e3e442c77884cd09963bdc77987791dc20d343c48ee91dce263c085478986d6174417981211db6009c009834d22223ba49498ee286d700d41b584748e9f1c9404146e9873e3b8a200c2cf20b63b8c048845a86d70bcc1a381211db600d401980eb098a1384271826f1de63bc477b8ee103a6040423884770922100470c42f382423b6c03482cf006a0bcc26284e109b63bcc7778ef103a6024c08087410fba0dac23884770f450dae17984e11de6048476d84c503a63bc4080810d059e136c7778093226a01a43a087dd22a21ff42718ef701b2007c2e884690112386477a848b09e215e431f42f3806a11b437490830e4a124470c836b1dc21d3c772848d05e63baa3bcc4cd127e3bda3a7c02d002646821b5c4911c321ba484187250e9e43f423b82cf07121de477280c106d51de623b82cf0ef201fa1c4c3890ef3001c12b46e98dd21de217bc2f71ded1de60908edb021a05ac248876182fe386239fc89910950dae0908edb00d20b3c01a873f05ba0b7c16d8ee11dd23b8c0e8809106d618e439d473f82423b6c167810d004e00b400980ed12da03bc7788e1902fe07140b591132106000c392802900f91ba609081c51db51ac62be8ee08c8305fc3bc436b8eea470c95442ff89c2136c77985431ddd0bce90d8ef484eb1d6c3ba820d039b0d3412b4121839a09d477b82e705da048488c4275839a09d4772812105be0b6c88c427584ea3bb41b58ee1039a03ac01a826708e909d61b58ee104ea386403381211dba07341748ee901fe0bfc04782cf09ae45443c683f301fe281213ac1cd06d63b8417482e31dc63ba41f980ff05e609d476f455181fe177c97288ba8803219477a436b91c201ac07f82ff02423b7404782cf22a21e341b588331dd10e4e23b919686d703fc46c8ef485ff04840e18edc85ef100477a41cd85ee3bdc47081211dba070c1b58ee105ee3bdc442836b1dc201ac0908edd011e0b3c016802700260e4c07680ef22a21ff4067875d039a3bbc17b8ef7021a00d40c68541118a12ca0e6c2f71dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c12c8ef7019a263c3c58ef284e3073c0358e1900ea3bb424180731dc203e41a382711dbe09f4773421980d638640e780751dda120c0398ee100e203e42958219068e1ad41bc827d1dbe09c612d804112f5086677381cf043201d403985f901c6004c4c783fb25e60fba10cc06b1c3201cc770807101f23b6c00380131dd252140e8898d26ed073e1498ef7003201ac70c8013052a086477085f905ae073c8cc80ed1dc6128416f809122223ba43ba8271017a3b6c0e8834d11c21cfa138c06b1c32122477593a711c24a947794219852a0a4c77b801900d63864009919304323bb41388edf01f20aba10cc00708d611a477882cf007608641358a18859f01ac70c8ef1091624943938817132a183214ac2950d610abe0358e190906010426280070026488403f8eef0e3e13743de8ef308c61e2c1b18986852b0a4c77b806b1c32004c16b81cf23323b8c250911122161c7c1578eed09ae0a52157c06b1c32255c0358e1900fe010c8e28eea839f0b5c0358e19098a18e414a8eed09c2136c7788ef31dde122c4108367039e07541068edd0dd23ba214ac4830e090a4e00c806b1c32004c1708ef101da040424584c509c6137c7768eef23121f143e390fd0e5248840208edf04e23b840358e19000e004c4d58083068e263213dc039082a10747758eef04ef12143d1406b922e3bc43e08007002601ac0b98eda80d70b2407f8ef5038a01ac77684c908fe238a035c1c5059201ac77a80ff04ee124413d91510f1a20cc7748ee711b20a0477b846f1dbd09ee2638a0a84ef024c0eb8eee84eb132423c91a684e73bdc2728ef300da0404262821304363b7c77182c70392182a12ecee501fe138c26d8ef71dde0974109821b1dbe0a4c771425d89b63bbc2708ef309c63bdc137816311460586245816082c7074c0ea835682c3019c04982cd098a4fda090d3a700523bac498804310e23bba00bd10b0f7a3fc400b9282821b0b2407f85d110423bbc40a8ef4818316a42e640bd800e004c0b94027802601cc1ef8ee30e4e1e3438f87c900ce0064076919305d60ba47728ef71dd203fc2698fb5140a0f2c40c4009a6ee3b82003cdff006a02f477680071dba049c0948009098a135c26a84cf1dee3bcc77785590966186434586e7206d002631c81211db607140048ee1004e3ba405e8eed126e002477080071dba0b3c47a86e8804f02f477681211db60024770834d004e3bdc0b08937059e00244258ee0804f04340048ee1017a3bb416785df109602f477680091dc2177c31880c11de6001c76e8035004e00b40098091012619e47718eef09ba156425980ed037a187c2ff410d80123b840608ef3000e3b7405e8eed006a004c075810d0122024c7718eef05ce15642598ef70b26187c2ef85ff0cf104360048ee102423b6c03482cf0e761dd40868ef705ce43e4771410d817a3bb416785df04b900260608ef300120b8c77182eb1dee024416782dd1dca03fc0908edb00d20ba477481d10e821f4c08680eb0026162a086c0071dba02f477685410ab220c4777400981823bcc0038edd0252049c0908edb059e0434013802d0066004c6ff86390012058c77b85e902c2139413780ed068e44d40e88ee90dda06740de41639de209cc70c80bd1dda15f445440099de2048476d800902c63bdc139876082c7048476d800902c605940608ef30c72001c76e8129024e02f47768069059e0434013802d0066004c6ff85e902c2139413780cf01da420c4f886ed0d660ddc13b827b021500267788639000e3b74094812702423b6c167810d006637fc0048e19038a09cc77b85e902c209bc1a3911284e702f44d28eec801302f477681211db63bc431c82cf021a00cc13981c5001109ce0608ef3000e3b7400980931dde13742ac858a801301a4889874122de0d1c3e3800904de174441140c181823b8413980ff034d09ce0038edd04e60a541a3803301823b84174826f073e3b8c04885d102423b6c0e980bd1dda14a403482cf021a445c3a087c70f1609d44a9429584e6048476d81d3017a3bb429480071dba0b3c0868639226a024437442738c723ba414a80bd1dda04340908edb04e60c6c3a887c70e96030477081d30a52001c76e812700d20b3c019913512be0044771846505c617440b0826f1dee0ddc35986d714110a5613980bd1dda04340908edb06361d443e380c11dc2074c29482cf04ee09d4772845f01fe004489a427381823b840908edb03a602f47768529059e0d1c2be8ee51dce03fc13d827304ea386476f804100fe1ca4200845b0f8e17447fd427584f63bd42418e18818309d477280bd1dda0abc77b85df02423b6c1678ee7018203e414a40c183a614a406042af855e05860038edd006a0582157c2751dca18e40908edb03a602f47768529059e043488b817f12a60a561418e1884eb03fc0908edb03a602f47768529059e24dc06041618122024c7718eef09be18740ce84b28183488c46e8464800f02f477681211db601a4167808f0396030477082e51dca0a5407f85d1000e3bcc29484d50e821f1c3864007817a3bb444e80071dee058477486ed005a0b947728275004e004c07f82af01da048476d81cb011e01a4167810d0e721d640c68541037905861728ee501823b840908edb069a0582172c0071dee030477081211db6072c04780bd1dda) (ReplayFast.packedGroup 6 0x12dc16042dd99a6378216bc4ad23d50b3e2db8078859321b426b8710855f012407981a52532062214ad2490b990a4e14d8e7484f748cc03191ec84e7191437842718a06513a136c6f905fa194a133d47111e2492421d926884bf4e8c860941e84bb19248ef425b87760c8c1a1425788a23f9a10dc6430cbe1b2c2614219877608f44f14213898612fc20b84b2841b00d4011815083a304ec3a641cf83b6462a0e6c5670d2651ba0e5c32501b9069e27c854882df0ef491b40dd876603720b5d0cb078e21046ac87b102c318c49e283f482bf0a6c4fd41218852174a06ed23f01ba3092086c62b1bbd03765108c7e81a707842c840cd8536189a065c0390b6e0a7c03c40bd829e0a3c0044079895a189a035c03920be10f44f6403b8d9612ea014c56d0166114426040278766057a00bc24126f1004e02991f6801f04048f9400780ba1ea2002c0051dc215f4035800e800b3b9c00382d51dd20b5c77b80051de20b2477280bd1db601ac70c817f01de004c76f91730e521f7477a848b002e263c45b4017800e3bd405e8edb00d638640bf800501de004c76f91730e3e442c16a8ee9019a03646ff834706c20d6412d89ab0ba22402009c007059209f4772400780d6001c007c10b0009001e0098007019602f476d800501de01ac70c88e11de23bdc265800f02fe3bcc7708ee7131e4ddc7744013800e032c05e8edb000a03bc0358e19068e004c3208ee080273bc4007c89d1dda01ac70c84cb099a3bcc77b85f10241002618f877c800f02f476d806b1c3205fc00388d3017a3b6c00281c51de203bc06c806b1c32019c40390f50e3e010c0418eeb090227da003c0bd1db60014077806b1c323ba40e8817f0012069c00280ef00d6386403380bd1db63ba40e8800f0e761dd4403871f002e03640138eeb000e3b841a6937710960e2477885d100f201c48e28eec800f005c05e8edb1dd207440358e1900ce0014077800f100e1c7c0138eeb002600ec0208edf0426001406b80d301a201ac70c800704de174401c87a9082a3bbc77688471de9004e00b80bd1db63ba40e8806b1c32019c00280ef001e001c009898d21e9009e0358e19008600a2007c0171dd202f476d8003001e009c76f80290e3e442c0e688b11dc100a600280ef00d638640038013131a01ea013cee9002e01ac70c808f1dba024c777800d000602f476d81d1000a03bc003801302fe0fcc8b1917303421c7c39293b90f421d1c3b68ef3104e17bc2bc83d0802f02f476d8ee903a2001407780d300d638640038347002e3b840138091012600347718eef043600a477585db1dbe05fc05fc16b220a45ca014c027001a000c1a380bd1db6074400280ef00d63864778848702fe4ad403e4027817a3b6c0e8800501de01ac70c8067100e1c7c778802702c63baa013c0bd1db607440358e19000a03bc06980d1000e37fc773835b06ca009c76f80410052116a013c2130831005e05e8edb1dd2074400280ef00d638649bb80bd1db601ac3b04005804e3bb4002801709c205847794017804e3bb40358e19000a02f476d81d11dd202fc00981cb1dba025c03a81d31de641dc17b40059de202fc0138eed00ea005c0028ee1059201ac70c80ff000e004c0e78ee3021a3bac021848702c6116c38f8093001e442c777825709b60d1c94980dd1dd104360e78ee3013202fc0138eed00ea005c0028ee1059201ac70c80ff00ce004c20a810d0e76024c77784db01da0b9c77b816f0ba2226423b907e82df001477088850cf104360138eed02de11b40b780bf004e3bb400b80051dc203fc27184db1dee3bbc04984710ba204344608ee8839f3bc405f80271dda005c0028ee1059201ac70c80ff00ce024410688f5255a1cec2e887850e46058c775841502de49ec98b8eef26663bda0b7c06b1c323bc439181631dd6009c2468eec82c7010c2438924821b02fc00b80051dc20b2407f80070026212c1a380dd869a24ca05fc779004e3bb49d38eeb1de201ac70c80cb004e3bb400b80051dc2131c2438eef021a24c2013cef1002e001477082c900d6386407f8481099224dc3824005802e0bbc0358e19000a0bac77b8ef1004e22a47764027817e001400b8ef105c63b8c07f806b1c323bd4245816304ce3b7c93d8026817f00141758ef7002e3bc426682e31dc602441748ee9058a037403980ff00d63864003801308ee058c76f821312123bb477a80bf1de604842e8826d02f23b6c0e8825e817f01ac70c8067000e075405f880700761f5413d4163808201fc393878d05e9009e109801700d6386400282e31dc60bac77b82c501d6037403980071dde1854013921b1dd6018c01c841508363bb431484830baa099c6b54005800a3bc20b0c2191dcd0016039801705de01ac70c80131dea006424580ed02c20974776878f1dee09cc27284df04de3bcc777834702c60d8c294816f079a00143e3872900e105860358e191dea005c003801304e23bb42f884e109b63bdc7798eef04d205e40e7816084e317440358e190916005c3c78ef709ca137c7798eef2312448c3ec883a84331eac0e7c1d31db5005e00b8ee480e3120449240179dea1ac400b80190026175c2ec8ef71dda0b84853401780d638640e7807100e601d476d80f91dc23bb4241821904e2260c1a68ee91dce09f476f8207008201fc38f87bd2216)) (q (ReplayFast.packedGroup 6 0x105e317841687730ee42b789fc858302dc16048a58c8a0d3a229d043207a150c7dc427b803616a42568627053e114c13d889288a7006c25685a90c4e0a7c434888921320e64229843f178122861d888c0911f11440654889803621a40ce925f095a0e7c1c4862520ee02a47fa487f85362794066486f89ca164242ec3b32699032e00d8869033a032a3e1c32d063e05423a1c1f315b1195600d912a81f7006c5c840bf81f602fa1a4c01b029246ea18cc11902e507d64cf81728357102c218401ba1d2006a0b3c3191059038e071834280e705344f640658aca49c200dc065025a06ac00d406583ea0d2400d8065111205340d5406583ea223c0328073114a1a640b341ab86920ecc0fa831f03560d0a31dc3b3271114ae08a852a88bf132422f452b8a820622037c093011e3d8a032c06511fa1d0c03741ab848a08f4450862f10dd04fe1c6853a81c71a2429140e1871a14f203ac3150d460f1ca0f884d109e1e4c3ce914d06a501ce039807500de06ac2fc86310a56019407180e10caa1d0c4568a0314ae04fc2d78a61288e0e444c483ef283e213c3f6863b14360ebc8a781ed11ed195603786550e870e3400d4655835601bc315807300ea14ac520865524e64b641c84381847a05ba0d5c1ab0e8601cc03a85f90c62281c6ac83c1290a0e020d5c74300e601d42fc863120ca20d483387c3072a06aa3e1c0650f8622ca3d2c31526011c6611387f08cab1a14340807500e617ea2ffc3bf24f101be0fa806f1112006c1a4814d28550d260fa81ab06920192037c50b00dd151e7a884290a8d01be037853a82cf059c35f41f58f8601920b3c71921ad01be032933b035622ac0b3406580ca26e437c806f135218bc3b1890a80df264403a806f249d04fe03a80730b5e19542ff40e5a68a1a1492f406590fe1e944d9899b0356068436a80e501c215e40fa8591065e04fc4cb814d20ca20fc40285791bd62ef416c81a110ba019446388950202071c4038f3326251e960d587a502cd231e34b87a5212d21fe46381ab03de21fa462c29f0751230614d9265074e19f4343832503c21b4c88e92349177140483148b787421a2a3a2c7451daa3d6482448b19aca18b45fd4745a4721d14764486d889e15ac75e427387ca09ca19bcc7710da32020f5c1eb02760cda31fc08d01263c12266c4cd059a18fa454c3b107451dd634d8774814b131c27591270149228e82f8522913b13e468048998d16224e2848507007122161598a2c8fcf0ec43f3412b833a14240954277820609da441c099275121c6047912c90db32442bf8c7890cf308c6eb48658d22479a425d06120d2507a07ac0f528bd211e819927e906310dc314407b807e03e40c0807a8e770244163873a904f199c25f8107102d10ee37c92b68497092c466843a90470a6c10848218d12140c282941102dd206634186870bed205e25f8ff9097520566208c368fff113c70846dd8d3e15d436e47fda5924b42109c6d104251f4e0f887768fa3005c682424b849617223e2c7d111062e1c09a8c748f8318ac135424ba492092c2e747bb846208fc01c407f88ee01fa3d5cfa31f323d744128e5e8f532c043158b048f43341c3198d088f1f34d43158d3c8f174f7c6944789995618ac65642d185aa0b447e947858a2a34a45d181ed16090cde96483368f03048c4d7477d89f215fc2964779a82e372a3bac69d0d2e333a3b0c62b1b751d666698dce86e3070c1b843958d420e523a2c47f0f011d061d88a008e7f024450a473981f6020a062c4cd01891c9615e92008e2f133c90f4711899227fa139c6f904e51c362b589188e0b16bc50f46e981e225aa018c03d139d009601880248d6315949224653811a25822c7c4dd0b1d19061d9944086530ca4918463b8d42219a31cc01f22f1009600e80248c53159c9f34619875a3c2230ac6f9256118360548d768c17105420f85228be30eb486e428d851a0a2a0e7c559039d17be02f90c8880713442ca906f0806210a2f5c74b0eea249c90945e7823250322e6c55920f9161e173861d2459144e28990148afb052c0a2909c8a2b14540f781f916d11456a298ace84d709ac63085151919151e2a3849710f915ee22784410b921a142d689ed289251821e7c79d06a105f61d0817d206509ae1358b43191a07bc555426ba7b200aa09fc4f50d361afc41b8835107e1f84854880521ae424429783cf0b2e01340e2817b027e04043a291b6839714040e5422584d608922a8c299075115262228e108a2b07e455544e9889e4bb2271c2e920b60e8a26dc62b0e2d06be0e481ae89af343409d8b6c89431acc1ba8a5306f1127e2d489850bf90d6e290835a88df0944177828488d705941aa446584a2424a231c29f0449116e7b5817f1d090ba6174826e883707641f744178c562ffa202c1a325a110063f0851510590fee26484ec87ef012421887bb01450f7e03c868510d10b2603682c887a315b49ad4389a256189a1bbc1e10dda0ddc1c484e5032e164a1e6c4c921b10e4e0e281fe87130ecc0dd43778ad24c121b8c18107ed0dae09a813916b90d9e37e93fe86c713a42bd89c886c311142e7435b80c2506422a4359a41211b21abc0210066054a18dc95901110bfe2618567096612f217bc4d1253901c603884c920ad0bd639e93eb07450bce08d819e85cb1b2c96d42e38c4e) (ReplayFast.packedGroup 6 0xcee1fc833b1d721214762437d8c620df24e8c62d04d5219e83088410f62212c26c8b0d069f0724894410d821a219c1a5834f1329110608c916a869f11249e786f9069e173c22089d120d9272637c8762938333340a9486da7f603b21bac56d10da173c0a283749367419c1ca49af91e2091c01c437588821a3c00c85c90d0a19fc1ba443f8d6a4bb42d38269087e3032433c6b9021a219c4ca42db85420b6c70549ab93a2197a433c445281e0d848f694571c2226142d587e9056a00642bd853a8fd312f417f84c309be272a15ac0b9056a50da3d4c94d03da07cc581477d80722464325c43f0b9114ce5278d72839734bc3028cf4821b04340e584fd914a1acc37c83e510b2215c466410d839613f408685331ba21814124834b0df215ac92884430ec618ee498871d098514ce27e81cb114a1be4299863b175114ce0f983d509fa072c37c88a50a6518ee3b194748a6734c43b193d689fb072c45286010df204343b181fb8c5e18ac61d41cb8c961ea41a581fb1bae13f46d09065106a1df40e58dba89fb192c0fd83d51a4a51a45cf43cb927e0a1a0fdc64b07aa07ec4d98d3483f71ea432583cb09fa07e40fd8af089fb0f2c3d4864b068e07e44338af087971ea432583d51c1a0f5468889af13560f0441a863b0efa346a1e4c305205107ee2bc8699068e41945de89a1106a07ec1e083c9079618d42ea90a90efa18ec3f48533142613f488948678af21a648328bbd134220d40fd83c9079618d42ea90a90fd214cc0f984fd11d2444a40cc609102d1ea6325810d1ba20f5469781f91615192e08683d50c02192c6ed8d3903f22c52325c601021a0f543258d27160607b45d0862f0c5630b438d8dd88c971804086864b03f22bcc1929065177a0f040f98a7b076618ec0d38afa8c9718041ea810d159a344c3258697064a18041ea810d13ca432c5de8b6707820ecc31d81a71a391e3e44985628e370c1414d844c8c9718bc62f821917d90ffe00c88e10ccd0f561d683d507fd18e64338dba8c1303546bc45f98d22235449244f385320aea1f0c3e107c603b226dcd251422346a22bc14f09e50fb620a8bb487d716440ed856087bb3dec0bf8eaa8707159c7fa855b0152224a1bec2ef0cc10dd62f7852282c3018c942410d82c2043413486b507060c3451489c10c1201541ba83b5049d058613480190c964bcc38d83ed07d617e427093b301d9043608681610d6a09a4372837d278d058608681610d6a09a4372837d04d618ac63d416182c204341ee86b504d21b941be87c087bb32641bec37f0c71043608686b504d21b941be8d110c5634521bec37d021a1ad413486e50f160586134816086fb043435a82690dca1e3a0b0d0cb106a42a48338697177a0e542bc83c109b5043608690cb10821ec41be83c102c235621bec3dd06fa230c5c581ed15dd0df686588352152419c34b86b504d21b9435c837d139214ec34887a908ae0c94597868b264a4e0222bc69720ce42a44e482690d6a507440c8457165e30240ae93250a6614c42b8867303d251b45ca49c984d20e542bc84db8c62507440c8457165e0574299410d8d6a09a437289c9021a1ad413486e503f2136a4e4cdd7136707e458844db8c562c621eec6b504d227221bcc4db13650dd6019832706ea0f741bc49f18c5e2a324f2c1350b82518a4e7c56d0d122404225924a8efb15fc34d906721524d442ea877c89e7051c01c437d8d6a13cc3428689288e0df422b815d0a6127261928511264a0df24dcc3c117790f761ee8172936750245f549af9a6a2ef468849aba19634d231cd081048608641d78693064a006435a826906f218e407d89372412511a4d4c11906f126962b584ba86530ca4a0949a18af237aa4cfc3b12901266e847942b1333046c0a94997895600ea4c8c3d7122d263e318822704bd26361db886492c315d418a9467109225844264405880a49ba410c62f18050af615e882093130efc05b856f0375218e0b2886290af0c940ef81db10ae0df2124c2490a7a2b144554249876209224c3c62f1511260e1d8886492fb1be443242498df2219429c42378c5e2fd2071c3bb0a46038c2828503049208dc01c497b858e3f4a4b7d429217d25ae18f838092c31e4c2e0833292b718b4544495984ca4cb2160c3bf0581255e144828512a7042404442718d0a09c24a2c1d903710d0e1ab8342914718ac67c401b8036228a441c01b1105226600d88989127006c44945ef803617ba410c01b10411eee00d87ba8497006c12545f1803617c2423c01b108d15f600d857c8af7006c2bd417d803605f249fc01b233d0e2600d8388852b006c14a425b8036096a49bc01b2139097600d825c800f006c0034419803610622edc01b0bb501ae00d806a9267006c66a492780363322492c01b26f9248600d8bc09233006c924491780364792485c01b2479099e00d82668c83006c320490980364e721ebc01b07ad0c8e00d8322920f006c87f49018036401247ec01b282123de00d903291eb006c86e48ef80364a4a471c01b242d238600d919491bb006c83b48d9803641e2076c01b01d900e600d803891ab006c82f48d399362b6a466c6f90d660f9442c863b273e1bc2465d3972669231ea178cb28d4b13d4352859b25bd2306a178cb6916718bc5dd48b19ace18bc60048ad8c8a1be49ff48ab9162))) (q (q (ReplayFast.packedGroup 6 0x19523c0c0611381054e01a802302a51dd618f80091b2201844cc47458c5a2a5a101c0f904050cee19d87448ee74a7c044814f0689144e289877326de3aaa386c69303ce0c7ca15870d0d0e16c42d9834188ae0d02212d1d7254210923b9d36308f23a9239ed01b1fca1764813470d8a3a1a2a2fac93f0ccd113640786bc841f1acc10742eb85d61bc21e2c099012a17d415f43538c82113401c4169878a05a41a946f7927e1992103ca93040d13ce01b83050f760ec427945f3948e17f22c6c1ef17d113ee83e815a86d729b41b58ac288d3052c0a28918889b064c4a28846884f18bc5dc43e78be60eaa071c62d150501ce1a5807309f6265407184491c2201cc213844d07ce07b43168a84889b038c4ca84491c2200aa213c62d179d038e03984fb01c601cc31582bd957204be0fc8cd681c71e24039c58d0af616344ca842708d207ec35d80e300e604bc22185a10ada0af2039c44300e50af637b844c81c71634071802a80e70af403940e38b1a2654213846903f61aec41b8793077e1c94071896f04d5038e1df80e28b1b26541ff84491c221e142c6862d12711636224858d0b9e089c3f883bba7ea0eea097c1fb0d7620d4386862b0cf22c2c0978c928e1b18ac6d54707889e173a37bc8370f2620d44d894a8825f1fc40978b8e87cf0f9c5a443f987f251ac7068d248c9b043497b4199805a0662325c3e310ad08060808200879b03e41e6463f876221fa31dc2491ad116ae2d5864a8c53023c31f45fb86d21e02281c5030e190e5e1cf8a80822f045c43a417d872e05f22dcc095126501c624080708b4b03fc4b2400f8392003a148c291124108060e482008b3343442cc457b8dee15ea28ad0d1122d109e21389950897112c01544fb995a2af40fc8cda889b506c225c443268501ae0c9806a825f012c3cc831510f604ba213c6b90a76265453e83ff8f0a18ac1fc946b1c1a1e2a1fccb6514f207e45cf43e796a207e453543bb94d22cfa18bc3b1062d0d5e0c988fc860702bc1814355884e1a042fd43178ff22caa12cc3e907ce238a103c89d19fd04be097879902ca42ec1aa820705aa09643b987070b4a13ec389426d8d9a0aea118c23111a9096e5888ab9078e2b2a118c29912b1038e2b6814d01c6112c21c823d120d07ee0fd82310776096c4be899503f6096c1fc8231060a0c5c928866328aa1cf211fc4490b9d08c64ca81fb07f2006435c810d04b60c149ec8e130cce0d5c37c826d047e08c41ff88d50d9611342dc8691065a36b226dc1d922390fe64ca825b088607ec1fc823d1c2615ac9758317098602d418286630c624d0c08693cf0eea43a453e8019053200e435f8629106a419c45e8deb09b618ac6ce8515185e36921fcc99528b607ec182825b24a2515400c856b0886130c05780ed016a4f3c709856b02b60fe447b8a20889b054401c843900350ffe78383050ec6113433194550df21cf212dc99504b607ec9a184370ade006418285ff07fe1eea306c95d0c7112ce0ef81dd0de50ffe1df8193065a421c15981ba86af0c1400b824127b209b2173c32d1c0d09b6516905b0575096e0fd8995021a006412d80d701aa03641ff93d90d961be41f7860d015e130c25f8437124e12ca12dc10d04da03a407581fb132a18549ec83ef060a1d8ca2a86cb097612fc21b844705ce006418b823d04b60c8c1ab8153023617ca173c1fb060a198c3268e13021a03a4075861527b20fbc35c8019122e416c442426d83f627240fd8305132a198c3b186cd0d961b2400c826d062e08f439e82e7058603b405a831f0012054c510811b006a047c51285e90976124c143426d83f60c144ca86630ec61b3400c826d132a07ec87483050cc618c43b186cb00321e3c118823f0c751e3e086899503f643a435c83050cc618c43b186cd0d96006451682c304ca02d431dc8bd1ab237ac1e085710332056c8d480388687066c3c7429783360a5c2af868914410a5e0cd856084db4fac32d873d0332039c1d388a9033e20c40be426782b612fa0ccc3b1006a007c48b88f5052e066407641fb805607ec1a18379132907ee0fd89950c76185437c801904ce23c413682a110da0cb41f48199075518ee01589df03f60ebc37c80190cce185449f83e90c764e1a17fc4bd05fe1254254908a93bf51fca1294988c770b6c10a832088d31a644fb41fb805607ea1bcc56b088618ec92841fb868626541bc846903f6180462841fb83f6379a1bcd0e9021a0d0c4ca846906f11fa60ce925a82570cb409544698032099c1b08445006a1fa415ac05b05690ef61de8243046611a21dec3bd240e0d140a4832288d30ef41a483230681119e21b846709290d0e015834286f3277c1bc434388d24b649e7834293bf05ac4ef4343868604344ff89df02d622f24ffc34306f1277e4ef8bd90c562f6a4efc62d0c5e338a20dc31f075e42044ef841b211d277e18f83af210248b41d1499180be00e21a1c3b508d10c86190834288d32654a078468875b0eb44c84469932a4f3c4ef856b088649442618715092a11a484580650a0243cc02c943d0b2227ba4efd499283627fc3f889df0b8248a24efc9ff13be506a4ffc10d284a2d4c4fec62f163927de34d869d199506e61df819303710dd6227837493cb32e43168bd089b735649a884db078e257466b43f9887a12ec314858902b5) (ReplayFast.packedGroup 6 0x2f6030831f075e0ed405e864905f20fbc14f861d075e079c1da856f10fa111c21b814306a504a635b9306817b079c81a856f028600241ab81b680c304fc1da814f017a0a3403040bd863e0ebc17a80eb01d2245c26f84e5108e00cc358832080c3053c18f83af076a19241f7861b00c202f409483b502a60e340a78649075e0c7c1f7861b00c202f430e813f20b62594349856b23de086c19e828107f218bc61e8a971802180c3c740bd876a0ebc18f83ef053e04fc0f38153071a1a4c05e8009048625ba094c153071a0ed41d78061027e053c18f864907de187414f905b0c622594349856b23de086c25d8817067a0a04121843d18420a441fc862f0252072c45e81471bd5072e3c781ed0396180467b414790fe158a094cb2d14ce18043c7406182a60e341da82f900c2002413e8243029e0ebc18f864907de186c30e829f0c62079c34986670d9600ec40b8429086e035461088fd24fe0a44094868b0d2a051c32783f90a6618bc54b81371661051e35f883707f21f8431781471ea2307c5f381f3164d051e3178bd3028e212c5f1406182a60e3403083b5067a04b40a783af063e19241f7861b0c3a04fc82d86310d26086c32e8da7217a12f421487810d2a14ca030c153076a0cf40a783af063e19241f7861d027e416c030821b850e199c38a861280c34394096864907de18741778da7097a10a40308345133249820a7c3af029e086c12285cf246608fc190877484370ed40a9838d067e054c10d8153029e002405e93b105f902f609f83b502a60e3405e892085fb00241da8153071a4ecc09f831f075e1a4c19084e3050e0bbc17e8da707de04b432f86cb102e130c30f842900c227044cc8695074a0f041a2831707f10d1635f883710821f843d8851707ea527218bc3450a2e4bfc31783f517e1053e09f831f075e079c0a983b52762053c122923311e20c5a0a7c153071a0ed40a7833e862f138c48b83170795053e0a9821b075e079c00482f925d6053c3c4829f206a115a1aacd91062e0bca118cad1128a2daa09fc153063e0e3409f8439070214ea09fd2d9076a04fc0398153071a0c7c1d781e70d26038421c823d060a098400482c3025a016433186310a7608c4975845712ba17a49068937050e0d5434580770d2a12a41fc86eb08ce18ac6f946eb8eaa381221cd2d9076a04fc0398153071a20521a4c4430dd50c5e07382a103b10be60a9838d0a7d04fe0f3815313f6190c0af829f01c24ecc10d8009027e054c321821b063e0e340b7853a843709f4331413f827e053c4ae80b9043504fe09f815281c303840a94261853208f418f83b5062e0be48d941498ae218c40724143863e0ebc0f38153076a0cf40a481430692195413041478c5e3042095c31f076a08f414d902905f20c5a05ec3b5075e0c7c4b281e7017a0024032812b087223f205ec501017a0c7c0f38153071a1a4c0a386551b590986231829f04c20fba490c31f075e079c3498147029e248432a81d9053e25be46a8dac92cb4a0493f81dd0749211e91683ee8eab213c3aa862b108e060a358c6b112410fbe1d183ef03b30e8c0ec83a892bb10e422b4959a0fe486248bc0eb064631f2423cceb02ca36da386c70d14fd1e3e423878f1c791b6e950865e82a70ebc0a9441b8d622bb218dc05706350a36122923282a70c7c0a981e7077a285c015828d20690c8e0759458851b0c8c0a9831f142e00ac0f383bd21020ed420d8649051a09740c783a90b0e1b0e2b791a88c9f361c68581f915d10a36043830f05190d562d88354879f1a8c36d83cf109d158e5648b09156e212c5834533868a145c3ef906708ce25646f644678db61b6459d8d990aea507c66e41cb8c0a181c0e58de71096338220dc6430c9e106a1a2cd87170a07cc685433f80e620520a9c467076a0cfc11e82450486054c18f942b025a26641d283c112fa259454c4153867e090c11e846702a60c7c4cd43438ac62e04512415392de2574191833f0486091411e8233076a119c0f3831f28560d1448b812d02a626640748a21074a0ea423a83c10dfa14cc1a1861d0cbd14ce86786950dfa4a1c9b5906d04fe18c421486c30a6630744bec62f07f114ce29986da92df4d644ae496595162a4452a8a8c92bb119c29d49598c5e31124a2c1ef03da34aa19fc467067e1a0c867853a92732c3c3b9c62f152d119e1919081048608f411983b50d2614d40f3831f285623540a3846704fe198c3b9841b05b60bb41d147738caa190c6d64467a856420411981e708ae0c8c11e846706f11c3658381f315a10d1618f942b133249fa191c1e7068a14e419183b5063e106c84080d70ee60bf4119870d09c60a2a386c70d0d5a14f23a1c74315810d1611e9477068a4c6c08482c2864714e4840824304660c8c499c43d132e2192493cac70aea2b22490c19f24fd245e94091910749241e3d48acc8e8b1d1458b48e3a2b2372244ec4ab0c4d221626e862490ff2a642ba8a8e90eb4fe42ae47599d5e05fc7bf42dd99a60b743ac85731b7121b63158b0e868b4a7c04480530689215e2a18ed0908f06040bf8f3489334414a13447d893238bc23e89bd000a069479e480fa4f64c5c931478f82f6395a1a0c78f1d090c8e1918340898315ac26045d7901e175c2ec901a901f3f6c2ea8fe48f1f3f6c3c5c4811fbd1e2631186250136)) (q (ReplayFast.packedGroup 6 0xc6e21e84ab10f90bf6a2888a50766009447b828107dd020e8be8082816715bc059918e85f3093c10a91c6827f04fc1d982fd0d0a0be209fc56f076604fc7a982fc827f065c09f4309a06a188c14f803885fb12b461242f98ade12b49a28a33052e21ba173c4570c810ae6173851084b31e7c0a4c1491091012e004804a82d710a42e3404ba1d201cc452804b21d201cc0b586430b5e057c9a2866305de096415c885b066e214c63542b993fa18bc0f98bd684b343a4039816b02be012c12c885b084d09663178bce82d7012c30090e90b76096415c885b02d6327a15cccd903f2193212cc601003201cca28862f17da0ec414d806b062e0d5411ec32d0f75051e1d8829b052602d40578355012a23dc28a81d904b2051c0f1c4a70c4901ae1d8829b20520a4c1aa8095016a23dc28a83230635012e8748073009601ac37c83b105360ae48f583e9094e08f2035c04b21d201cc184806b0d2215ac17c815f21ca1af441a9067012e0f041b182fd03e6078c1779029044e2dcc5a78b590dba2d5217ec04b061201ac87482f906c601cc348856b012e0f040af90e50d7a20dc3c9838105fa32ba1c0c8490aea4f8c5b092d3124d0d8e87480730d2215ac04b83c102be439435e88370f260d8c0f182ef2052089c5b9833916a204d455b409785360d541d8899f245e0e9c8f7809686c701cc65482fd8f2e2dca17cc07318a61af441a884120ce057c66187b105f20ef40398c5905fa311a17cc3ad18b501ae18490e9009601cc2dd83b10536057c1e2835521ca1af441b88351082419c3d8838d00d610e49c78b7309ae089c098c293070602d447b406ba1d2439435e883520ce20dc3c983b1054601ac09881f3106a419c17c8b7d1bee2d3217cc83520ce20dc3f990e900e60be42ba84f718161a1c17542f9872e236c46f8b99283e4edc31b886682631af442087b1106a1e6483388370fc21e4c17c813106c60e0465f89db1b06507c93593b7161a07b431b86350afe3eea1b1c3970a4a35ea17cc6bd106e2d445ca8ba116fe2dcc2cd84f70b8a1002035c07300d60d8c2ba8a1105f221221b1c3631a050e363f987e121d2330c3d8807302be0e341d683bd83e62cd46fb8b3c875b0a8c640894b129e3134645941f276e2c3431b86350b0244a21c6cc5b18ae31642028b3686c732a42928b62861343a4025830900e50c5e14d83ee80d73404653852516c1012e8748073114a10dc025862f062d012e1d6856b21d210dc35e88370fe61e4c41a862f071a0ef4025844324a226c424b806b16e60c542de871280d72f5c9748bd4809743a435e88410f620ef441a879920ce20dc3c9846308ce4e3c5b983150262012c2de82290e2621ec1b1926b276e2c34a0f81f303a6136416680ff00d50d8e5f38be1121a2fa450884ff06c6258416c81af0fa5118e5eb8b1d03e62f3a1dec9e716350e362b5807301be14041c685b5111e42621d6c437075a521c87484370d7a20dc3f987e10f2618bc23183bd08ce279c292890317c5119e58f8b29164e2c6c1e3896088c701cc2b384ad1062426425f8817088e308408391cd0522115e14f8514886f1a5c34e8436875b1af441b87930c5e30445998bcd0a4a2f7a184c56701be0f2a183c30905361f9c1aa8307016a0eb4323877088732d641308cc4886f18bc5ef42eb94220bac97443cb895a033431f868511110ef658e8bd717a610145ea4397997a325c5a7438da68a497c318907286af0cac1ab4389864a0e0e91790db20510e0609d83390b8a1d9a1bfc139119509ee5df827a86af16dc231434d805e13ca0bec34d02f908962d9822486ab16d444e435387320e5a1a2c0091459045e0348116867b03441c14327801246fa164c47b05910c86080877a85ab0fc43d4417d85aa17aa04bc09702f90abe0e182ae8637041c2dc431797be2ccc5e686df15310ae614d874105710bf6a338a1105f30f04318899e85eb025c04d855e84e71acc13940a581ee0292175c6310c41098e131846285d31a1423489ec844b0c9c11242e3994245ac1b9428d83be07a20dcc56d007214840dc4281853e2422130c13b259a4f0c35d42458c8a0842121c3b105360b8a11fd23303f508ce48c88988433035482741e7a4f64c5c31241478cb2195c07640fb8d5203ea09fc4ad0ace21a42af86850dc24d1207dd177279903868f681fa815b0464a094009815a50bc0569071001102b61d7823f06fe434c10c831f03ce03841de802b206a12ac32392dd035a02b409f40e1847e0dfc10c888d075e278c121823321a60c7c0f380e106aa423c2b38893023603ec254814681c308fc1bf83af13c608cc86980e10a7508fe1d780090df2219429d423d8df2191496086f684630c6c143421b8fd614c20e5c021017105be068808882a7021c085414f84de0ba4175414d8d6a09a437241479032156a0a1c25d0c4504fe1f083a4825700e42588388817b07e405e412984fa10ea070c3af03ce24cc22b40bd83da2ca2035c91f0f0d01864a2823103f22e92004c3b500c204ac09f83af047a0c141618009063e02f40d6806a817b0184130823d0012079c05e8457027e0c7c0a9838d0d2603840949250817b018411e8009075e0c141618059025604fc18f83b5133201ae93f83a501d24fac331406180c200ac030831f03ce02f42b6816f029a06dc119824300d5) (q (ReplayFast.packedGroup 6 0x193419081631fbe132c0438e8502123f5416582c71fae3f4c05287d70f961cb42478fdd081e0bdc20a448f81de035c30e8f851f9248b4151839f091e029a20ec0770c9a035420e41639fca058c7ea81091d0a19347ef80d510761f6420ec7230dd20a2e22d81810c45058e046806d1fbe1934166832080f7041c082828a80173f7c7f084cb001601ec7ee841d1e2a041474280a50fb21c8c25b8162883b3f847ef84cb083a1cd43ee80a4883b3f84005807b1fba107406880871d0a04247ea82cd058e3f947e9861d21163e147ab85671f923d144f782151321123e0d28f9a855701dc32680d505561ba203dcfdf0996193406a80a50fb21f5c39187cb0e5a01ec7ea810702123c547428f570dd23d14155c31908b501ee3268fdf05960b1c7eb8fd300f63c542478fd900620aac742448fa0de150c20ac39f1f350aae06c8415091e11b203dc64d020a3a1439c807b08b6179c7a2416382c63f62005cfdf1fc2132c0058f15020a029474280671fbe132c32680ef0faa0aac438845b093b4c947cd42ab80ce1f643ea8723001e000c03e40a58c9a3f7c07784f0810f00f47ef84cb0c9a4c7a005c08d1fbe3f84265864d01ae195c3d9800f00ce00040058e8502123f540438fdd014a127415182ab054e183c7e4922d1fa5021e0338e85010e41fa32bc64d1fbe03bc3ea84ea8c9f3d1431e8fdc8c9b3f7c06c864d1fc612147b28fd88c9b3f7c7ed847f1fc519269928f6a8c7b06840d28f9b02363efa220c45b030211047a2462386323d12310cf571e8905c6742845b030205c47a2461b95ca07cc538461388522fba306d2cb093d17de0cb829b0bed182e09f802a8bff24fc8e6427184e2241a2f9c5f3176217fc69b81ed162517de45093828be7182c61e85f3093e17da2c7d3050b1e1892305c71b0be504ae0ce812a85d30ba42fe45ff987e17fc6c983d519ce36d43d28b128be737bc316862b187a17cc6f245ff801232722fbc62f1bc917ae27b813b27e117a62bc911b07291716004826a8b67103417b93e5014516c62908d9e8b5f18bc54144d98a82162222bc45717950f4e16c84d907a61b5c31e41bd9fea06f2237c22708dd169e6d9807286cf1ab436342438b52090c06043518d460d446c590c283d71e4c3f085a682df07ac0b790e919e105be1b38bf502de27246a945a7866a19cc642436786ce18b46a7436782de354c32283670b5e352a0b7c3671a9605bc6a685a70c6218cc6a785afa6d617f45b78d5106ce352c8f6844f192e34fa2d3c5a704be32cc0b7873306ce352c2d78d510bfa04345b786bd106e1e4c19c813515ad16be2d3825f118d169e0b78733044e16bc40482ef0b6217fc2d345b1855a2fd22d7c3c719660d9c6a5942f0bfa169e5b781f31a910df61c78a2886cf37f40b785bb0492354c3998d4d137e0d9c6a886010c5e2fd414d83c9060a089c3f3913116e60c4c659922f0ff202bc12e81e307c10d9e2dd82491aa643a4678942f0dfa32cc1e3836717ea08b412f837d239d0d9e1e4898f06cd08de1e0840483d70024633416f83d6352c0b786431bf907ae21f85a71c1e05bc3219379044e4bb42148cb300562dbc2748d3f0012319c18a81ea82df05bc4ec907f25e205bc2d78d4b246a08da2c3c5af12b250120b7c00918ce05bc6a881fb0b0e37f46a58db316e632ca2c3cd4f044e4de42c3416f9a9e05bc2c3c62b1a9505be0b78d53273233c4356800918ce169c00b8db30bee2fd46598251062a424c3cd87932746089c11693791a9505be4a88248803b00740b7457d91ee0eaa16acd5d03f233d20dfc1bf0376046c49d4271929a0b540f78d2684d3161c21b86b504e105861349447082a24fc0b08924884f15f44f642718d72161c21b82710ba2109c39283bf0e11109e34285b10b66109a138c271088610f4a274437a1d201ca138c69104d210dc344850104e2171492844378ada5194348868b086e14f22e2d1652335161e0a682fc888f08542e285b5088e016c25e84c30b0e272a2e2c9850b520b6a292c5250c1a36c22dec9ab09290e4600483908b733d0c8a540b3a5fa085416d80b3093e16d610a8009049d0336932868701990f6622285fc862f15e427a8395096a21343f0817b21ad0bb61d8868f079616a4411829b27a20d5428a88f705da49943fc831720c60f62175c837106a1fcc83382ea8b031acc2c94563898e210a1fdc47907f500563a387bd0a52135400a8f228a67010c04045258c1a238a28bcb09156e0f1c564447191862bba1bdc47308e203641bd44ff99f62de40f68ae0841b08340a8890113510ca6340832889e73f6c26a8fe089c750bc29e4449821a1e7a174c44905d2172226bc8f128ae1df2258c63304d511a62d4934488cf07b45c540ad8d6a02b2231cbb30276365a22bcc0f02762cc2149d3431e0e10a424b90b48287092467e40b1841a182a055c325060a1f9c9179265053602ac1f181430b6a064c32a87bb01620a4a0a9c0af02a510e61068502886f501c4e743bd894e21f2194c6850d120ca2146d325051a0ef2213d44912111016192922e880326cc3ef43bd8aca0ef21f7c32507ca48ba1a6c34d00710ef62808874875b017c12740ad815a522a1d3c4a707c1098e1928262872f1394331438d860a1f9a1c0c3b31bc60c6c173436389561b0a17ed0e900e6012c1a58de305fa) (ReplayFast.packedGroup 6 0xc4016801f011211dc2488fdf1fc63f6c080840b008e3f6c03684c90002077c4b3810d00a223744418fd722123f4a028cfdb1fca175c2a99282808f0004018801f011212447ed806d1fbe13240808477024a00d40168033001e3f647cd8f450222068c0e1808f1c2a3f842ca81091e2a011c7eb81dd10be0dbc8ed80511faa0a149fb82c7059a3f4c7f282b3214901467f08001003e02247f18009005a003c7ec8f4504fe0b7c4b68fc90b8601447f3836125f1014600f8089184e09fc1b091ff0c71011e04783c1200644247ea8fd30c822e0a018c001001e3f647cd8f450222068c0e1808f1c2a45ac7f0803108ee12447ef8fe31fb613cc0808595003201b40848f1500a205cc0ba81dd06523f5c80191091faa3f4c13f8b831f920a540c885c3041e1492018d16b1fc23d14000800f1fb201347cd81a3253e4c6c0448f15036a008c07985b31fba3f8c7e4916b1fb238542e1817302ea41fc07483291fb6289423d80c116e9003e249805712ae09fc609400b823245ac0038e850012046449d8fe103d204640038e8500a60004004893b011204b40ae81750a6a3f8c08681831fbe0b743a9859509421e4c92c8c8e800f01dc0c0845b1e8a04640858fe1000e002c0ba8173264a02b40748f9b238a24c47ec8fdd0a86100c7ef400b800e01dc0c08f4508b6046407c8fdb00163e6c0078031007a142c2908fd925ce102c004815100b23c540d283f6807b00240aa403183ba1442007c0770515002e03b932508b5001e03b81811e8a116c19288608003034406a800b0d06000478a81051d0a003c0d08007030205c47a2831d00b20832003c0011e2a041474280071fc23f7c32689d522e9003e000807b1e2900060038fe11fbe1654265864d01de023427587d70faa1f6c396876d006208040518001008e00f40078fc91d0a09fc7ea82f1014d00c60628f45014a03540d081a5006103167ef80071fc21654265864d01de01140d493e9014502962a080a5018a3e6c09181a51e29048e003800b0a8203140f48f9b014a06840d18f45023a0c7c0ac40c59fbe001c7f084cb001603541ce8fd707420c940ea8fd3018a3c5408281071d0a3f5439f859507e61db40b88202818b002c05281a107423f4c048839d1fae0b440038fe103aa03140b68e84818b3f7c0038fe10996193401e82a4814b01ec78a8fdf000e3f84265800b0c9a03bc06a8595039203147eb80a51ed604247ec81230b0a1fec3a58c950641048e0038fe101b214a47b28fda82134fa49de40c5800e3f840e48fdf0b2a002c07780d5018a07fc10083f31faa042422d812302e503160038fe11fbe1934487876e80f73f7c0038fe10996002c07780d5020a041c7428fd500ce01ec0528fd707e60b2c100876910e21272052c12306d205e203dcfdf000e3f842ca810501de3dac22d83930ed61c8c2204007801619347ef839b000e3f640628e85099a14cc021871f0e421d5c39681271f3601ec9de891d1e2a041c10c8fd50a820fcc0c48fd7022a0bda03dc0a500f5049e0038fd90c9a03142668e850a661c7c3d9816300163f7c06a8127033e4ee424740a5800e3f6432680c5099a3a14299871f0f66058c0058fdf01aa06940528f9b1fba049c0cf81f58a8241ba062c1630016041478a80c502db06a47a280530f8503160038fd91fbe041478a81091faa002c1cd864d277a1cac39a87570fba03147f281f50bf60e740b68f6b0a563e6a0facfdf020a3c540038fd9277a1cc43b681091faa058c005839b0d0e1a0c07780d51c2a3f5c1fe83f316be07f40fa82e31ed605945a441639946001e005839b0c9a3f7c07780071d0a042408280571faa3c5404693a709263f6c03684c9083a10541798f45036a011415380a10e56058c4038fd7059a0ddc7f24415800e3a1402b81051e2a107424981090016193427885fb1ed6105453744f19faa3f5c1fe8b5a883b002c0d081a503523e6c7a2831f0a4237e21cdc1c7038a3f5c17bc5fb1ed502960d480a4800f13c47b581c500ee1334033800b1fbe03bc9d38fdb09920bdc0838fd5083a1c8c39d8fd304420e6c049808f1fba3e6c09380068737002c03b93a71fb60bdc0838fd500ce13c47b581c51fbe132407784cd083a1c8c39d8fd30aaa0e6c7eb455580ee4e9c7ed82f7020e3f547ef84c9099a019c2d2871f088113c6005812322d5133600586870d06035470a81f508b5123e2a084cc854f002c34386830d123854153848e899b41bc7ee448f916e3f4a220ce85083b19348ba4415801605ec190cf4505e7002408e85b08557131c7ee40a58c7a3d12018c2f31f35002e01881090016182437c866680630aac78a8fdf014a3f6c26480311d090bde78a8e85007a107439787cd0432150407780d51eae028c38b864e8557002c32681051d0a042c8ba8fdf001602940838fd501b21c7c39387c90f1a3f8c4198fd701a61b543768fe50bae13320b1c3c107e616941fe89928217110474240a5814a01ee03d8f14814b002c9d3864d1fbe03bc0528fd502123a140b191211fca042c49887a31fb9042e04e800b1c2a483408584bc82c71f643eb87230e5a0aac310410b8aaa0862052c00b013a385406c82ef014a124408540a5a3ae0d642f68662806319347ef80ef252e00c2005c00b1fbe021e2ca8fe080173f840058fdb00f63c54046806d1fbe))))) (q (q (q (ReplayFast.packedGroup 6 0x18b46c280158c5e36042d489850bfa2dfc0f68ae480272b1499d838f1a062b944e4802b03da2dfa007c5690bed002e1e38808800f00042bb873c8003013478a80310002019c007400180023f7c2ca8101002a3f7426881c9012646bc0268f15008e3f6401880011fbe165408080151fba13440e48007009e002c1f68fe5059a0b4c7ea8fd3200206847e7400b8062013478a8fdb00164c6c1a0400b802a3f74207872322463f7c08080131e8a001c22f800b25c63a12027c0011fbe165408080151fba1f6483a40478062013478a80011fbe165400a8fdd000e0344007403180023f7c2ca80151fba001c0238fdb00623f6406884911d09011e23b804700623f62023c0151fba103c0008fdf0b2a0404268800701a213ac74287d90016448c22f403188ee013478a80011fbe1654080849300621f64053400fa6363a12005c0010ae2004c06e8529008d00060058fe1009e3f6c00080f71fb100067f080010016013c7ed800f0f163a12005cfe11fbe013c7ed800700263d140058e85007e03e403e87290fba00547ee84cf09d9013600980871e89002e000800f002a3f740278fdb099e103c0058fd9009a1f5c7ef81010f4501363db87cb00263d1402680151fba126c21985410b7609242c4400b801611dc00a8fdd009e3f6c20784cf00da004c7a280070002124c7ef8e851fc6040401f807d003200c438f875b0f7a11842eb88dd1fae071c4af8fd31106076c084400b809e3f6400a8fdd1fbe040423b8fdb1fc612540058f9b03b60fec3ec87d722461f2c13a906f0bae1504362400b803200547ee8fdf0202004c7a2804d081e133c0368093000204440d1800b1e2a02b413b912100f63f547f28fc905c2237442285c31fae1ed450691090e06183c7e9820505620a82056c04d081e1f643dc85bf086501ee00a8fdd04ee09fc7ea404f80263d1400393a71fb23f7c03d84911d0a2dc438f87570f66013c084407b89c211b420f91d7002a14f403d933b014b0fac2c4407b8d960d9a00ac0131e8a02947ef80ad1fc2165426580151fb6040407e907f09d6124403d8e84815b00547ed80131e8a41fc0568477092224c47cd8e8506e2150484587050b1102b60ed80c4802b3f7c0568fd902163e6c04781c3023a047c08180150136000416280ed03c23f5c16c82d105963f947ea861d0562072c150411f8026042c25c81b6823b11e4264806d190d042e0e781039fbe02b47ec8479099204040098f45000e3f8408181c90b2a07fc27581a30fb23e6c89180dd0e2100567ef80ad1fb211e4264810100263d1400384dd094a3f8408181c90b2a07fc27581a103461f547cd801528163daa084d1b51f35040e0568fd9000e1dac3918b711d0a040c0eb8fda82071da407e8007015a3f643b5872316e23a148918fe100261c4406e8015008f011c7b540fd815a3f6423b847920fe3f6a07bc47b1fc503ce23c84c91e4614a43a887c723c102b60098f45096e029678a80878352002a041c01f065a499405c400b81063f7c07b80131e8a011404e800b1fb6124483f8fdd098e028c39a87dd09de02949d38086814b124483f84bc80173f7c0098f45008a13240528fd908f2002a052c0a50107004c7a28045000e3a140418fdf015a3a12078c0ff23450376294864881a32dc48be8562818b138449888eb0ab21c142c940ad89163f8a053c4b7055613aa052c001001d020e37480f122bd01ee08080070105013e27081cf03b63f740fa858a80633a14003917080273f7c03d8477009e001c00080311d0a004c7ed800902aa24ec0d0811d023e04647b580a51fc214ec99d80dd0b1102960808595002a1da41c94031814a001c0188fd9009e06848f88f15036206cc4154031814a029c0188f6a814f01ec2468fdb09263a140808477009e001c1e685290a763f8499d874f0b1215040e281a10eba25dc0cb8f9a814b013c01e407b809e14e2028c74314dd013e7ef850b00023854290851d0a3e3f640528e8500263f6c7f1804f04ea175c2618051050a0adc8f740518002142c7ef851d0a423f6405380a51d0a004c28f8fe31fb6013c13a85d70a6a02b492884df0ba21c4400c906d0df20144418807a809f102c3df91230f6e1f640278fc904fe3f5408183fa815b0dd47088c42814b02940038e1501fa010c5b887210e521edc3ee81ab086210d47ed8409081a3f747f1809b126244842e18fe51f92483c2f685ee814f3f7c2908fd9014a142c003800128e63a140218b710e421edc0d584311fb6103483f8fdc814b000423c84871fb6004c742407b80be14740008e15051a3dac2948fe101a60dcc35b85ef03320c9a028c0070b122bb47f04031801200b608c85b0801703dc41780a2800f00040038e8500163dac0bd8f450026003c0298fdb1fb23f7c2058479099200240808fe3005a3e6c08a80311e2a069408493bd07ee0abc03d85950e6a1d347ea87dd04ed00c60058f6b02f63d140038e8500a600040078fd91fbe004c7ed840b08f20024080802d1f36045404784c9038a01a403d803100a2458203dc00b1ed605ec7a280071d0a00040078fd91fbe004c7ed840b08f204047f184c904fe3f2402787b90fb213b2028cfd5050a4fdc159897a806313b48e487d6805b046c0a88157034206b428583f71e29002e99280071d0a00047cd800b1e8a068c088800f1fb2) (ReplayFast.packedGroup 6 0x31405480a7015a16a46458645048a09cc4c2903520b6203c2e58129000d029e5e180c5014e47b405440c7a4ba17f2056cbc3015a03163178c88815b4f3c05392ec815327445e140a7978627442148c910d2e113c13d90ed1e59021e1f283251bea155c3d3407b84c2004a023c6fd088a503c0234067818e4f3202fc439009f005427d404d80ce2abc027805f155a0134553844f25da03845548217106a419c552804d154e2abc5508947134201ec37d8631154611a4135405f8dfa017c55389e90e0e19fc5ee86c680bf15ac02f94430b5d018e321858680bf2a7437e8691261a0eea027ca9f154a1b54550894709ea14e402786fd00be2a9c28786fd08ee13d4350887710e610ac217936b049a18c43f083950bd212d486b884f08261fb44f984c9020213b43ec874b0e1620a42cf816680bf2a8412687e1212210a497680470b9d013e5508aad009a2a9c0278aa90ba610a407091ed09624222027caad009a2a9c550812125d901363e085af009a019c557404da1d22a74027804d1092017c551857515490136300804c80bf43a435c8a9d009e052402f404d809a2aa202fcaad153a013c3cf405d87d2242a02dc3d519d500ee0048c6c802b021c00a86cd0012015401d805d00420c946c8805b0ab2056a02dc56700b612ea02ac087002a182c2b386f900a901762b380150df2037c04386cd0152135c37e8701067d00ee004805b002a017c01d405b810e005430585670df2016c02ac4ad1032015202dc56700b6018c02e84be80c7018c2b380150d9a016c00480870c1602a437c80df1fea205c08380d90cc630a449b80ad006e0cac132851511ce3d9405340ad810e016c00a860b0ace205c7fa81070df2037c36680a909ae198c614893701b20a5c37e87010d92224c0b0833e80c7159c00a86cd00b61be406f80870152135c305904100c616d42b38ff5102e1c54083828680c74104010806300ae3d0c143405b8012021c00a86cd0152159c37c80df09ae1bf438084a900be056c01085cd00b63642054c0330fd1029e02f80870c16159c053881680bf005437c86cd00be056a053c087002a182c2b386f90e023084a2382b50c12099a02fc56701be12b425284a90b9a034c47b83a480ab159c00a86f901be1b3425680a901ca0a5c14f833d04b90056043860b014e159c06e808700aa12b4054827b0b6a111c00a828f01e9016e192833e80ab038c07e8423014e021c2b380dd018a00542e684a5015a034436980f7064e017c02d806300aa0bfc83f947f08fa22aa056c215015903f604380fc81eb2edc25d40e3810e159c06e815b104d03162b380c505ea297426b40c5810e029c11a80ad0ace490c70480c50a0214e2062c5ab014e091c2b3924328be23dc26b819d1f020eac25280e2814f021c2b380a70d1e09ec2e594570d0a1a1c33f85ad015a517c119819d14ba3e041d584a503c217d2053c0a7018a02a62b384ad01ea0f7c16782d70c4e1894095819b0d0a09742ad80a9037903160628087005603f62b3882681ef056c04d86830756038e0f085fe818b159c05380dd02b6156406280d18d9e19f41d440c58ace217442a83fe814f159c05384ad01a2031206ec693269d03461cc85590da61a4c0ad40c5810e029c25680ad044608842548567018a108c068865f0dda1b9c1d286cf0d15034604380a7095a159c25480c5084602b41108021208212948b6887501a628840ef85f10d9e2cbc95980730d5a2052062c34302b619ec9a740ad8b720a82053cff50ace021c053885d102e029c2b386d3020e4732053cff50cf6309404385672842205a043c5670762021c0538297015a0c1406282c3057602bc4418664818b029c2b383b1015a1b4c92181cd010e03141598ff4818b0c1433e83b1078a0afc45480af11ba1982056c0a70ace1be406f8ff5010e031405b80b5015a4ed405240c5860a0e5c04340ad87623e0434485511125029e04383b10ace156425280ad014e031436940a7876219f41828a21264e0ea447780af014d031618280ad0952026c3dd83b1058609b405a8299007102b604384a9094a026c1d88033003e0cb41488a2111c2199c37c80d2810f159c17a80870ace297417a855b0a0e3fd405a834c814f0ec415f82c309860a642ed4087879600240ad407d826e04d4625407b8d36113c0708b23092e426a033c067087609ac37c876301c501b6452807280cf0c3454e88a504d60eec3158aa72846038a027c3c1078e101454d404d953a4f3c557814d15360f1c5528bbd1541011e333827f0b9241b421085bc80471a6422685e2802b00dc011824e8027005437e80130ec6301a018c6fd0ec500566c3801500620bf46c040319b0e005465f8013180e0024637803116e6089c1218d87002a10da018c013180e090411f4015802a362400989c9180d00560098c07002a36146c3810d0d2e455441e88352792204c83380311b0618cc91d844907824ca40098c0713ba35d46b99385033a092c6a040318d1e04348aa83250026301c1d889dd0d6a4de49769273047210642848d75034e35ea00acd8707aa340c0098c07021a27741f7829b080a36241e091550892210431887b10c4a0fd417787e7015e0e9a009c01321d2340a009c03107e2004c6c3801500e5004e0188cbf001231bc0098d890c5e18b46c08d852466263c9b54031a85e)) (q (ReplayFast.packedGroup 6 0x29240cf883701c5067e04780930fe6064600a8a130a96288a0c4c06702c20fc42d3416d82c2024c04890ef149218b44978a3b284607cc47f416380ce05841f8807307ca062433c8163106e206c033816107e201cc359820f1fa2192c31888cd02da23cc0f98a2e82db024c048816c8313019c0b083f1178a01ca0bcd0cb14910586874816082e726049d1895482e35054027416d8b42185a0b4c08f012624f4912894882cf508c015416380ce07ec3604161811e00544d18067134e30d44ce4159801224120a0c62f00a902ce00a88de80cf05040598067134e07b444d40b3816623940a0c0b300ce050446481f910d505060f9806702810526004893c828307bc440413b81160f2a094c009015102ce97e814114b228d400a8a1d016624a41d881291316023404883250276298c2ba829b080a163c05b8f1882834bf40598149125104ee97e812909fa262a059c2a325fa28d4094898b02762874015808f01260534139867914c61a7c2a585750fee214431786d9148618c4059923282770a8c3054129a5fa04a497e8a35028224a497e813b14b205263159423148504ee97e8067136a003c50e813b115a298a0a0c2a300560ecc97e8a3500ce26d4045808f012604fc2b78a1d0276298c0a08791216618bc9128a4305d227aa0a0d3ab26be290a09dc3c7011e024c2a5915328cd04de80483f31ff904d609c801282573f1c7d085df1f79041e2ef8f02820b022c0768347011e02443298fa5020a041c1af835d0f55019e00a813500ce22bc09a801500ce2874004896302b227ac0f792d711f1019e004808f02c204dc033888b0a6a224400584f90ae6456c3fa87ed21aa04aa033c13700ce04ec29a81488277024c047806720b2152c29c8a09028207bc46b40678dfe1fd43f681ef273219e40b1813b012613e42b9806721aa0e144b84163812614d44e9838500ce25d209dc9d3004e235a09bd2550276013409b83b9117d04ee049808f244a1fd43f192550dfe1a34961813b261a21aa0b0c6ff0d1a225c0f7930d11bd05260478093244a41644e94135802a28d450789f5011e0e140a4897f0d5637c42b88134829328ec1c2897f029227d20acc13924a90526047857f026b0bec44d412ba73219e2094c00912c502ce01580b30421033614d863f019a136c3124127986a41640c28497019904960f988be8113022408281ba80c30184386407d956a01f45a68139166902c6058846c81f719ac033854501f502f605e8a67150e07cc54840bd817a163458f41238c362b0a090c49f0055047e61f844f23da01ca08ed4290ecd044608686bc8213043436040518872113c02789a480170144004804d01be00240848adf00a201549198227009a002c3f88ae0801743a40848adf00a201545628ae30dfa2b04004942f009a2acc005863126d5014602890e9158101464c3811115c20ec41f892cb00a1044608e8111044e042456f862f07922a2208ec10915be180456e815f130d04462dd824915c60fc48aa883710161e4c004804d0c5e2a2419986710b8e10a49a1805082130424018895a80171a8c18a825f283e002c113884f05de173c3ce846504610426084810b8c560152084c1090c5a508c5444109801201345378ae102122b043808c970c5a2b544c68a8882130fc402841038d361aec41f8805164a15e40d786370c6a321c2cb41018fca19d207ec7fd217d02b632180ac81e3071c07840f7a81e10fa07ac5b704c5026604c828081c31aa40b440df89c6037602a80dd1696037c91985a923da089c214801513d232d42f58cb081bf279401893d900e632ea06ec5fd0dfa2e3202ac0dd1a86015467a83b518d2037c1c28cb701c24abc56d40e18f2a1f9406f805519ea0ed406e8d43077200548e992d11aad037e6b3805519ea0ed463480dd11a6350a02ac0dd1a8601545fd863b01c232dc192801501be355c07a8d67021a038c8448837181618b43c987e10fe60ebc1d991fd18d2474c26983390ece08ac50640f581c22302071c10d22a903866ae80e10c7601545fd8853055a00249298c6881bb30fc16a8ada80ab037467a805506fa359a02ac0dd19ea1c041d889c50c760c1c0fd915500aa009c6a18bc90cfa037c41a90670c76438460583c10cee355a02ac63b138a037467a830703f6455441b8793076a31a402a8cb7217e30fc8e940df81c2357206ec055196e18ec1e380311ace03746ae4055a85e359c06f83c12652061402a40e18c7615e40b740558c76043434b86bd106e1fcc02a80e1002a355a02ac63b076222ac02a8d57259e05ba070c10d0c760c9434b86bd034e05ba06fcd5d0c7603765de816e81a343a405440c587c21012054c0c5191603440af80a881a309ac9ed80c51916005c0544047808e0d82062c0c501ba034464740dd815207ec300829b13863222062c5d118b6031464880d1191e085c41a906701ba3134a0f8631015201cc41182fd191103762e880d1018a323c10b883520ce324406e826b2476005419b40dd8ba203440628c8f042e21043d8883520ce324462d80a90546252c4a780dd089243841fa86350c6e0d3a06ec2370151034601880a8818b2724054c0a7191e1bf40548ac525b6029c647804d285e313463c8c9118b60314640833709f22a52062c0a7191e1a3437e8c5b10ba0eea056c6ad0dfa452440140a79786) (q (ReplayFast.packedGroup 6 0x11c6824103958a3802023c0470a7103d630a86f901da242c33082df0de103c60ed83aa8167071c16580f10eda02ca079c6f927da14ec071c8a5001215ec02840038006040a06bc0030e1d033e00182c88197000c2d240c78006045a061c0030eed030600192a4817f000c39b40b38006033a054ce330009029e274844f1c2215ec1bc853c81430c8c069409397ce24b460f407b8d564bbc03d4091812207bc0f68d1881232b1c0f98af680f718ac562807a811f36ec046c1f915f1022e0fc800a80f736fc68f81f915f901c6602862f1af901be37c88a500e61acc1f281871fa2083c328864b0be9019e5cd8c971afd01968748d2315fe07e46e14059827207aa011c003038a043c64a91170e921d2c396876b01420bc40fe400da04a176480b4005800a43a45684005800a2c5c436800d001f1ffc2a4853e801b1d14002c00507661834587800d05361dca006c005178e24e2002c3f100c1000e0338003106e04240028003106e019c8328978800b000c41b906100cd000e00480050006058c033800d07de038c0078110801b0034113800502c605841f88011828e01aa006c011001a00143c9816302c20fc4033808b05da012c0b94011801a058c002829b02c20fc403386b9011a024405b83911e2d003600280030f26058c03383ef01c6044482e8968800b02cc006800300ce00143178011004619e434c8111023d008e00680050c5e13a4008c161144607cc474400f8d362822006c00d0ada1a440018067001e0ecc9b38178801f019c66082690cf100360b180670d72031a002c161123e07cc45c400380120014001807b120a058403386b90116029c317812505d22552002c0030fe6058c0b083f100ce00240548125001e250c0938948800704c4033832f00f61e4c0b1808d0122000c11393a3000a114422782f90b6a05a425b810d1e35001603d87930006089c19c812d0a060ccc339808b0ad604c429180650a0a26bc002400380f615ac0b181310f26000c22880c11362003425680058fe6023c0498004801b15ac3c9845113621fcc0478093098201640328005827618bc2a6891a800701ec0b18003095610f44d2400381161e4c03d8067029215ac098883d10261fcc40581630c1e023c049808d01ea19c4339831500460a7c46a80031bd2006c0b48429021a032c00680050662171c7888ef9142618741cf854f1e260f4c787400d8ad6022c0b18023053e006c0478093026e12dc7a083311f2d000e04581630292008c14f803911aa0c5400680c3011e024c09681450236046419c886901ae02e438a8da721e60364001806f1cd23eb40bf80be8007046408d869102c6019c0088003011e187430f84b724ce33340b486b50b0204344988679020e04ac07981051f8a3d9c7e08e710a5201c2079c66d0ce203cc2f2410782c2023c1b2836d1f5e0fcc7d440f3801a023c0958f5b1f3a39747cf817f01e504162ef8e671ec220947d540d78116058c14f803902361a440b083f100ce1ae4047808d0c523bfc30e861f07223c2c2fc8ccd0cf20d9449881071df5008e18a867102c6022c0ac810501ae194c08d86550072499c0118168820b058c045808f012602447d386270236195206bc1630116129c25b80c102d2008c01c8145023602e487983ab01ae04120b4c16d00cd056618a86710ad6019c0458de902b205a425b801b004605b617e898082d3024c0488fcb06623d1a0acc08d01223c3419880048047019c0868163011600cc1ab85b7044a0c2412886790c62008a07ac07b106a419c3c9816301160cd40968de902b21a1428288d506120a7c31880f502c6058403382fd1302507c1058a4882b3056403d41378116058c14f8039096e04dc0b0806701260e7c0c9900102d2043480383f3205d04de0b0808f01263ec41cf8193200204da0acc56b0f260cd40968523088605620b4c16107e2019c35c839082b3265403341498d120c4c19a812d0a06095c47b413182c201ec42087b10f26058c045829b06aa04c40b183b110ca022c1e5856b02c2019c14d83f1012602441138339066604b41899265245e07641e083f505de38d43f388bb2816148c25b86251ee6033431886e302f6112445a413b811e024c2a68a1280f7058c0b083f100ce022c059813b079605244f0800928460bb449e88d1021a07cc03d4149827602cc42087b113ae05243f98793011e024c0b682271c060cca09dc0b30fe61d940b18067011e024c0468091244a056409d8a13001205a451e829b05fa237c08680b71e3505b60b1806702c20e2417e41598166024c04787f3244a1d9404694230276067c51e88de827704ec0b140b382b205b40048093011e1fcc91281630b521d940b080670d7202342e483d9016607cc51e80d082db058c0ac85a902c2019c35c80130b9207cc1ec88d082b306240b681890c5e0564049808f0fe6489448d876502c6023451e813f117106263f9808f012627849128015142505b6317891282c705b4315816282db05b40b1c08f02c6297c0b0806707e201cc07188370fe6024c00a93a5145d05b603381fb02da207441c86c082db019c0b083f100e6058c0b68679011e024c0c486690cde19c408888370f261fcc0c89379044e15341998015033f00244a44191811e024c0c88a488313019c0b083f100e6058c0b686790126024430b86310312) (ReplayFast.packedGroup 6 0x5c03c806f00aa127c038807b0c5e00246418c9b15f101ee033809280f301bc03380790c5e024a03cc0170766027c1748dc5002e0ba46dd80551b362ef41e0838080df005c03d807900530efc05b834900120f1438d8325020e2fbc014843d00dd01ee00b83bf00aa042441b87e10f26002438d832504d6041c6bf8613023901e6a11801680cf002c5e4801680ab005c02a8dc700ce1c6c05d406fa68602dc1d9856f08aa23dc4b58107097d019e00b877900ab127c0b3405187660c941f083a30a220a740c780ec809710b400140178012012c00b93f51679005e00b942f0096005c023805100f6023a028c04b00ca01445ca8b4f14ea0c541e38863171101468748090809743a456390e91a3207bc5b04017a1d2012c68c8d2100a2015468d862f17ce343c00b90e900de10144dc806480ab43a40048c5916c2325c07988a50b52497403292670006089c86587f1106e20d4653879321520ccc68780f71b5e19cc86a8d1c80a343a40048c5916c2325c0798d1f0c56014468d404b8012012c0688b951b82019c02a8dbf001201443b040678012012c0688b951b8201540538067000636ec00b862f0c0e042460f88371082202c3d8829b064a0ec40af89bb075230ac1c18dbd20c6089c2cd816b1fcd019e92e8dbb002e18bc60f829b064a0ec44dd83a91856110c8318fe680ab325c009404b809607cc5ce404b80960154874806f00ca005c084883520ce07cc5cb862f164e10144768b8880ab012c2d489e9009607cc45280650b52261400190cb107e2df43f78b888097012c0048055022e05c4028806721c6325c316909b1809015602a862b03e62e6a02ac1f3172d012e00481f31679005e87480170096334201dc0150b1500962db8033053e0cac09280791245005e00b83470096002462e831516ca1a74a368aca802f0d1c03988a5068e012c00b8bad20c220dc3c9802500123262012d2d31621005e1a386b900760bbc02a801704a2198c318802504bd01561a3804b00122d040f9812880772c3452587ae804b089c1a24017878e44cc10f914280171a34348853a8007000c0059399002e002c001802500aa02b445140178016005c0018047015a22aa00bc00b0006005c02a808b0c5602b46af400b8016009402a862f00762ff2005c0030062002a01dc0310005002e001804700aa002c4108055013200ec00181411222105c37e942f03162f4405586310cc203941778bf921622fda055c3c7062a1a7c2cd92a304be2134427822f045217043c9882d0f3a20442f090bf022649ac208817b0a4e071406b4099801222ca01dc003080e2f840a08025808e000a005c003008e0922001c0250076000c00583470012026431680df1775026606f826a8017002c01284368077000c08b80548007009400585bb086e09240848835107e419c40284170c56271c6af8d6f00062ddc0b78bbd0af20e540f28597112a0b640f880be800710dc004826b021220dc3f0879303f602dc1df80031a8a313c0559246800716ec1248d6f138e07ec134816f000635aa012c03b001604dc01d8141004a43a404c824901ba2fe45f081f316410376005810901ba042c19283b1002a05bc0d38d548217002c084883520ce04340af840503e60f0467b86dd04b233ca06ec10d002a10144a093c0813300ec124802516f643a40a181f31ac5009601d8141004a1c6c04c40ab8a1a047204cc00b021220dc3f987e10492300c5f98bf90c162fdc27b85750a8d0096005824900aa09a4084883520ce43a409f802507020f0418d8de301322f1c6018bf917fa1b745fb403b8b76002401d83470bfa037c59c80d107aa07cc62a403b801600242dd80dd0bfa16a42e5803b044e1fc406881f3167100ee00580090b76037401d814918a900ee2d487190b95002e00583d519f6358401d81f316f100ee01d8c010bfa050201dc00b139a02ac6b681170215002e01d8159197604ec1248d710d4600546ad831502c2351c27b87130fbe3214005415982b204ec02a859d0b3635b40af85f282c30584380898302b1058665d813b049235c467d815900aa00546ad8d610aea494c3158227079235b20acc8b1027704ec0a4c68f05ca215209dc5fd09fd04de17e805482632b9c009834b1b1a4e6c0fc80f2825743a43c2412586562312036c1250d6643a40364125914a049435586f90ec62052092c6ab0cfe0492093cceb1b6e118ca014125930a14da08fc6f309ca1bc2023d287008e09f41b09287008e09f408f85ce808f011c37e8c730d8d047e2278538822f1524018853c8223076c46c4107802a013c0ad84a31442162a06ec0dd1891041657990e91a2607e46d1410387660b9a079c0f3020e3412079c10501e6040c68540f3914a03cc0394105820a341c68681111a16045ca4e811f0b5200542e481250c0a111467741259a0216a40099155040e0baa08fd4a3022f004c68681170222342c0828d0d21d637ac1e08631133e1e82088c031001250bc6528111044e315c5f1822d0c5a34149198d08822f15e467f41118026343467f86fd18ae0c041264107820e0bf4685862f00622f8a083ce01020e50bc68541078b765274084883520ce004c0828d0704e6101400a8d0d07821b7468041058012315c0828d09015a342c0af8be30c5e34149bc822701ee1fc46524105a94218ac3e841038206)))) (q (q (ReplayFast.packedGroup 6 0x2940458015821203d2007c015000b021c317800f027643a4043862f0009003e9ec800e802b002c07b80290c5a015400a93d900de04fc093813b0256058403c8579076a00840b781d121ae1844200401580aa03dc014862d001e005409d4011802202e40668eaa80230314757400f801e021c048801b0d5e0a6c202922f065a037c008411f9f8641542a19052823b3b342a18ed280ab025c090814b00aa025c09d8005826e07e400240fd81fa407204bc56f00b7023c37e801b012e016a08bcf4f022e3d2460b8f4b019a3d3208bc0b51e99044602586a4821b3b5c42b8e6e820f05ec7bd40fda03e150c7d940f5806e0372078cab902262aea062c0c5204103b6368839901250396045815a81c701e40458094810311dc040400388f2000a066c47f000503162408002817f121c00140bb8916000a05cc483000502d62428002815311ec00140a78912000a04dc4590005005e2ae8016812b157c00b40938ac2005a045c4ad002d01ee257801680e3066c00b406d8952005a035c19d002d01762848016807315a400b40378aca005a017c047014d00960988d8e804300849ec81250c5e0524043402182b203440f980fd004a008401440258c5a18ac0929423010d008607e8021010e18bc38d81248043127c07e401582c207cc09b400b93922294005806d0d5601c2005c8a50df20054343866700160a0c13f90cf0b960432005c6f90cce0c3c01093cf001600543448025065a0cac452802b005e433c1448037015212cc07a803900d500de00483ad01c64a32017c6f90cce0054343838b114a008401583fe80431be433388a507b618646f883110412044200ac8a5002a0b6c37c86150cce008404a809b28721b4425f4021861e24fc02e83e901e1005637c8667061e00bc02e8021114a00ac05c8009006e013c37c8015097e15ac32f86150426041c03d405d8df21bbc02e86f280f700dc01083a3012623d2005c8a500561be4359818707ca2164987811f0c9617fc005407181c60432035c0870c5e04a201cc04702ce058c0f98168804b022c0a7401b80b601ac05f83b127b22194028835500e201ec066871b071a0ec4012809b016a12dc01c801b0236020a038c30b0efd01ae004806b13120e7405d406b80b601c405f83b127b226b41e280ed0606051c03583e301ca0312076c3b100e226b41e280bf06aa4f6411e83b1135a0f141d483050cce054c33180ed09b501c605f80711386021a038c003002a005c05f93d90c5600a44fd816d0c06166c08b8071023a089c2e3880d0fca489a08ec3b10606051c03d806a80e34f640384117885a01c600980f303e601c2083c3e900da03d205fc29b00b502ee1d8871b020e3c1a05bc195002d0246315802880b700a408b862b010d00a60b9805b029a050c05d8091023a00540b880bf02d6016c0a6814112d602dc014826b044e494c0a2415fa742005a0a5c62f010d02fe05f8091023a050c0a58173021a0a4c0af4173822e05c6015815f80b605340a180bb83e6057a043c087017502a604380a8800b021c002416f810e115a0b6c0870be505ae04390ac82d3021c47d4167810e28da0b1c087136d05860438b3082bf021c5d94159810e318a0a6c0871a75052e0438d96828b021c6754143810e37720a0c08714b504fe0438c0e8277021c6184137810e2fc2095c087188904a6043892a824f021c60d4125810e2f2a08ec0871be503f60438b4480e3021c5c2405b80aa021c0388017187e365c08e800904d603f402d411d810e00241358c3f08c5016e043805a80e304741db8070823b0f542e28087005630fc0938d968227180c0014091812204aa086c0871029042e61380168213140400b4101832e005a07bc9ad0a6d02ce07f80b280c3109c03040b785820a649a1843d016d006e2b59465003501ee154815f0536031403d835503ce129c32384e681db0314323866281cb09740f140df86aa1eea06ec55b002d035e0f480168177035c05d8d3281af37540fc8b0e817f005400b40bb80aa2eac6ea81ef161d02de22881b8815f39942a18eba81570cec001409f813e1bf40558d110c5e1d8c5f240ab808e027e68b8087869601444ca400b8016021a04bc00b012d026600583588127002c1a9409180164f72047c00b2619023600592408117002c10e407380161b4a030c00b0d15014629a805080bf1aa4235405180be01840058443194615aca32930d0766014429185030d0a1414039801b011602dc01583bd0206049418483d709b5022e1d98fea80e70ecc95d40618ad6110c02f9465028a052c0308039069202dc1b1802a80c3110c2b584c3076602dc0d681250055017e02f8c3f00c1017e02882fd187e01cc92e83f880a30144928800900be112c028c56b0886519404584bb094e328c028408b888615aca3283490976129c04580af0189022e221856b097612ac2538349029a11d438e407b8552101414d80c511ba221203cc567002d01c60058567249901be005885480ab002c5e440178016015437e801680cf144c001406589ea040499a4017a61a005a02ac00b002e019c0328055069615b41d9936680cf005c02a806700de01cc24f80711b76005c02a806700de01cc24f8071011a346a038c06f05fa0152037c071002e0efc037860f064a3c1c004810680e301bc307802b002d01be03780170056) (ReplayFast.packedGroup 6 0x18bc5358097150900b6004804d015e0c54016804500ce011e2cd8023013a01ec04484f5105a0932022c02300120134076862f006215e43b18a908063008c3b18a8c805b0024026803115e1000e0048003009a00840168af1157200c603e8b010af203b2016c0090006013402880210daa00bc01680f10226019c01880ec805b000c0288021005e00b45818aef01360242016c023008a00b401380d8808b409405b85790ada016c4f8402d804601448eb90190136009c05840118046009a001c02f00a200b41bd80110006406405a80448007014406680031efe404c0bd8521022d01167bc900f0a4205ec7a5402d80120144719835b10f2004405a87588043002c0228021008e07e457a8045005a026c58881130123008c04840458012028c02280d1009a07bc0348b46808b014400480a3008a2bac55f8af528061f14034c3b30151011601080a3008a01660fc8da8808b008402880a3008a3394662837f26020164113822d06261eb43158bdf070633b2022c05100421e9401ec1f9002500b60178009005a014408280a31b2a33a458a87a5193d00b6005802d005e2c52016c021001607e40234021813a00840058076804300840058044804300bc005800902ca00b40108069007a0c540f7859b013e03ec01c806501120144084809b01ba3de2076c315078e494c429846f06a102de0519025016e02ca075ccd72806368206ed07f23ae037206fc0e912e502b62b9857f008d01568748054800b02b400240d9a1d209c2031c0630009035e874847081a743a412d40cfa1d20ffa065d0e907f102de87488ce816743a445e40b1a1d2230a054d2cb000902969b5800481474cec00240a1a1d2349a04fd0e916d90276874809e811343a40794085a1d22cda040d0e91a4901f68748aca80f743a45644077a1d22b4a035d0e918b901a68748c6480cf43a45664061a1d22f3a02ed0e91561015e8748caa80a743a45dc4049a1d232a2022d0e9195d00f68748d34805b43a469c4021a1d234b200ec0bd14e100669f081008023001400e8019203e004499d8021020214d4022401d800a006480f933b0042002406b8045021600e470380170d9a1a043634019800a0064016933b004200740698591201607040ed81df1f663dec08a818d0eb61d7c0be878d000209e44198ffe80330014a1790e9000a00440168085267600848108019003a0c8c805851700a600f47d98101117a233c80f84e109ca405481185d504e224dca02403da1d2001499d801d0646402c01e8f4d01d205dc7bd810f00d2071c262802d004206340d1875b016605f47ff8279000100f600290e9002200b4042933b0042408400c8009007a0c8c029815102ae00e408081090092057a029c0eb006600d4035805d065a23d42be83e700f603b201ec0050a6a4fb449d803d0d9602dc02e810b00931374049402d800a50bc00290e900224cec010853500120074026802d0142402c01f81551e9a22f403e83c706d500fe01c83b302020ae2016c005002200b424a90152676008429a8eab003a002480f8045021616c40ba8f4d1ef600fc0e9852909320202022c00521d2002400e804d267605547a68471024622f42bc8a76805b0014008933b00423aac00e848d2022010c040871f0f66008c36386810d061ab4498901d081a00b480f84d1093500b6002933b09c2164405286d11441008e37e8004802314e40168f4d003a00bc02490150022019c98d8f1f03520f448748471013629ea008c005005e012480a802d1e9a007499d801100424c6c02b878312a63c7c07786091ffe01140d4901f01ae135401893250136008c7bd402fa6b20012010c01d005e0082016c02d0a72148483f89a48093001483f801d23ae109420d901e805b40540049021002202a402990110a4216c40aa811b0ade012200ec06100120074755818107ba3d34016811900ce45ac83f9325063203f407480d7283211b2030c00500120074755818107ba01dc7a693250a6a4fb408c81550d961b34703401d800a033c0838f4d003a14d401e856f00c23c7c0d8927680c30014004801d019e041c7a68535007a15bc04e83b3037d01261d98088803b0014004931b1e3e033c0838f4d0a72148480880490a3a147c02989531ffe51cc07780d901aa00747bd8069267640842c880a9203e405423980b120fe1ab403081a1002a407407e80a309a20e7439580cb2015033e00290e90012037c7a6815d264a3ecc0e180f701ea124c248933b2042022c808901503f207dc079809f0272319448a85e905b2033a07ac0f5000903de002853501eb50bc49a40df800a046449d853506320354a39407780ee06041ee88611e99031693b8004808f031400290e91612011c6eb86fd1a5a18bc61981ed14e62e9a062c005008e375c009804b00120344a178cdf062a2c2400980d10116229a05ec0bd002502fe1c38004817b43a40f980f2817350bc00240af8d3e1a8408240a78096229a048c00526b21b6c80c408b826a0342043c57f0aea2e2a037c06f010e022c04880a7023a39aa048d03b0a863eda045c0bb016a02ba043c087017602d475f40879da6029c81f406f821a114c05f811e80ab0ec41d980bc80632c0c58a8579020900be0178dd3161100be2bf857515dd00a60188004801f011c002c005005e003a010c4d9203d006e2b581090116)) (q (ReplayFast.packedGroup 5 0x2c00780b9003200540068025003a007a012cdb10036027200ec1390d4e0c5427a816507861d4c3cd87eb030642ec02f852f0a6203e422e80c10e4601fc020804326ba4efa006c0010d4e0c545738b1100fa227c0698af100562d5ca0f83cf001a13d4426884f04a6207c3c9879d0fda168c2ee90bf01c214b409e813301fe160c0614015803a000400c8017062a002c00780b915ce2c4403e80d30056097c5ab941f079e089c177884d04a21e4c14390bf263604b497c81b5002a2c0200ec001002e003c00c801d003f022400d8024803b006400b800b001e00746d88019002e006c04e801d8d4e0c5427a816501360f0c10d40178172003c00b82bd00ad006e01580748033006402e804c803300a4029800f0c5e01aa00ac1850031004600080bd170d000e00e8001800600040288063002200242b58439009e12fa001c0030022007c011856b011a3f9ca108ff880070004008852100064bb4065862f00a9000e011851f00e5000600080510006008c36d4003802a002c26c8023004e003c028800301b2032c056809b0226413200ac01b002a0024072401b8022006c27084e500a2000c06c809b0056414482580bb1d95006e00f8037005a00bc049800b075e006c036804e805f01c401d402d806e031200fc01100020424340800b09b2146402885050a361a2400f907f0132037c016400180460004333402b8c620292000c2830001007e24a80aa802f000405f862f00522f5c000862f017e00a454281f900c1003612a82cd079d001e2cd83c7062a1a8c92993b706a2032437a8229045a08bc4268255038a03fc3c990bf229a031c4fc400181720002001c09d01ae02c423340018002000c0ba8035003e05dc07480d501b6217c01780d90332040c0154001800605d4019802f02ee039c13780e9006a11d400f80db10be002c003865b0206002c001928112ce05dc0ba8035002e00cc01780e704de03a423a80070002003432d80b30afe038a00bc00302ee03a40178175006a11d401980e704de007c06a80db10be21844b3823b2502002c08280070002196c00685990206020c3688887002e021c5c9402d80de0252001c00f0005008601c805a8007000c01086d5005e0024016804500920274044816500ca45142bc81ef122a3df404283c109b200fa032c0d1014202042cd806480930114004800303f20344009808b062a07b43d280eb114e2e2c317842926863052022c045025e015a022c0030042011404e804901120c5c317863127e60182022c009008a01760fc80d0808b002400181f90026331c1bf862b044e1f3c1e48cda805b000c0178021005a017455c8ab703e6) (q (ReplayFast.packedGroup 3 0x5c0058019003e0224317801b15d6000c545802b16ae00840098575000d006e00080890016008c00d808f0021007e0068015002e006400f800d002a005c025862f0b361a9c5468019062a4b7c27b83b100f2031200fc139062a029a00ec0010112166c015801b04be007c0138002802b0004006859b002e002c00c8015003a00940448aeb000600ac12f801f004f08b427c80211515009600086a7062a002c012804700ed009600e84f50b36007c27a800b004644f43b18a98803f00ac40f8800803b002c57a809d0056097c1168030802b005c00c8015003a027400d809d0016016200ac001007a0222006c001002e) (ReplayFast.packedGroup 1 0x2400780690006000406c4003800a033a000c019002e0c54006801500060444000859b062a002c00e862f15d60044608802101f6004a001c001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33619 : (runProg 6 (evenMask 217) (s33619,get4 s33619 0) p33619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h64 h76 h84 h93 h102 h104 h107 h108 h112 h116 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,Z7698,(R u1 Z3 1)⟩,⟨(R u16 Z782 16),(R Z4606 u107 107),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1655 u80 80),Z5256,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2668,Z6034,Z2668,Z2668⟩⟩,⟨⟨(R Z165 u20 20),(R Z3999 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),(R Z4750 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,(R Z5390 u112 112),Z1825,Z1825⟩,⟨(R u121 Z2956 121),Z6806,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4120,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u84 Z1219 84),(R (R Z4883 u76 76) u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),Z5609,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6924,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u16 Z557 16),Z4347,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1424,Z5015,Z1424,Z1424⟩,⟨Z2417,(R Z5768 u112 112),Z2417,Z2417⟩,⟨Z3521,Z7262,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3821,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4650 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z5286,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6718,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z268,(R Z4026 u76 76),Z268,Z268⟩,⟨Z1072,(R (R Z4790 u76 76) u107 107),Z1072,Z1072⟩,⟨Z1897,Z5413,Z1897,Z1897⟩,⟨(R u57 Z3030 57),Z6833,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4228 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z4925,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2177 108),Z5630,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3352,(R Z7017 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z652,Z4438,Z652,Z652⟩,⟨(R u93 Z1490 93),(R Z5037 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2518 57),(R (R Z5796 u107 107) u112 112),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,Z7329,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R (R Z7810 u104 104) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),Z4686,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1746,Z5308,Z1746,Z1746⟩,⟨Z2851,Z6750,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z306 7),Z4060,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),(R Z4826 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5467,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6861 u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z462,(R Z4278 u107 107),Z462,Z462⟩,⟨Z1337,Z4946,Z1337,Z1337⟩,⟨Z2295,(R Z5665 u112 112),Z2295,Z2295⟩,⟨Z3390,Z7062,Z3390,Z3390⟩⟩,⟨⟨Z705,(R Z4486 u112 112),Z705,Z705⟩,⟨Z1553,Z5200,Z1553,Z1553⟩,⟨(R u54 Z2573 54),(R Z5821 u112 112),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3645,Z7382,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3939 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z944 84),Z4730,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1788,Z5348,Z1788,Z1788⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6768,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4092,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z4847 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),Z5494,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3245,Z6888,Z3245,Z3245⟩⟩,⟨⟨Z499,Z4306,Z499,Z499⟩,⟨Z1374,Z4983,Z1374,Z1374⟩,⟨(R Z2346 u125 125),(R Z5691 u112 112),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3449,Z7181,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z751 71),Z4567,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1590 93),Z5235,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2634,(R Z5852 u112 112),Z2634,Z2634⟩,⟨Z3708,(R Z7594 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R Z7735 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z4619 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨(R (R Z2688 u20 20) u56 56),(R Z6082 u104 104),(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4010 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4772 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1834,(R Z5397 u112 112),Z1834,Z1834⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4196,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1223 120),(R (R Z4888 u76 76) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2128 121),Z5613,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z6929,Z3320,Z3320⟩⟩,⟨⟨Z621,Z4362,Z621,Z621⟩,⟨(R u84 Z1431 84),(R Z5021 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z5773 u112 112),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3546,(R Z7273 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z7776,(R u65 Z26 65)⟩,⟨Z873,(R Z4655 u112 112),Z873,Z873⟩,⟨Z1712,Z5291,Z1712,Z1712⟩,⟨(R Z2771 u125 125),Z6725,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4032 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1082,(R Z4794 u76 76),Z1082,Z1082⟩,⟨(R u102 Z1902 102),(R Z5436 u112 112),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z3034 57),(R Z6842 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4247,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),(R Z4930 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z5634 u112 112),Z2207,Z2207⟩,⟨Z3359,Z7040,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z663 16),Z4446,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5043,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2538 121),(R (R Z5801 u107 107) u112 112),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3612,(R Z7343 u28 28),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R (R Z7825 u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z907,Z4691,Z907,Z907⟩,⟨Z1752,Z5315,Z1752,Z1752⟩,⟨(R u120 Z2855 120),(R Z6754 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z312 7),Z4071,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1135 7),(R (R Z4831 u76 76) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1984 7),(R Z5475 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3200 126),(R Z6867 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z483,Z4283,Z483,Z483⟩,⟨Z1352,Z4953,Z1352,Z1352⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5673 u107 107) u112 112),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3424,(R Z7129 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4498,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1562,Z5204,Z1562,Z1562⟩,⟨(R (R Z2607 u116 116) u118 118),Z5827,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3661,(R Z7491 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3974 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z952 84),(R Z4735 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1797,Z5357,Z1797,Z1797⟩,⟨(R u57 Z2939 57),Z6773,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4099,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R Z4866 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,Z5502,Z2035,Z2035⟩,⟨Z3255,Z6892,Z3255,Z3255⟩⟩,⟨⟨Z512,Z4311,Z512,Z512⟩,⟨Z1379,Z4987,Z1379,Z1379⟩,⟨(R u126 Z2384 126),Z5697,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3469,(R Z7213 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z765 16),Z4575,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u93 Z1595 93),(R Z5240 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2652,Z5858,Z2652,Z2652⟩,⟨Z3716,Z7615,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R (R Z7743 u28 28) u104 104),(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z4626,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1674 1),Z5276,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2722 54),(R Z6150 u104 104),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4015 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z4777 u76 76) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z1853 108),(R Z5402 u112 112),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6817,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4205,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1228 120),(R Z4893 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5619 u107 107),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,Z6953,Z3326,Z3326⟩⟩,⟨⟨Z629,Z4422,Z629,Z629⟩,⟨(R Z1443 u76 76),(R Z5025 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R Z2452 u107 107) u112 112),Z5779,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3563,(R (R Z7285 u104 104) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3840,(R (R Z7789 u104 104) u116 116),(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z4660 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1734 u38 38),(R Z5296 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2825,Z6735,Z2825,Z2825⟩⟩,⟨⟨Z290,(R Z4044 u76 76),Z290,Z290⟩,⟨Z1105,(R Z4800 u76 76),Z1105,Z1105⟩,⟨Z1914,Z5444,Z1914,Z1914⟩,⟨(R u121 Z3055 121),(R Z6847 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z446,Z4254,Z446,Z446⟩,⟨Z1296,Z4935,Z1296,Z1296⟩,⟨(R Z2213 u44 44),Z5639,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3376,Z7047,Z3376,Z3376⟩⟩,⟨⟨Z695,Z4454,Z695,Z695⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5049,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2547 121),(R Z5806 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7356 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R Z7832 u116 116),(R u65 Z62 65)⟩,⟨Z917,Z4704,Z917,Z917⟩,⟨(R u102 Z1756 102),Z5323,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2859 120),Z6758,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4083,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z4836 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1992 7),Z5482,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),(R Z6872 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4288 u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1363 u28 28),(R Z4959 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,(R Z5678 u107 107),Z2323,Z2323⟩,⟨Z3430,Z7145,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R Z4554 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1577 u29 29),Z5210,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2613,(R Z5838 u112 112),Z2613,Z2613⟩,⟨Z3668,(R Z7550 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3984 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z997 84),(R Z4741 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1815 u107 107),Z5376,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2946 57),Z6778,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4106,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,(R (R Z4870 u76 76) u107 107),Z1184,Z1184⟩,⟨(R Z2055 u56 56),(R Z5589 u107 107),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3259 u125 125),(R Z6896 u104 104),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z540 u76 76),Z4323,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1387,Z4994,Z1387,Z1387⟩,⟨Z2401,Z5707,Z2401,Z2401⟩,⟨Z3498,Z7224,Z3498,Z3498⟩⟩,⟨⟨(R u16 Z773 16),(R Z4592 u107 107),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨Z2658,Z5865,Z2658,Z2658⟩,⟨Z3733,Z7636,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R (R Z7752 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z4635,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R Z5281 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,Z6713,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4022 u76 76) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1054 93),(R Z4783 u76 76),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1885,Z5407,Z1885,Z1885⟩,⟨(R u57 Z3020 57),Z6823,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4222,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z4900 u76 76),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2163 108),(R Z5625 u112 112),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3337,Z6979,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z637 93),Z4432,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1481 93),Z5031,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2507,Z5785,Z2507,Z2507⟩,⟨Z3572,Z7320,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z7801 u116 116),(R u65 Z34 65)⟩,⟨Z897,(R Z4670 u112 112),Z897,Z897⟩,⟨Z1740,Z5302,Z1740,Z1740⟩,⟨(R Z2847 u56 56),(R Z6743 u104 104),(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z294,Z4055,Z294,Z294⟩,⟨Z1119,(R Z4807 u76 76),Z1119,Z1119⟩,⟨(R u102 Z1959 102),Z5450,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨Z456,Z4266,Z456,Z456⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4940,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),Z5646,(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u107 107) 108) u112 112)⟩,⟨Z3384,Z7056,Z3384,Z3384⟩⟩,⟨⟨(R Z701 u80 80),Z4466,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u126 Z1542 126),Z5195,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2556,(R Z5816 u107 107),Z2556,Z2556⟩,⟨Z3635,(R Z7375 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3911,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z4715,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z5344,Z1773,Z1773⟩,⟨Z2866,Z6763,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z322 71),(R Z4088 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R Z4842 u76 76) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1997 7),(R Z5489 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6882,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4294,Z491,Z491⟩,⟨Z1368,Z4965,Z1368,Z1368⟩,⟨Z2336,Z5683,Z2336,Z2336⟩,⟨Z3443,(R (R Z7165 u104 104) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),(R Z4562 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1582 93),Z5216,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2623,(R Z5843 u112 112),Z2623,Z2623⟩,⟨Z3691,(R Z7589 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z156,(R Z3988 u76 76),Z156,Z156⟩,⟨(R u84 Z1002 84),(R Z4745 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1819,(R (R Z5383 u107 107) u112 112),Z1819,Z1819⟩,⟨(R u121 Z2951 121),Z6799,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4115,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u84 Z1209 84),(R Z4877 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2095 57),Z5594,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6918,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4335 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z5000,Z1391,Z1391⟩,⟨Z2407,(R Z5757 u107 107),Z2407,Z2407⟩,⟨Z3505,(R Z7250 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u16 Z777 16),(R Z4598 u107 107),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1634,(R Z5251 u112 112),Z1634,Z1634⟩,⟨(R Z2662 u116 116),Z5962,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3752,(R Z7671 u116 116),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7713 u104 104),(R u1 Z4 1)⟩,⟨(R u16 Z783 16),(R Z4614 u107 107),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1656 u80 80),Z5257,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2669,Z6050,Z2669,Z2669⟩⟩,⟨⟨(R Z166 u20 20),(R Z4000 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),(R Z4768 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1828,Z5391,Z1828,Z1828⟩,⟨(R u121 Z2957 121),Z6807,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4190,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1220 84),(R (R Z4884 u76 76) u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),(R Z5610 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z6925,Z3317,Z3317⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4350,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u84 Z1425 84),Z5017,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2418,(R Z5769 u112 112),Z2418,Z2418⟩,⟨Z3522,(R Z7263 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3823,(R (R Z7762 u28 28) u104 104),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z4651 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z5287,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6719,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4028 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1076,(R Z4791 u76 76),Z1076,Z1076⟩,⟨(R u102 Z1898 102),Z5414,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u57 Z3031 57),(R Z6839 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4235,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z4927,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,Z5631,Z2187,Z2187⟩,⟨Z3353,(R Z7020 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z653 16),Z4439,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5038 u112 112),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u57 Z2521 57),(R (R Z5797 u107 107) u112 112),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,Z7332,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z7815 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z904 84),Z4687,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1749 102),Z5309,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u120 Z2852 120),Z6751,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4062,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1128 u118 118),(R Z4828 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5469,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u108 Z3107 108),Z6863,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z472,(R Z4279 u107 107),Z472,Z472⟩,⟨Z1339,Z4948,Z1339,Z1339⟩,⟨Z2310,Z5666,Z2310,Z2310⟩,⟨Z3413,Z7092,Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4490,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1558,(R Z5201 u112 112),Z1558,Z1558⟩,⟨Z2576,(R Z5822 u112 112),Z2576,Z2576⟩,⟨Z3647,(R (R Z7390 u104 104) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3947 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z945 84),Z4731,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,Z5350,Z1790,Z1790⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6770,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4094 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R Z4848 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),Z5495,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3246,Z6889,Z3246,Z3246⟩⟩,⟨⟨Z500,Z4307,Z500,Z500⟩,⟨Z1375,(R Z4984 u112 112),Z1375,Z1375⟩,⟨(R Z2347 u125 125),(R Z5692 u112 112),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,Z7182,Z3451,Z3451⟩⟩,⟨⟨(R Z754 u80 80),Z4570,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u93 Z1591 93),Z5237,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2635,Z5853,Z2635,Z2635⟩,⟨Z3710,(R (R Z7595 u28 28) u116 116),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R (R Z7736 u28 28) u104 104),(R u1 Z11 1)⟩,⟨(R u1 Z819 1),(R Z4620 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),Z5272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2689 u20 20) u56 56),Z6090,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z194,(R Z4011 u76 76),Z194,Z194⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4774 u76 76),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1837,(R Z5398 u112 112),Z1837,Z1837⟩,⟨(R (R u121 Z2964 121) u125 125),Z6812,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4202,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u120 Z1224 120),(R Z4889 u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨Z3321,Z6931,Z3321,Z3321⟩⟩,⟨⟨(R Z623 u29 29),Z4363,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1433,(R (R Z5022 u107 107) u112 112),Z1433,Z1433⟩,⟨(R (R Z2449 u107 107) u112 112),Z5775,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3547,Z7275,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R Z7777 u104 104),(R u65 Z27 65)⟩,⟨Z881,(R Z4656 u112 112),Z881,Z881⟩,⟨Z1720,(R Z5292 u112 112),Z1720,Z1720⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6728,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z287,(R Z4034 u76 76),Z287,Z287⟩,⟨Z1088,(R Z4795 u76 76),Z1088,Z1088⟩,⟨(R u102 Z1903 102),Z5437,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z3045 121),(R (R Z6843 u28 28) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z436,Z4248,Z436,Z436⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4931,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2209,(R Z5636 u112 112),Z2209,Z2209⟩,⟨Z3372,Z7041,Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4450,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5045,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2541 121),(R Z5802 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7346,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R Z7826 u104 104),(R u1 Z43 1)⟩,⟨Z909,Z4695,Z909,Z909⟩,⟨Z1753,Z5317,Z1753,Z1753⟩,⟨(R u120 Z2856 120),Z6755,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4072,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R Z4832 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1986 7),(R Z5476 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3202 126),Z6868,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z484,(R Z4285 u112 112),Z484,Z484⟩,⟨Z1355,Z4954,Z1355,Z1355⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5674 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3425,(R Z7130 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1563,Z5206,Z1563,Z1563⟩,⟨(R (R Z2608 u116 116) u118 118),Z5833,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3663,Z7506,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3975 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,(R Z4736 u76 76),Z958,Z958⟩,⟨Z1803,Z5359,Z1803,Z1803⟩,⟨(R u57 Z2940 57),(R Z6774 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4100,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),(R Z4867 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u38 38),Z5504,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3256,Z6893,Z3256,Z3256⟩⟩,⟨⟨Z514,Z4318,Z514,Z514⟩,⟨Z1384,Z4989,Z1384,Z1384⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5698,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3471,(R Z7217 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u16 Z768 16),Z4583,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1597,Z5241,Z1597,Z1597⟩,⟨Z2655,Z5859,Z2655,Z2655⟩,⟨Z3718,(R Z7616 u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R (R Z7746 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4627,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1675 1),(R Z5277 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2729 54),Z6158,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4016 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z4778 u76 76),Z1046,Z1046⟩,⟨(R u108 Z1859 108),Z5403,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6818,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4215,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1235,(R Z4896 u76 76),Z1235,Z1235⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5620 u107 107),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3327,Z6958,Z3327,Z3327⟩⟩,⟨⟨(R u93 Z631 93),Z4423,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1475 93),(R Z5028 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R Z2453 u107 107),Z5781,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3564,(R Z7290 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z7795,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),(R Z4666 u112 112),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1735 u38 38),(R Z5297 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2836,(R Z6738 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u102 Z291 102),(R Z4046 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1108,(R Z4801 u76 76),Z1108,Z1108⟩,⟨Z1923,(R Z5445 u107 107),Z1923,Z1923⟩,⟨(R u121 Z3057 121),Z6849,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z450,Z4256,Z450,Z450⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4936,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2214 u44 44),Z5641,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3378,Z7050,Z3378,Z3378⟩⟩,⟨⟨Z696,Z4462,Z696,Z696⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5052,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2548 121),(R Z5807 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R (R Z7357 u28 28) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R (R Z7835 u104 104) u116 116),(R u65 Z63 65)⟩,⟨Z932,Z4706,Z932,Z932⟩,⟨(R u102 Z1757 102),Z5326,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2860 120),(R Z6759 u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z4837 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1993 7),Z5484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6875 u104 104),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4290,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1364 u28 28),Z4960,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2330,(R Z5679 u107 107),Z2330,Z2330⟩,⟨Z3433,Z7149,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z723 7),(R Z4555 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u29 29),Z5212,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2617,(R Z5839 u112 112),Z2617,Z2617⟩,⟨Z3670,(R Z7568 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3985 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4742 u76 76) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1816 u107 107),Z5378,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2947 57),Z6793,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4107,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1203 u20 20),(R (R Z4871 u76 76) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2083,Z5590,Z2083,Z2083⟩,⟨(R Z3260 u125 125),Z6898,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4330,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,(R Z4995 u112 112),Z1388,Z1388⟩,⟨Z2402,(R Z5753 u107 107),Z2402,Z2402⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩,⟨⟨(R u16 Z774 16),(R (R Z4594 u107 107) u112 112),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R u16 Z1614 16),Z5248,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2659,Z5871,Z2659,Z2659⟩,⟨Z3735,(R Z7645 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3803,(R Z7753 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),Z4642,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z5283 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,Z6714,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4023 u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1058 93),(R Z4784 u76 76),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1893 u38 38),Z5408,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3021 57),Z6826,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4223,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),Z4921,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2164 108),Z5626,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3339,(R Z6980 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z641 93),(R Z4434 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1484 93),Z5032,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2509 57),(R Z5790 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7322 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7803 u104 104),Z35⟩,⟨Z899,(R Z4671 u112 112),Z899,Z899⟩,⟨Z1741,Z5303,Z1741,Z1741⟩,⟨(R Z2848 u56 56),Z6745,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4056,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1124 u118 118),(R Z4808 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5452,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6857,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z459,Z4274,Z459,Z459⟩,⟨Z1326,Z4942,Z1326,Z1326⟩,⟨(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),Z5648,(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2291 u76 76) u107 107) 108) u112 112)⟩,⟨Z3385,(R Z7058 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z702 u80 80),Z4474,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1544 126),Z5196,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2560,(R Z5817 u112 112),Z2560,Z2560⟩,⟨Z3641,(R Z7378 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3915,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z941 u20 20),Z4716,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1779,(R Z5345 u112 112),Z1779,Z1779⟩,⟨Z2877,Z6765,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z324 71),Z4089,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R Z4843 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z5490 u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6884,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4296,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1369,Z4979,Z1369,Z1369⟩,⟨(R Z2342 u125 125),Z5685,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,Z7175,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),(R Z4563 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1583 93),Z5218,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2625,(R Z5846 u112 112),Z2625,Z2625⟩,⟨Z3692,(R Z7590 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3990 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4746 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1821,(R Z5384 u107 107),Z1821,Z1821⟩,⟨(R u121 Z2952 121),Z6800,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1212 120),(R Z4878 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2097 57),Z5596,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3294 126),Z6919,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 Z547 16),Z4338,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1392,Z5001,Z1392,Z1392⟩,⟨Z2409,(R Z5761 u112 112),Z2409,Z2409⟩,⟨Z3506,(R (R Z7252 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u16 Z778 16),(R Z4602 u107 107),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1637,Z5252,Z1637,Z1637⟩,⟨(R Z2663 u116 116),Z5978,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3753,(R Z7690 u28 28),Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R Z7716 u116 116),(R u1 Z5 1)⟩,⟨Z811,(R Z4616 u107 107),Z811,Z811⟩,⟨(R Z1657 u80 80),Z5269,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2674,Z6066,Z2674,Z2674⟩⟩,⟨⟨(R u84 Z183 84),(R Z4002 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4769 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1830,Z5393,Z1830,Z1830⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4191,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4885 u76 76) u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2119 121),Z5611,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z6926,Z3318,Z3318⟩⟩,⟨⟨Z599,Z4351,Z599,Z599⟩,⟨Z1427,Z5019,Z1427,Z1427⟩,⟨Z2423,(R Z5770 u112 112),Z2423,Z2423⟩,⟨Z3524,Z7265,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3824,(R (R Z7766 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z859,(R Z4652 u112 112),Z859,Z859⟩,⟨(R u65 Z1704 65),Z5288,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6720,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4030 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1077,(R (R Z4792 u76 76) u112 112),Z1077,Z1077⟩,⟨(R u102 Z1899 102),Z5433,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z3032 57),(R Z6840 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4236,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4928 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2200,(R Z5632 u112 112),Z2200,Z2200⟩,⟨Z3355,Z7037,Z3355,Z3355⟩⟩,⟨⟨(R u16 Z654 16),(R Z4442 u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5040 u112 112),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2524 57),(R (R Z5798 u107 107) u112 112),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3610,(R Z7333 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z7821 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z905 84),Z4688,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1750 102),Z5312,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u120 Z2853 120),Z6752,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4064,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R (R Z4829 u76 76) u107 107),Z1129,Z1129⟩,⟨Z1977,Z5472,Z1977,Z1977⟩,⟨(R u108 Z3116 108),(R Z6864 u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z473,(R Z4280 u107 107),Z473,Z473⟩,⟨Z1340,Z4950,Z1340,Z1340⟩,⟨Z2313,Z5668,Z2313,Z2313⟩,⟨Z3415,(R Z7097 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4492,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1559,Z5202,Z1559,Z1559⟩,⟨(R u54 Z2579 54),Z5824,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3649,(R Z7391 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,⟨(R u84 Z947 84),Z4732,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,Z5351,Z1791,Z1791⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6771,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4095 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R (R Z4861 u76 76) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),Z5498,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3247,Z6890,Z3247,Z3247⟩⟩,⟨⟨Z503,Z4308,Z503,Z503⟩,⟨Z1376,Z4985,Z1376,Z1376⟩,⟨(R u126 Z2380 126),Z5694,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3452,Z7185,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z762 16),Z4571,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u93 Z1592 93),(R Z5238 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2637,Z5855,Z2637,Z2637⟩,⟨Z3713,(R Z7596 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R Z7738 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z4622 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z5273,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6118,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4775 u76 76) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u108 Z1846 108),(R Z5399 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6813 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4203,Z387,Z387⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z4890 u76 76),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2145,Z5616,Z2145,Z2145⟩,⟨Z3322,Z6947,Z3322,Z3322⟩⟩,⟨⟨(R Z625 u29 29),Z4364,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1435 84),(R Z5023 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2450 u107 107) u112 112),Z5777,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3550,(R Z7276 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,Z7779,(R u65 Z28 65)⟩,⟨Z882,(R Z4658 u112 112),Z882,Z882⟩,⟨Z1726,(R Z5293 u112 112),Z1726,Z1726⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6731,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4042 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u54 Z1089 54),(R Z4797 u76 76),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u102 Z1905 102),Z5439,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z3046 121),(R Z6845 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,Z4250,Z440,Z440⟩,⟨(R u121 (R u93 Z1280 93) 121),Z4932,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2210 u44 44),(R Z5637 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,(R Z7043 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z683,Z4451,Z683,Z683⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5046,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2542 121),(R Z5803 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z7347,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7830 u116 116),(R u1 Z44 1)⟩,⟨Z910,Z4696,Z910,Z910⟩,⟨Z1754,(R Z5320 u112 112),Z1754,Z1754⟩,⟨(R u120 Z2857 120),Z6756,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4074,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4833 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1987 7),(R Z5477 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3203 126),(R Z6869 u104 104),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z485,(R Z4286 u112 112),Z485,Z485⟩,⟨Z1358,Z4956,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5675 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R (R Z7132 u28 28) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),Z4508,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1571,Z5207,Z1571,Z1571⟩,⟨(R Z2611 u118 118),Z5834,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3665,(R Z7524 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3976 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,(R Z4738 u76 76),Z961,Z961⟩,⟨(R Z1813 u107 107),Z5361,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2941 57),Z6776,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4103,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z4868 u76 76) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5505,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3257,Z6894,Z3257,Z3257⟩⟩,⟨⟨Z515,Z4320,Z515,Z515⟩,⟨Z1385,Z4990,Z1385,Z1385⟩,⟨(R u126 Z2393 126),Z5703,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3472,Z7219,Z3472,Z3472⟩⟩,⟨⟨(R u16 Z770 16),Z4586,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1598,Z5242,Z1598,Z1598⟩,⟨Z2656,Z5862,Z2656,Z2656⟩,⟨Z3719,(R Z7624 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3795,(R (R Z7749 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z4630,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5278 u107 107) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z6410 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4018 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u29 29),(R Z4780 u76 76),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5404,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3018,(R Z6819 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z398 1),(R Z4218 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R Z4897 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5621 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z632,Z4424,Z632,Z632⟩,⟨(R u93 Z1476 93),(R Z5029 u112 112),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u16 Z2463 16),Z5782,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3569,(R Z7292 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R Z7798 u104 104),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R Z4667 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1738 u38 38),Z5298,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2842,Z6739,Z2842,Z2842⟩⟩,⟨⟨(R u102 Z292 102),(R Z4047 u76 76),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,(R Z4803 u76 76),Z1114,Z1114⟩,⟨(R u102 Z1955 102),Z5446,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z3059 121),Z6850,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z452,Z4262,Z452,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4937,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2282 108),Z5642,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3380,(R Z7051 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z699 u80 80),Z4463,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u126 Z1539 126),Z5053,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2550 121),(R Z5809 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,Z7367,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3895 u76 76),(R (R Z7846 u104 104) u116 116),(R u65 Z64 65)⟩,⟨Z935,Z4707,Z935,Z935⟩,⟨Z1762,Z5340,Z1762,Z1762⟩,⟨Z2862,Z6761,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z320 71),(R Z4086 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R Z4839 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1995 7),Z5486,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R (R Z6876 u104 104) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z489 u76 76),Z4291,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1365 u28 28),Z4961,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2332,(R Z5680 u112 112),Z2332,Z2332⟩,⟨Z3434,(R Z7153 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z725 7),Z4558,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1580 93),Z5214,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2619,(R Z5841 u112 112),Z2619,Z2619⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3986 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z999 84),(R Z4743 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1817 u107 107),Z5381,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6794,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4108,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4875 u76 76) u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u57 Z2086 57),Z5592,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3261 u125 125),(R Z6899 u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4331,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,Z4996,Z1389,Z1389⟩,⟨Z2404,(R (R Z5754 u107 107) u112 112),Z2404,Z2404⟩,⟨Z3501,(R Z7246 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z4595 u107 107) u112 112),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5249 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z5954,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3737,Z7667,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3805,(R (R Z7754 u28 28) u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z4643,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5284 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,Z6715,Z2761,Z2761⟩⟩,⟨⟨Z247,(R (R Z4024 u76 76) u112 112),Z247,Z247⟩,⟨(R u93 Z1064 93),(R Z4786 u76 76),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1894 u38 38),Z5410,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3022 57),Z6828,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4226 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),Z4922,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2166 108),Z5627,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3341,(R Z6994 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z644 93),(R Z4435 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1485 93),Z5034,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z2512 57),(R Z5792 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z7324,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,(R Z7806 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),Z4675,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1743 102),Z5305,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R Z2849 u56 56),(R Z6746 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4058,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R Z4809 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5465,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6858 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z460,Z4275,Z460,Z460⟩,⟨Z1328,Z4944,Z1328,Z1328⟩,⟨(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),Z5649,(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u107 107) 108) u112 112)⟩,⟨Z3386,Z7060,Z3386,Z3386⟩⟩,⟨⟨Z703,(R Z4478 u107 107),Z703,Z703⟩,⟨(R u126 Z1545 126),Z5198,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u54 Z2567 54),(R Z5818 u112 112),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3642,Z7380,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z942 u20 20),Z4718,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1782,Z5346,Z1782,Z1782⟩,⟨(R u120 Z2913 120),Z6766,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4090,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R Z4844 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z5492 u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6885,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4298,Z493,Z493⟩,⟨Z1372,Z4981,Z1372,Z1372⟩,⟨(R Z2344 u125 125),(R Z5687 u112 112),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,Z7176,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R Z4564 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,Z5220,Z1585,Z1585⟩,⟨Z2629,(R Z5848 u112 112),Z2629,Z2629⟩,⟨Z3696,(R Z7591 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z163,(R Z3992 u76 76),Z163,Z163⟩,⟨(R u84 Z1007 84),(R Z4747 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1822,(R Z5386 u107 107),Z1822,Z1822⟩,⟨(R u121 Z2953 121),Z6803,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4118,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4879 u76 76),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u57 Z2099 57),Z5597,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6920,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z548,(R Z4342 u112 112),Z548,Z548⟩,⟨Z1393,Z5013,Z1393,Z1393⟩,⟨Z2411,Z5762,Z2411,Z2411⟩,⟨Z3517,(R Z7254 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u16 Z779 16),(R Z4603 u107 107),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1653 u80 80),Z5253,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2664 u116 116),Z5994,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3756,(R Z7691 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R Z7721 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z4618 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1658 u80 80),(R Z5270 u112 112),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2680,Z6074,Z2680,Z2680⟩⟩,⟨⟨(R u84 Z186 84),(R Z4004 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4771 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1831,Z5396,Z1831,Z1831⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4192,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R (R Z4887 u76 76) u112 112),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z6927 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z620 u29 29),Z4352,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1429 84),Z5020,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2427,(R Z5772 u112 112),Z2427,Z2427⟩,⟨Z3545,Z7269,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,(R (R Z7768 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z864,(R Z4654 u112 112),Z864,Z864⟩,⟨Z1706,Z5290,Z1706,Z1706⟩,⟨(R (R Z2770 u118 118) u125 125),Z6724,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4031 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1079,(R Z4793 u76 76),Z1079,Z1079⟩,⟨(R u102 Z1900 102),Z5435,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z3033 57),(R Z6841 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4240,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z4929,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z5633 u112 112),Z2204,Z2204⟩,⟨Z3357,Z7039,Z3357,Z3357⟩⟩,⟨⟨Z657,(R Z4443 u112 112),Z657,Z657⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5041 u112 112),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2535 121),(R (R Z5800 u107 107) u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z7337,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3875,(R Z7824 u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),Z4690,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1751 102),Z5314,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u120 Z2854 120),Z6753,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z310 7),Z4070,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z4830 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1981 7),(R (R Z5474 u107 107) u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3119 u116 116),Z6866,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z476,Z4282,Z476,Z476⟩,⟨Z1341,Z4951,Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),Z5670,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,Z7112,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4497,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1560,Z5203,Z1560,Z1560⟩,⟨(R Z2584 u58 58),Z5826,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3651,Z7396,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),(R Z4734 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1794,(R Z5354 u107 107),Z1794,Z1794⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6772,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4098,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),(R Z4862 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2024 u104 104),Z5501,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3254,(R Z6891 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z509,Z4310,Z509,Z509⟩,⟨Z1378,Z4986,Z1378,Z1378⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5696,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3454,Z7187,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z764 16),Z4574,(R u16 Z764 16),(R u16 Z764 16)⟩,⟨(R u93 Z1594 93),Z5239,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2651,Z5856,Z2651,Z2651⟩,⟨Z3715,(R Z7613 u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3784,(R Z7741 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z825 1),(R Z4623 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1672 1),Z5275,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,Z6134,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R Z4776 u76 76),Z1023,Z1023⟩,⟨Z1848,(R Z5401 u112 112),Z1848,Z1848⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6815,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4204,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z4892 u76 76),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5617 u107 107),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3323,Z6950,Z3323,Z3323⟩⟩,⟨⟨(R u93 Z628 93),Z4366,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1438 84),(R Z5024 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2451 u112 112),Z5778,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3551,Z7277,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R Z7785 u116 116),(R u65 Z29 65)⟩,⟨Z884,(R Z4659 u112 112),Z884,Z884⟩,⟨Z1732,(R Z5294 u112 112),Z1732,Z1732⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6732,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4043 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1103,(R Z4798 u76 76),Z1103,Z1103⟩,⟨Z1911,Z5442,Z1911,Z1911⟩,⟨(R u121 Z3048 121),(R (R Z6846 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z443,Z4251,Z443,Z443⟩,⟨Z1288,Z4933,Z1288,Z1288⟩,⟨(R Z2212 u44 44),Z5638,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,Z7046,Z3375,Z3375⟩⟩,⟨⟨Z684,Z4452,Z684,Z684⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5047,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u121 Z2544 121),(R Z5805 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,(R Z7353 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,Z7831,(R u1 Z45 1)⟩,⟨Z915,Z4703,Z915,Z915⟩,⟨(R u102 Z1755 102),Z5321,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u120 Z2858 120),Z6757,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4082,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4834 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1990 7),(R Z5480 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z6871,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z486,(R Z4287 u112 112),Z486,Z486⟩,⟨(R Z1362 u28 28),Z4958,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2321 u61 61),(R Z5676 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3428,(R (R Z7135 u28 28) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),Z4510,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u29 29),Z5209,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2612 u116 116) u118 118),Z5837,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3666,(R Z7547 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3982 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z969,(R Z4739 u76 76),Z969,Z969⟩,⟨Z1814,(R Z5375 u112 112),Z1814,Z1814⟩,⟨(R u57 Z2945 57),(R Z6777 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4104,Z334,Z334⟩,⟨Z1182,(R (R (R Z4869 u76 76) u107 107) u112 112),Z1182,Z1182⟩,⟨(R (R Z2054 u38 38) u56 56),Z5588,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R Z3258 u125 125),Z6895,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨Z1386,(R Z4993 u107 107),Z1386,Z1386⟩,⟨(R u126 (R u102 Z2394 102) 126),Z5704,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3475,Z7220,Z3475,Z3475⟩⟩,⟨⟨(R u16 Z771 16),(R Z4590 u107 107),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1604,Z5243,Z1604,Z1604⟩,⟨Z2657,Z5864,Z2657,Z2657⟩,⟨Z3722,(R (R Z7625 u104 104) u116 116),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3799,(R Z7751 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),Z4631,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5279 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),Z6602,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4019 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1051 93),(R Z4782 u76 76),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1871,Z5406,Z1871,Z1871⟩,⟨(R u57 Z3019 57),Z6822,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4220 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1245 57),(R Z4899 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5623 u107 107),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3333,(R Z6972 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z635 93),Z4430,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1479 93),Z5030,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5784,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3570,Z7314,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z7800,(R u65 Z33 65)⟩,⟨Z895,(R Z4668 u112 112),Z895,Z895⟩,⟨(R u102 Z1739 102),Z5301,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2843,Z6741,Z2843,Z2843⟩⟩,⟨⟨(R u102 Z293 102),Z4054,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1116,(R (R Z4806 u76 76) u112 112),Z1116,Z1116⟩,⟨(R u102 Z1957 102),Z5448,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z3069 u107 107),Z6853,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z453,Z4264,Z453,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),Z4939,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R u108 (R Z2289 u107 107) 108) u112 112),Z5645,(R (R u108 (R Z2289 u107 107) 108) u112 112),(R (R u108 (R Z2289 u107 107) 108) u112 112)⟩,⟨Z3382,Z7055,Z3382,Z3382⟩⟩,⟨⟨(R Z700 u80 80),Z4464,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u126 Z1541 126),Z5193,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2551 121),(R Z5812 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,(R Z7372 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R Z7852 u116 116),(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z4714,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,Z5342,Z1765,Z1765⟩,⟨Z2865,(R Z6762 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z321 71),(R Z4087 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R Z4840 u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5488 u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z6881 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R Z490 u76 76),Z4292,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1366 u28 28),Z4962,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2334,Z5681,Z2334,Z2334⟩,⟨Z3441,(R Z7156 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z742 71),Z4559,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1581 93),(R Z5215 u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2620,(R Z5842 u112 112),Z2620,Z2620⟩,⟨Z3690,(R Z7588 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z3987 u76 76),Z141,Z141⟩,⟨(R u84 Z1001 84),(R (R Z4744 u76 76) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1818,(R Z5382 u107 107),Z1818,Z1818⟩,⟨(R u121 Z2949 121),Z6795,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4114,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4876 u76 76) u112 112),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u57 Z2089 57),Z5593,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3291 126),Z6900,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4334 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,Z4998,Z1390,Z1390⟩,⟨Z2406,(R Z5755 u107 107),Z2406,Z2406⟩,⟨Z3503,(R Z7249 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u16 Z776 16),(R (R Z4596 u107 107) u112 112),(R u16 Z776 16),(R u16 Z776 16)⟩,⟨Z1633,Z5250,Z1633,Z1633⟩,⟨(R Z2661 u116 116),Z5958,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3739,(R Z7668 u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R (R Z7760 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z4646,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R Z5285 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,Z6717,Z2764,Z2764⟩⟩,⟨⟨Z261,(R Z4025 u76 76),Z261,Z261⟩,⟨(R u93 Z1067 93),(R Z4789 u76 76),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1895 u38 38),Z5411,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z3029 57),Z6832,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4227 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z4924,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 Z2175 108),Z5628,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3351,(R (R Z6996 u28 28) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z647,(R Z4436 u107 107),Z647,Z647⟩,⟨(R u93 Z1487 93),(R Z5036 u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2516 57),(R Z5794 u107 107),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3579,(R Z7327 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,(R Z7809 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),Z4676,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1744 102),Z5306,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2850 u56 56),Z6748,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),Z4059,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),(R Z4812 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5466 u112 112),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6860,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z461,Z4276,Z461,Z461⟩,⟨Z1336,(R Z4945 u112 112),Z1336,Z1336⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),(R Z5663 u107 107),(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3388,Z7061,Z3388,Z3388⟩⟩,⟨⟨(R Z704 u80 80),(R Z4480 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1546 126),(R Z5199 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u54 Z2572 54),(R Z5819 u112 112),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3644,(R Z7381 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z4719,Z943,Z943⟩,⟨Z1787,Z5347,Z1787,Z1787⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6767,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4091,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z4845 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z5493 u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3243,Z6887,Z3243,Z3243⟩⟩,⟨⟨Z497,Z4300,Z497,Z497⟩,⟨Z1373,(R Z4982 u107 107),Z1373,Z1373⟩,⟨(R Z2345 u125 125),(R Z5689 u112 112),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,Z7179,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),Z4566,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1586,Z5221,Z1586,Z1586⟩,⟨Z2632,(R Z5849 u112 112),Z2632,Z2632⟩,⟨Z3707,(R (R Z7592 u28 28) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3998 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),(R Z4749 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1824,(R Z5389 u107 107),Z1824,Z1824⟩,⟨(R u121 Z2955 121),Z6805,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4119,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u120 Z1217 120),(R Z4882 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2100 57),(R Z5608 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3303 126),(R Z6922 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u16 Z551 16),(R Z4343 u112 112),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u84 Z1422 84),(R Z5014 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2413,Z5764,Z2413,Z2413⟩,⟨Z3519,(R (R Z7255 u28 28) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u16 Z780 16),(R Z4604 u107 107),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1654,Z5254,Z1654,Z1654⟩,⟨Z2665,Z6030,Z2665,Z2665⟩,⟨Z3757,(R (R Z7692 u28 28) u104 104),Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33619 ok33619)
