import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s25417 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486313007608072929308) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 1116998268757737530) (lf 3288719399) (lf 3288719399)) (node (lf 794653) (lf 891789699013197836) (lf 794653) (lf 794653)) (lf 3522881)) (node (node (lf 1433735) (lf 1035913684658733084) (lf 1433735) (lf 1433735)) (node (lf 846777897163571364) (lf 8855473088855513284672) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 127008828350631) (lf 792721502327144480) (lf 127008828350631) (lf 127008828350631)) (lf 981870490002604060)) (node (node (lf 88521223397517) (lf 8855446056262632734764) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 1035947769519194202) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192107217) (lf 12752191592) (lf 132507192107217) (lf 132507192107217)) (lf 981884783653765174)) (node (node (lf 12148056227) (lf 1008905281033994292) (lf 12148056227) (lf 12148056227)) (node (lf 7449747535) (lf 104465953783816) (lf 7449747535) (lf 7449747535)) (lf 3547567) (lf 126452897726540))) (node (node (node (lf 873787397950750854) (lf 981870486714007580) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35737416622125) (lf 1026940568519524410) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510338137) (lf 7453250300183650320406) (lf 6510338137) (lf 6510338137)) (lf 3244383)) (node (node (lf 9731940489) (lf 7084369473998944649260) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 981894678385999944) (lf 135802505322663) (lf 135802505322663)) (node (lf 66528037642341) (lf 87967910264864) (lf 66528037642341) (lf 66528037642341)) (lf 94561892663307)) (node (node (lf 14966595743) (lf 8412535051706494795828) (lf 14966595743) (lf 14966595743)) (node (lf 1859779) (lf 1035953267077333092) (lf 1859779) (lf 1859779)) (node (lf 1666396739890462770) (lf 999913479236993104) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 5100748811)) (node (node (lf 15503515811) (lf 1080963973643714614) (lf 15503515811) (lf 15503515811)) (node (lf 53331750395977) (lf 936823495189987336) (lf 53331750395977) (lf 53331750395977)) (lf 3162391) (lf 1026943867054456839))) (node (node (node (lf 106507) (lf 900805692481929244) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 1117024657037197370) (lf 11879686289) (lf 11879686289)) (node (lf 140752589553824) (lf 936831191771381782) (lf 140752589553824) (lf 140752589553824)) (lf 3408241)) (node (node (lf 10403111059) (lf 1080958476085575724) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 1008926169741606988) (lf 16711688377) (lf 16711688377)) (node (lf 129757540335786) (lf 936853187104210980) (lf 129757540335786) (lf 129757540335786)) (lf 94566456066059)) (node (node (lf 123705863954589) (lf 864790089602433076) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893165251) (lf 828744803935240200) (lf 13893165251) (lf 13893165251)) (node (lf 16577781943) (lf 130849266532440) (lf 16577781943) (lf 16577781943)) (lf 981890281211904064)) (node (node (lf 101166882275492) (lf 1008906378532192310) (lf 101166882275492) (lf 101166882275492)) (node (lf 1008921229322158224) (lf 693631314334793740) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326247) (lf 1035953267949748324))) (node (node (node (lf 94567664820362) (lf 8412697168098940895260) (lf 94567664820362) (lf 94567664820362)) (node (lf 12148170915) (lf 1116998268757835840) (lf 12148170915) (lf 12148170915)) (node (lf 1603338648727339044) (lf 101165405372442) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359103)) (node (node (lf 5972959241) (lf 900814491930394668) (lf 5972959241) (lf 5972959241)) (node (lf 864796144030826654) (lf 1117019159478976588) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175194319) (lf 1071961176059789350) (lf 16175194319) (lf 16175194319)) (lf 1026919677798285323)) (node (node (lf 11208532131) (lf 1008905279020564532) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 6493992579054663139336) (lf 13490512009) (lf 13490512009)) (lf 1720444884563640414) (lf 1008916277022687304)) (node (node (lf 1351106279510458404) (lf 1008906380545622070) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8120967257) (lf 828755799320117260) (lf 8120967257) (lf 8120967257)) (lf 3473717) (lf 131949851967499)))) (node (node (node (node (lf 548875) (lf 819740897981153308) (lf 548875) (lf 548875)) (node (lf 7449468967) (lf 1026930672914726970) (lf 7449468967) (lf 7449468967)) (node (lf 69825498701903) (lf 1071933684510949388) (lf 69825498701903) (lf 69825498701903)) (lf 3227975)) (node (node (lf 1695919) (lf 6715425585324827770924) (lf 1695919) (lf 1695919)) (node (lf 1396180759362289702) (lf 1116998269160849472) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1108016365720846534) (lf 909828290536620064) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1026906486276390940)) (node (node (lf 103914654638221) (lf 9150611975841031946284) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695665) (lf 8486529217773582450784) (lf 141300197695665) (lf 141300197695665)) (node (lf 132507191877809) (lf 108864000032838) (lf 132507191877809) (lf 132507191877809)) (lf 1008906381418037302)) (node (node (lf 12148121765) (lf 1026919679543509044) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 101164197281800) (lf 7449862223) (lf 7449862223)) (lf 3293449) (lf 136347495530507))) (node (node (node (lf 73735) (lf 1080949679992553500) (lf 73735) (lf 73735)) (node (lf 62126769446957) (lf 119855223881786) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690018337) (lf 792716004769005590) (lf 53332690018337) (lf 53332690018337)) (lf 3375461)) (node (node (lf 10805715081) (lf 8264961094718503436332) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925142) (lf 9150593976835685220424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13282160193960349040712) (lf 828755800930730020) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 94567060308012)) (node (node (lf 12819095703) (lf 819754096684089396) (lf 12819095703) (lf 12819095703)) (node (lf 15369576643) (lf 9150666050922397696102) (lf 15369576643) (lf 15369576643)) (node (lf 16510632114) (lf 130854635290712) (lf 16510632114) (lf 16510632114)) (lf 123151745237003)) (node (node (lf 127005875298467) (lf 8265006136212335362102) (lf 127005875298467) (lf 127005875298467)) (node (lf 101553310987325458780586000) (lf 1071931485487562760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3195163) (lf 1035951068926492768))) (node (node (node (lf 1155211) (lf 8486403079600620503068) (lf 1155211) (lf 1155211)) (node (lf 12953460881) (lf 8043681241621995257920) (lf 12953460881) (lf 12953460881)) (node (lf 6778806307) (lf 855771900465643546) (lf 6778806307) (lf 6778806307)) (lf 3424627)) (node (node (lf 1482899) (lf 864785691555921964) (lf 1482899) (lf 1482899)) (node (lf 172627285327898) (lf 1117012562409111628) (lf 172627285327898) (lf 172627285327898)) (node (lf 1941677) (lf 8781415882289246978086) (lf 1941677) (lf 1941677)) (lf 864790088797028363)) (node (node (lf 123708011454621) (lf 8486367063997741006900) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852103) (lf 7674521149379438624776) (lf 48933703852103) (lf 48933703852103)) (lf 206716307161192) (lf 1035933476472012864)) (node (node (lf 101166882259080) (lf 1116992771199696950) (lf 101166882259080) (lf 101166882259080)) (node (lf 1080987069898621072) (lf 828750301761896460) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3309867) (lf 1117018060974129252))) (node (node (node (lf 647179) (lf 981870489130188828) (lf 647179) (lf 647179)) (node (lf 819754100241744018) (lf 8486484164185122619456) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15906676901) (lf 8191291202118238208026) (lf 15906676901) (lf 15906676901)) (lf 3473791)) (node (node (lf 120407194837147) (lf 1035922479140929580) (lf 120407194837147) (lf 120407194837147)) (node (lf 864796144030826654) (lf 136347898544204) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911055) (lf 792726999885283370) (lf 16040911055) (lf 16040911055)) (lf 1080962875676033076)) (node (node (lf 11476983971) (lf 1116991671688069172) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 738665112659066888) (lf 1663051) (lf 1663051)) (lf 17249018097) (lf 1080973870792310856)) (node (node (lf 103915460059301) (lf 8855473083357955145782) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107586587) (lf 828759097855049740) (lf 6107586587) (lf 6107586587)) (lf 3424567) (lf 774704902915325980)))) (node (node (node (node (lf 1335431) (lf 8264961085922410414108) (lf 1335431) (lf 1335431)) (node (lf 16040468655) (lf 109959619084346) (lf 16040468655) (lf 16040468655)) (node (lf 123710025195727) (lf 6493992586751244533782) (lf 123710025195727) (lf 123710025195727)) (lf 3490121)) (node (node (lf 2214731789) (lf 810742496027377708) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1035937872303718472) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108016365720617126) (lf 936853186835775520) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1080949681804935196)) (node (node (lf 2214846487) (lf 9150666019036560490540) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 8855473106447699329120) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153054011731837104) (lf 114361558171728) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1080963975187660854)) (node (node (lf 1368103) (lf 9150666023434607001652) (lf 1368103) (lf 1368103)) (node (lf 16040730831) (lf 999903580008464392) (lf 16040730831) (lf 16040730831)) (lf 3244301) (lf 1026940568519524363))) (node (node (node (lf 1122439) (lf 864776895462899740) (lf 1122439) (lf 1122439)) (node (lf 11216124826914795126800) (lf 1117015860944044090) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 141302345490641) (lf 101165136936982) (lf 141302345490641) (lf 141302345490641)) (lf 3539301)) (node (node (lf 14027071633) (lf 819749698637578284) (lf 14027071633) (lf 14027071633)) (node (lf 106115288719541) (lf 9150611991234194735176) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906463915) (lf 828759099465662500) (lf 15906463915) (lf 15906463915)) (lf 981879286095626284)) (node (node (lf 1318945) (lf 981883680853540916) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 6051162634893771505672) (lf 1630279) (lf 1630279)) (node (lf 8121147447) (lf 999907975236354118) (lf 8121147447) (lf 8121147447)) (lf 131948912001035)) (node (node (lf 11208532105) (lf 900819986133090358) (lf 11208532105) (lf 11208532105)) (node (lf 123709085573321) (lf 6493929530858903093260) (lf 123709085573321) (lf 123709085573321)) (lf 3440925) (lf 1117015860944044039))) (node (node (node (lf 1155085) (lf 981870486714155036) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320592) (lf 8855337980866691924032) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15369789603) (lf 6493992588950267789338) (lf 15369789603) (lf 15369789603)) (lf 3424633)) (node (node (lf 3691241495) (lf 8855301941074556616748) (lf 3691241495) (lf 3691241495)) (node (lf 12953559213) (lf 1080987063388209228) (lf 12953559213) (lf 12953559213)) (node (lf 1957999) (lf 909828290939273254) (lf 1957999) (lf 1957999)) (lf 98965106819124)) (node (node (lf 1008911880453079196) (lf 8043681235024925491252) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964745) (lf 828747002958528520) (lf 48933166964745) (lf 48933166964745)) (lf 140754200477880) (lf 1116998268757737483)) (node (node (lf 11611234467) (lf 8486484158687564480566) (lf 11611234467) (lf 11611234467)) (node (lf 16577519767) (lf 7453223273088327909388) (lf 16577519767) (lf 16577519767)) (lf 3440941) (lf 125352782102539))) (node (node (node (lf 1187975) (lf 9150593952646429409308) (lf 1187975) (lf 1187975)) (node (lf 169328347856932) (lf 8486511185782886891584) (lf 169328347856932) (lf 169328347856932)) (node (lf 61029942616135) (lf 828753601639006240) (lf 61029942616135) (lf 61029942616135)) (lf 810733698323546123)) (node (node (lf 981871590655615114) (lf 8265123224305089069100) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 21475368992) (lf 9150593986731289870426) (lf 21475368992) (lf 21475368992)) (node (lf 62129856913489) (lf 104465416519728) (lf 62129856913489) (lf 62129856913489)) (lf 1116991671687872523)) (node (node (lf 15235113123) (lf 8486484157588052852788) (lf 15235113123) (lf 15235113123)) (node (lf 14698504387) (lf 855777396815904776) (lf 14698504387) (lf 14698504387)) (lf 17248952513) (lf 109960223506504)) (node (node (lf 97318390243469) (lf 1080963974583681078) (lf 97318390243469) (lf 97318390243469)) (node (lf 14899962058) (lf 104465953816588) (lf 14899962058) (lf 14899962058)) (lf 3440955) (lf 6715425576528734748700)))) (node (node (node (node (lf 1597579) (lf 819740902544556060) (lf 1597579) (lf 1597579)) (node (lf 12819226791) (lf 131948912148538) (lf 12819226791) (lf 12819226791)) (node (lf 14967070927) (lf 7305658333195195957270) (lf 14967070927) (lf 14967070927)) (lf 3211601)) (node (node (lf 5435957257) (lf 8486313016404165951532) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 8265123239698251857992) (lf 101717107859607) (lf 101717107859607)) (node (lf 57731273498697) (lf 891800693055733792) (lf 57731273498697) (lf 57731273498697)) (lf 85771236130844)) (node (node (lf 6375596055) (lf 7379517383576880857140) (lf 6375596055) (lf 6375596055)) (node (lf 9445602263833815416992) (lf 1080987064327864416) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1153054011597390000) (lf 108864402554950) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 100064014286859)) (node (node (lf 10847144912192639614982) (lf 100060658876470) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966972615) (lf 891787498916200456) (lf 14966972615) (lf 14966972615)) (lf 3244303) (lf 1080983766665396314))) (node (node (node (lf 9740205138888510980100) (lf 8486367050803601473564) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12953460911) (lf 1117018059967332410) (lf 12953460911) (lf 12953460911)) (node (lf 140752589668560) (lf 1071961174986047510) (lf 140752589668560) (lf 140752589668560)) (lf 3285391)) (node (node (lf 1812127763) (lf 981879282807029804) (lf 1812127763) (lf 1812127763)) (node (lf 136902151184567) (lf 1035937873914544200) (lf 136902151184567) (lf 136902151184567)) (node (lf 15235375275) (lf 792723701350400036) (lf 15235375275) (lf 15235375275)) (lf 1080958476085461003)) (node (node (lf 4362346513) (lf 1080962874132086836) (lf 4362346513) (lf 4362346513)) (node (lf 13490512067) (lf 6051207670890045292552) (lf 13490512067) (lf 13490512067)) (node (lf 16712130791) (lf 1071967769371279434) (lf 16712130791) (lf 16712130791)) (lf 900825487650652224)) (node (node (lf 12416589989) (lf 8855337975369133785142) (lf 12416589989) (lf 12416589989)) (node (lf 123709085524113) (lf 6493947545257412608012) (lf 123709085524113) (lf 123709085524113)) (lf 3211559) (lf 123154363039840))) (node (node (node (lf 81000834017446539126980612) (lf 1080949679992700956) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1008911876090331200) (lf 3959873587) (lf 3959873587)) (node (lf 1859779) (lf 7674611231267590848538) (lf 1859779) (lf 1859779)) (lf 3539321)) (node (node (lf 819742003734659206) (lf 8265042159511796252716) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 1080989262411497548) (lf 12684992669) (lf 12684992669)) (node (lf 69826438291535) (lf 101166210678822) (lf 69826438291535) (lf 69826438291535)) (lf 1008905279020367879)) (node (node (lf 1335331) (lf 8855337974269622157364) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 7305631303900850290696) (lf 57729796874249) (lf 57729796874249)) (lf 2105581) (lf 109960491532360)) (node (node (lf 26941055131685) (lf 8412724203990356328502) (lf 26941055131685) (lf 26941055131685)) (node (lf 16510402710) (lf 7305658327697637818380) (lf 16510402710) (lf 16510402710)) (lf 3309873) (lf 126453166358630))) (node (node (node (lf 1302667) (lf 9150611967044938924060) (lf 1302667) (lf 1302667)) (node (lf 12148170917) (lf 8486529200181396406336) (lf 12148170917) (lf 12148170917)) (node (lf 108203214782563847118798918) (lf 765699904562872352) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 900805692213133323)) (node (node (lf 2214830107) (lf 9150566939844758159404) (lf 2214830107) (lf 2214830107)) (node (lf 106115691389105) (lf 9150612001129799385178) (lf 106115691389105) (lf 106115691389105)) (node (lf 1657386792662138960) (lf 96764003287088) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 100064618299446)) (node (node (lf 55528894275619) (lf 8412724202890844700724) (lf 55528894275619) (lf 55528894275619)) (node (lf 1495239061920104460) (lf 855780695350837256) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3318163) (lf 123154631229516)) (node (node (lf 8707709976289488486540) (lf 981890277923356730) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 794715) (lf 936853185493598220) (lf 794715) (lf 794715)) (lf 3375425) (lf 810733699934355484))))) (node (node (node (node (node (lf 286725) (lf 8855247889082935050268) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 109956263641146) (lf 7449485359) (lf 7449485359)) (node (lf 630813) (lf 8781541968785162420236) (lf 630813) (lf 630813)) (lf 3547567)) (node (node (lf 1695879) (lf 9150666010240467468316) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 9150620994035402981440) (lf 1499191) (lf 1499191)) (node (lf 135805726941383) (lf 8781442900588476366880) (lf 135805726941383) (lf 135805726941383)) (lf 1008892084880637963)) (node (node (lf 10537361549) (lf 9150593961442522431532) (lf 10537361549) (lf 10537361549)) (node (lf 106115557171361) (lf 9150666044325327929434) (lf 106115557171361) (lf 106115557171361)) (node (lf 132507192107185) (lf 130854635896942) (lf 132507192107185) (lf 132507192107185)) (lf 1008906378532012039)) (node (node (lf 15369281699) (lf 8486529193584326639668) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 891813890416492552) (lf 5302214727) (lf 5302214727)) (lf 3383707) (lf 126450682920971))) (node (node (node (lf 872488965) (lf 1008892084880883740) (lf 872488965) (lf 872488965)) (node (lf 62125695688749) (lf 1035947767908483130) (lf 62125695688749) (lf 62125695688749)) (node (lf 6510338129) (lf 765694407004733462) (lf 6510338129) (lf 6510338129)) (lf 3277151)) (node (node (lf 10805715085) (lf 7379517379178834346028) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 8412724213885960978504) (lf 135802505322647) (lf 135802505322647)) (node (lf 62129454227529) (lf 999887085186564128) (lf 62129454227529) (lf 62129454227529)) (lf 864785690750451723)) (node (node (lf 10671579287) (lf 8486322028001467220020) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 9150666049822886068324) (lf 13624729795) (lf 13624729795)) (node (lf 2023651) (lf 114361960824912) (lf 2023651) (lf 2023651)) (lf 9328754746)) (node (node (lf 12282355879) (lf 1116992771199549494) (lf 12282355879) (lf 12282355879)) (node (lf 62127843418185) (lf 936823496263729160) (lf 62127843418185) (lf 62127843418185)) (lf 3211543) (lf 1026943867054456843))) (node (node (node (lf 221195) (lf 8043681221830785957916) (lf 221195) (lf 221195)) (node (lf 16174686381) (lf 131949851967546) (lf 16174686381) (lf 16174686381)) (node (lf 1859683) (lf 82470352125974) (lf 1859683) (lf 1859683)) (lf 3441009)) (node (node (lf 12013723795) (lf 1116987273641410604) (lf 12013723795) (lf 12013723795)) (node (lf 1116998273120780468) (lf 1026940568519524428) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 130857051963562) (lf 104464611344420) (lf 130857051963562) (lf 130857051963562)) (lf 819754097288069172)) (node (node (lf 123708011454623) (lf 8043645206227906461748) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503777987) (lf 855766401699463176) (lf 15503777987) (lf 15503777987)) (lf 2023607) (lf 1008911878707740736)) (node (node (lf 96768164659336) (lf 1026920777310109750) (lf 96768164659336) (lf 96768164659336)) (node (lf 1080978823360086160) (lf 8191048000041778364428) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3162411) (lf 1080989262411497479))) (node (node (node (lf 94568470126730) (lf 8486484144393913319452) (lf 94568470126730) (lf 94568470126730)) (node (lf 12148170899) (lf 105561572606016) (lf 12148170899) (lf 12148170899)) (node (lf 195719848542244) (lf 909831588668850202) (lf 195719848542244) (lf 195719848542244)) (lf 3383707)) (node (node (lf 1269787) (lf 981879282807177260) (lf 1269787) (lf 1269787)) (node (lf 105565935550638) (lf 126452293746764) (lf 105565935550638) (lf 105565935550638)) (node (lf 16175194287) (lf 91266445148198) (lf 16175194287) (lf 16175194287)) (lf 1026919680415924276)) (node (node (lf 11476967587) (lf 1026919677798481972) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 7453223270889304653832) (lf 114912455614601) (lf 114912455614601)) (lf 210015244697710) (lf 1026930675263766600)) (node (node (lf 1351106279510458380) (lf 8855464076158700388406) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8120901705) (lf 855777397084340236) (lf 8120901705) (lf 8120901705)) (lf 3522869) (lf 136348502573176)))) (node (node (node (node (lf 548899) (lf 7379517370382741323804) (lf 548899) (lf 548899)) (node (lf 11879702699) (lf 1035937872303685690) (lf 11879702699) (lf 11879702699)) (node (lf 69825498701855) (lf 828750302432985110) (lf 69825498701855) (lf 69825498701855)) (lf 3293511)) (node (node (lf 7600842271574581133446) (lf 810742494819418156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1396180759362289686) (lf 981894675969966152) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1108016365720846502) (lf 936849888300892192) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035913683047514123)) (node (node (lf 846764701413228684) (lf 1026915281496997932) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197695649) (lf 8855464099248444571744) (lf 141300197695649) (lf 141300197695649)) (node (lf 132507057660081) (lf 1071965575314260038) (lf 132507057660081) (lf 132507057660081)) (lf 1026920779659116598)) (node (node (lf 15369347237) (lf 8855473082258443518004) (lf 15369347237) (lf 15369347237)) (node (lf 14027448523) (lf 999900281473581064) (lf 14027448523) (lf 14027448523)) (lf 3326217) (lf 136348770959436))) (node (node (node (lf 188423) (lf 1116978477548388380) (lf 188423) (lf 188423)) (node (lf 62125695672337) (lf 1026943867054456890) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332689952801) (lf 104465953898518) (lf 53332689952801) (lf 53332689952801)) (lf 3391845)) (node (node (lf 11879456905) (lf 8486322023603420708908) (lf 11879456905) (lf 11879456905)) (node (lf 9076626847213796245654) (lf 1008916276150272072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16040960227) (lf 855777398694952996) (lf 16040960227) (lf 16040960227)) (lf 94563100622859)) (node (node (lf 14966579351) (lf 864790088797077556) (lf 14966579351) (lf 14966579351)) (node (lf 1876163) (lf 1080990362862747750) (lf 1876163) (lf 1876163)) (node (lf 2023543) (lf 130854635290728) (lf 2023543) (lf 2023543)) (lf 123154631229498)) (node (node (lf 8486322024707295297670) (lf 8412580088802280210486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901283135817486237712) (lf 999873891047030792) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3277083) (lf 1080987064931844192))) (node (node (node (lf 1269899) (lf 8855337961075482624028) (lf 1269899) (lf 1269899)) (node (lf 16174817457) (lf 8265042170506912530496) (lf 16174817457) (lf 16174817457)) (node (lf 15504023779) (lf 7674566195271317061658) (lf 15504023779) (lf 15504023779)) (lf 3252619)) (node (node (lf 1482909) (lf 8043645201829859950636) (lf 1482909) (lf 1482909)) (node (lf 1414162721943142426) (lf 119855223881804) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16175177957) (lf 828759099599880230) (lf 16175177957) (lf 16175177957)) (lf 864790093830291508)) (node (node (lf 123708011454609) (lf 8855301945472603127860) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874311) (lf 675614716802023432) (lf 57729796874311) (lf 57729796874311)) (lf 206716307161176) (lf 1080969472745799744)) (node (node (lf 1400875) (lf 100064014467126) (lf 1400875) (lf 1400875)) (node (lf 16577716423) (lf 855771899526119436) (lf 16577716423) (lf 16577716423)) (lf 3326251) (lf 1117018059967332363))) (node (node (node (lf 647215) (lf 8412724189696705167388) (lf 647215) (lf 647215)) (node (lf 1482805) (lf 8855419045659984740416) (lf 1482805) (lf 1482805)) (node (lf 129757741858980) (lf 8781650062872800903194) (lf 129757741858980) (lf 129757741858980)) (lf 3539327)) (node (node (lf 120407060603027) (lf 1080958476085723180) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015575691422) (lf 8412724223781565628506) (lf 105015575691422) (lf 105015575691422)) (node (lf 16040911023) (lf 936853187506864170) (lf 16040911023) (lf 16040911023)) (lf 1080962874132037643)) (node (node (lf 12013854883) (lf 98964502839348) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 828753600028393480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249018081) (lf 1080973871060746312)) (node (node (lf 95119232770189) (lf 9150620988537844842550) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107521051) (lf 855780695619272716) (lf 6107521051) (lf 6107521051)) (lf 3522871) (lf 8043555121041219354652)))) (node (node (node (node (lf 1597575) (lf 8412535038512355262492) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 119852807847994) (lf 11745452199) (lf 11745452199)) (node (lf 123710025195679) (lf 738672809240461334) (lf 123710025195679) (lf 123710025195679)) (lf 3195211)) (node (node (lf 3288473613) (lf 8043591158634331406380) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 1080973869248512072) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076870067985174806694) (lf 104464342777888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1116978477548142603)) (node (node (lf 6375612447) (lf 1080958477025542188) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595545760) (lf 9150621011627589025888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1085498367919390896) (lf 122058139484248) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1080963973643681803)) (node (node (lf 56628540137507) (lf 1080962875072053300) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893198023) (lf 104462732296200) (lf 13893198023) (lf 13893198023)) (lf 3326221) (lf 1026940571136852058))) (node (node (node (lf 1237127) (lf 8043645193033766928412) (lf 1237127) (lf 1237127)) (node (lf 11216124835161333678096) (lf 123153758814266) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123710025113761) (lf 891817189890899990) (lf 123710025113761) (lf 123710025113761)) (lf 3457383)) (node (node (lf 14027202705) (lf 864785690750566444) (lf 14027202705) (lf 14027202705)) (node (lf 12416639157) (lf 1026930674659786824) (lf 12416639157) (lf 12416639157)) (node (lf 16040878283) (lf 855780697229885476) (lf 16040878283) (lf 16040878283)) (lf 1008900880973791243)) (node (node (lf 4362346525) (lf 1008905279020417076) (lf 4362346525) (lf 4362346525)) (node (lf 12027628456416746422278) (lf 6272523563778688778248) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8523800679) (lf 108858631192646) (lf 8523800679) (lf 8523800679)) (lf 136347495383051)) (node (node (lf 12416589991) (lf 8265042165009354391606) (lf 12416589991) (lf 12416589991)) (node (lf 132505178595529) (lf 6051225687487578062860) (lf 132505178595529) (lf 132505178595529)) (lf 3178785) (lf 1117015861950873696))) (node (node (node (lf 42334217805837) (lf 1008892084881031196) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 9150485886046581620800) (lf 1466419) (lf 1466419)) (node (lf 1892579) (lf 828753601236353050) (lf 1892579) (lf 1892579)) (lf 3449251)) (node (node (lf 10256632915856606773254) (lf 9150449846254446313516) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 1117015860944044108) (lf 12953559197) (lf 12953559197)) (node (lf 69826572574823) (lf 936849888703545382) (lf 69826572574823) (lf 69826572574823)) (lf 98961147199499)) (node (node (lf 8265006124671624773776) (lf 8265042163909842763828) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259986953) (lf 7674539163777948139528) (lf 57729259986953) (lf 57729259986953)) (lf 140754200477880) (lf 105562176995392)) (node (node (lf 11745452195) (lf 8855419040162426601526) (lf 11745452195) (lf 11745452195)) (node (lf 16510599366) (lf 738667311682322444) (lf 16510599366) (lf 16510599366)) (lf 3457325) (lf 1080990363466727526))) (node (node (node (lf 1302673) (lf 1008892086894460956) (lf 1302673) (lf 1302673)) (node (lf 20669964324) (lf 8855446067257749012544) (lf 20669964324) (lf 20669964324)) (node (lf 61029942616103) (lf 747685504979615776) (lf 61029942616103) (lf 61029942616103)) (lf 85765799510027)) (node (node (lf 981871590588432522) (lf 8412697176895033917484) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926222913568) (lf 1008926171754922074) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856913457) (lf 104465416650800) (lf 62129856913457) (lf 62129856913457)) (lf 1116991672963498036)) (node (node (lf 8338730055520019054755) (lf 8855419039062914973748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 981897982089117834) (lf 7453250292487068925960) (lf 981897982089117834) (lf 981897982089117834)) (lf 17248821441) (lf 119852807847947)) (node (node (lf 6936768500368374268044) (lf 1116992771602710582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14899962010) (lf 101164465717260) (lf 14899962010) (lf 14899962010)) (lf 3473723) (lf 810733698726395932)))) (node (node (node (node (lf 1335443) (lf 864776894657544220) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 136347495530554) (lf 16040452263) (lf 16040452263)) (node (lf 14967070879) (lf 747680007421476886) (lf 14967070879) (lf 14967070879)) (lf 3244369)) (node (node (lf 3288604689) (lf 9150395803058917769260) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 8412697192288196706376) (lf 105015642841239) (lf 105015642841239)) (node (lf 66528037642343) (lf 891800694129475616) (lf 66528037642343) (lf 66528037642343)) (lf 810742494416699399)) (node (node (lf 10805829787) (lf 819754093328646196) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1117015861346893920) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 108864402686022) (lf 974947) (lf 974947)) (lf 105557411708939)) (node (node (lf 88859811120685952352403462) (lf 981884780365168694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 8191246156226359771144) (lf 16040714439) (lf 16040714439)) (lf 3260687) (lf 1117012563684425818))) (node (node (node (lf 13490069641) (lf 8855301932278463594524) (lf 13490069641) (lf 13490069641)) (node (lf 16174686383) (lf 125352782102586) (lf 16174686383) (lf 16174686383)) (node (lf 123709957996704) (lf 891795195497594902) (lf 123709957996704) (lf 123709957996704)) (lf 3309935)) (node (node (lf 1237139) (lf 1008900880973905964) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 9150666034429723279432) (lf 16711622839) (lf 16711622839)) (node (lf 130857723248842) (lf 104465954013220) (lf 130857723248842) (lf 130857723248842)) (lf 1116987274648551468)) (node (node (lf 6510092321) (lf 1116991671687921716) (lf 6510092321) (lf 6510092321)) (node (lf 127007083520195) (lf 6124994647185017716744) (lf 127007083520195) (lf 127007083520195)) (node (lf 2040055) (lf 114356189331536) (lf 2040055) (lf 2040055)) (lf 105562176585792)) (node (node (lf 12416491657) (lf 9150485880549023481910) (lf 12416491657) (lf 12416491657)) (node (lf 132505178546321) (lf 828747003226963980) (lf 132505178546321) (lf 132505178546321)) (lf 3227943) (lf 123153758814219))) (node (node (node (lf 95118293082253) (lf 1116978477548535836) (lf 95118293082253) (lf 95118293082253)) (node (lf 3959840803) (lf 1026926274868248640) (lf 3959840803) (lf 3959840803)) (node (lf 1859747) (lf 765696604954247194) (lf 1859747) (lf 1859747)) (lf 3187075)) (node (node (lf 2214780937) (lf 8486403088396713525292) (lf 2214780937) (lf 2214780937)) (node (lf 864795044384964764) (lf 1117018059967332428) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 69826438291503) (lf 1071957877524906022) (lf 69826438291503) (lf 69826438291503)) (lf 1008905281637974068)) (node (node (lf 2617548835) (lf 9150485879449511854132) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745161) (lf 720650713075810312) (lf 57730333745161) (lf 57730333745161)) (lf 2105533) (lf 981894679258415176)) (node (node (lf 26941055131661) (lf 8486511180285328752694) (lf 26941055131661) (lf 26941055131661)) (node (lf 135254830006422) (lf 7453232280287582666764) (lf 135254830006422) (lf 135254830006422)) (lf 3375413) (lf 1117024658043895920))) (node (node (node (lf 1433739) (lf 1026906485403975708) (lf 1433739) (lf 1433739)) (node (lf 12685090997) (lf 8855464081656258527296) (lf 12685090997) (lf 12685090997)) (node (lf 108203214782563847118798886) (lf 855780696961450016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 85767007469579)) (node (node (lf 2214830093) (lf 981879285223211052) (lf 2214830093) (lf 2214830093)) (node (lf 106115691389089) (lf 1026940570264436826) (lf 106115691389089) (lf 106115691389089)) (node (lf 1657386792662138928) (lf 108864403341382) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 100059450884107)) (node (node (lf 55528894341157) (lf 8486511179185817124916) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 7305703361494888349704) (lf 5436465227) (lf 5436465227)) (lf 3350935) (lf 125353386082380)) (node (node (lf 8707709974640019669132) (lf 1008911876090232890) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 745549) (lf 104463000600588) (lf 745549) (lf 745549)) (lf 3408193) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 548869) (lf 9150395794262824747036) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 981894675969933370) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 909804097522712588) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 1433759) (lf 1080949680932519964) (lf 1433759) (lf 1433759)) (node (lf 30239992635415) (lf 1035933475868033088) (lf 30239992635415) (lf 30239992635415)) (node (lf 131407143297191) (lf 104465953980448) (lf 131407143297191) (lf 131407143297191)) (lf 1008892087766876188)) (node (node (lf 10805813389) (lf 1008900882987483180) (lf 10805813389) (lf 10805813389)) (node (lf 106115557105825) (lf 1080983765792981082) (lf 106115557105825) (lf 106115557105825)) (node (lf 141303419363537) (lf 936857586492899398) (lf 141303419363537) (lf 141303419363537)) (lf 1008906381149601846)) (node (node (lf 125905692565667) (lf 8855464075059188760628) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 909828288926007304) (lf 6375989323) (lf 6375989323)) (lf 3178761) (lf 131950724382796))) (node (node (node (lf 2483101701) (lf 1026906483658801180) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 1080983764853276730) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510338081) (lf 7453277321781414592534) (lf 6510338081) (lf 6510338081)) (lf 3318163)) (node (node (lf 11879456909) (lf 819749695282135084) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 8486511190180933402696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66527500738633) (lf 1071944679627227168) (lf 66527500738633) (lf 66527500738633)) (lf 900814488306286599)) (node (node (lf 12819095707) (lf 8855256909476329340980) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1080989263351119972) (lf 15235342531) (lf 15235342531)) (node (lf 2023603) (lf 122058542137432) (lf 2023603) (lf 2023603)) (lf 119856096297018)) (node (node (lf 15503581351) (lf 7379562420672666271798) (lf 15503581351) (lf 15503581351)) (node (lf 62128917192781) (lf 999873890375893000) (lf 62128917192781) (lf 62128917192781)) (lf 3277079) (lf 1026943869671735392))) (node (node (node (lf 352267) (lf 8265042150715703230492) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 136347898544186) (lf 106114751766673) (lf 106114751766673)) (node (lf 6913040483) (lf 1071939182069088278) (lf 6913040483) (lf 6913040483)) (lf 3457393)) (node (node (lf 12147990675) (lf 94566456180780) (lf 12147990675) (lf 12147990675)) (node (lf 172627285393450) (lf 1035947767908483148) (lf 172627285393450) (lf 172627285393450)) (node (lf 1974509) (lf 90166933520420) (lf 1974509) (lf 1974509)) (lf 819754091852234763)) (node (node (lf 106113677893777) (lf 8265006135112823734324) (lf 106113677893777) (lf 106113677893777)) (node (lf 8486430125394151096454) (lf 7305586267904576503816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2039929) (lf 1008911876090232843)) (node (node (lf 101166211170440) (lf 1035927976699068470) (lf 101166211170440) (lf 101166211170440)) (node (lf 1080987069898670224) (lf 693631315408535564) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195179) (lf 1080989263955099748))) (node (node (node (lf 139275) (lf 8855419025868775440412) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 8265123235300205346880) (lf 12282388643) (lf 12282388643)) (node (lf 195720049893412) (lf 104463940124698) (lf 195720049893412) (lf 195720049893412)) (lf 3408255)) (node (node (lf 50031738724379) (lf 1008900880974053420) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550622) (lf 1117024657037197388) (lf 105565935550622) (lf 105565935550622)) (node (lf 132507192058063) (lf 828759099868315690) (lf 132507192058063) (lf 132507192058063)) (lf 1035926879402246196)) (node (node (lf 12013838499) (lf 1035926877187440692) (lf 12013838499) (lf 12013838499)) (node (lf 14027399305) (lf 7674584199774221926408) (lf 14027399305) (lf 14027399305)) (lf 210015244697694) (lf 1026930675532202056)) (node (node (lf 1351104630041640972) (lf 9150611981338590085174) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1794139) (lf 7305676342096147333132) (lf 1794139) (lf 1794139)) (lf 3359031) (lf 6641602571436743295004)))) (node (node (node (node (lf 1138823) (lf 819740899189112860) (lf 1138823) (lf 1138823)) (node (lf 11879702695) (lf 1080973869248479290) (lf 11879702695) (lf 11879702695)) (node (lf 12913153249393756454942) (lf 855771900197208086) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342663)) (node (node (lf 1187857) (lf 7084360466799689891884) (lf 1187857) (lf 1187857)) (node (lf 11437512780695877238806) (lf 1008916274136842312) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1071983720075411622) (lf 101165807894560) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1035913685531148316)) (node (node (lf 1302559) (lf 9150620983040286703660) (lf 1302559) (lf 1302559)) (node (lf 141300197630113) (lf 9150612004428334268512) (lf 141300197630113) (lf 141300197630113)) (node (lf 141303419117745) (lf 111063023288394) (lf 141303419117745) (lf 141303419117745)) (lf 1026920777309929483)) (node (node (lf 15369412773) (lf 9150620987438333214772) (lf 15369412773) (lf 15369412773)) (node (lf 14027448519) (lf 101164197412872) (lf 14027448519) (lf 14027448519)) (lf 3178765) (lf 8456339467))) (node (node (node (lf 319495) (lf 85770363158556) (lf 319495) (lf 319495)) (node (lf 62126769446929) (lf 1035951066443415610) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510288929) (lf 936849887629803542) (lf 6510288929) (lf 6510288929)) (lf 3424613)) (node (node (lf 14026940553) (lf 8855256905078282829868) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651826838) (lf 8486529204579442917448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040960203) (lf 7453250307880231714852) (lf 16040960203) (lf 16040960203)) (lf 94567328743468)) (node (node (lf 14966841503) (lf 900818886352912436) (lf 14966841503) (lf 14966841503)) (node (lf 1876169) (lf 1117019159881777254) (lf 1876169) (lf 1876169)) (node (lf 8523817079) (lf 936857580050448454) (lf 8523817079) (lf 8523817079)) (lf 125351036928011)) (node (node (lf 11879637157) (lf 8486367065097252634678) (lf 11879637157) (lf 11879637157)) (node (lf 101553901350691461298487312) (lf 6051207673089068548108) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293467) (lf 1080987063388209163))) (node (node (node (lf 1400971) (lf 9150485866255372320796) (lf 1400971) (lf 1400971)) (node (lf 16174686353) (lf 8412616123096857378880) (lf 16174686353) (lf 16174686353)) (node (lf 1876195) (lf 720660608680460314) (lf 1876195) (lf 1876195)) (lf 3375481)) (node (node (lf 12080873618) (lf 8265006130714777223212) (lf 12080873618) (lf 12080873618)) (node (lf 1414162721943142426) (lf 1026943867054456908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16175177901) (lf 104465954029606) (lf 16175177901) (lf 16175177901)) (lf 900818890580885556)) (node (node (lf 864779649745649808) (lf 864790092957876276) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453641) (lf 675614717875765256) (lf 44535120453641) (lf 44535120453641)) (lf 206716307046488) (lf 1080969471201902603)) (node (node (lf 10994466657705893576714) (lf 8265123229802647207990) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966907031) (lf 828752500785184780) (lf 14966907031) (lf 14966907031)) (lf 3375405) (lf 1117018061242564708))) (node (node (node (lf 81605370723245044590002182) (lf 8486511165991677591580) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 169328347856932) (lf 9150566950839874437184) (lf 169328347856932) (lf 169328347856932)) (node (lf 1892455) (lf 855774099891585056) (lf 1892455) (lf 1892455)) (lf 774704900767711243)) (node (node (lf 711654513434574986) (lf 1116987273641558060) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1581121) (lf 8486511200076538052698) (lf 1581121) (lf 1581121)) (node (lf 1080995317645164718) (lf 104465013997610) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080962875944468532)) (node (node (lf 15235080355) (lf 8265123228703135580212) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 747672310840082440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17249018049) (lf 1117002667811340360)) (node (node (lf 130303739125925) (lf 1035927978309894198) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232909840411) (lf 7674638245168773726220) (lf 52232909840411) (lf 52232909840411)) (lf 3359035) (lf 8264916049926136627228)))) (node (node (node (node (lf 1204363) (lf 8855256896282189807644) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 123151745384506) (lf 12819226795) (lf 12819226795)) (node (lf 15101321423) (lf 828753600967917590) (lf 15101321423) (lf 15101321423)) (lf 3391821)) (node (node (lf 2214731785) (lf 8264952087519248678956) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091751) (lf 1117002666804346952) (lf 105015777091751) (lf 105015777091751)) (node (lf 62129454243941) (lf 999903581619077152) (lf 62129454243941) (lf 62129454243941)) (lf 1116978478823964700)) (node (node (lf 2080595991) (lf 1116987274044571692) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595480224) (lf 1035951068054077536) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445818464107209818288) (lf 12348883032) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1116992772206690358)) (node (node (lf 10846928735012479320070) (lf 1116991672091082804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966972619) (lf 1071961174046523400) (lf 14966972619) (lf 14966972619)) (lf 3162383) (lf 1080983764853276679))) (node (node (node (lf 1368199) (lf 8265006121918684200988) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 1035953265466703930) (lf 11879702701) (lf 11879702701)) (node (lf 141302345490593) (lf 104463671689238) (lf 141302345490593) (lf 141302345490593)) (lf 3228009)) (node (node (lf 7674638256168252833928) (lf 900814488306401324) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136901614297269) (lf 8855473093253559795784) (lf 136901614297269) (lf 136901614297269)) (node (lf 16040878251) (lf 7453277329477995986980) (lf 16040878251) (lf 16040878251)) (lf 1008900883859898412)) (node (node (lf 6509830173) (lf 1026919677798334516) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 6493884492663606050824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800631) (lf 999907975907491910) (lf 8523800631) (lf 8523800631)) (lf 136348770959418)) (node (node (lf 11879637129) (lf 8412616117599299239990) (lf 11879637129) (lf 11879637129)) (node (lf 132506252353743) (lf 6125012663782550487052) (lf 132506252353743) (lf 132506252353743)) (lf 3195173) (lf 1117015860944044043))) (node (node (node (lf 80999653353768227677749252) (lf 1026906483658948636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 900825487046672448) (lf 3691421747) (lf 3691421747)) (node (lf 15504007363) (lf 828755800259641370) (lf 15504007363) (lf 15504007363)) (lf 3473785)) (node (node (lf 12282159251) (lf 900814488574951468) (lf 12282159251) (lf 12282159251)) (node (lf 12685058221) (lf 123153758814284) (lf 12685058221) (lf 12685058221)) (node (lf 69826572574799) (lf 101166210547750) (lf 69826572574799) (lf 69826572574799)) (lf 98965375254580)) (node (node (lf 1008911880453079184) (lf 8412616116499787612212) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57730333810761) (lf 828750301493461000) (lf 57730333810761) (lf 57730333810761)) (lf 16712122552) (lf 105561572507659)) (node (node (lf 783720904639398026) (lf 9150566945342316298294) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14899789974) (lf 6272640659568023879692) (lf 14899789974) (lf 14899789974)) (lf 3178801) (lf 1117019160485757030))) (node (node (node (lf 1433745) (lf 8486529180390187106332) (lf 1433745) (lf 1433745)) (node (lf 12416622771) (lf 9150593972437638709312) (lf 12416622771) (lf 12416622771)) (node (lf 57731273252903) (lf 855777398426517536) (lf 57731273252903) (lf 57731273252903)) (lf 85771235573788)) (node (node (lf 1286173) (lf 8486484153190006341676) (lf 1286173) (lf 1286173)) (node (lf 175926222913568) (lf 8486529214475047567450) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856716849) (lf 7674755358550294872112) (lf 62129856716849) (lf 62129856716849)) (lf 98965107228724)) (node (node (lf 1351717) (lf 9150566944242804670516) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 765686709349597192) (lf 44535388921869) (lf 44535388921869)) (lf 1157561459784024256) (lf 119856096297036)) (node (node (lf 8707709976289488486564) (lf 900825483422728250) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122060489179290) (lf 101164465848332) (lf 122060489179290) (lf 122060489179290)) (lf 3522875) (lf 7084360458003596869660)))) (node (node (node (node (lf 1597587) (lf 900805692213379100) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 8456339514) (lf 16040583343) (lf 16040583343)) (node (lf 1008928926708908190) (lf 747680008495218710) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673)) (node (node (lf 5436088337) (lf 810742499382820908) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 8855419050058031251528) (lf 100617327796375) (lf 100617327796375)) (node (lf 62129454243913) (lf 936836690403262496) (lf 62129454243913) (lf 62129454243913)) (lf 810742494416699403)) (node (node (lf 10805829783) (lf 8043600170231632674868) (lf 10805829783) (lf 10805829783)) (node (lf 1630403) (lf 8855473108646722584676) (lf 1630403) (lf 1630403)) (node (lf 974899) (lf 1071965575716913222) (lf 974899) (lf 974899)) (lf 109960223064122)) (node (node (lf 11745419427) (lf 1008906378532044854) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 891787499989942280) (lf 16040845519) (lf 16040845519)) (lf 3293455) (lf 119855828156506))) (node (node (node (lf 109960827576454) (lf 9150449837458353291292) (lf 109960827576454) (lf 109960827576454)) (node (lf 132504104607919) (lf 1080990361923141690) (lf 132504104607919) (lf 132504104607919)) (node (lf 140752589668512) (lf 891795196571336726) (lf 140752589668512) (lf 140752589668512)) (lf 3342703)) (node (node (lf 1269907) (lf 1026915279751823404) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 1080973870188331080) (lf 12953526453) (lf 12953526453)) (node (lf 130857723248810) (lf 101166076330020) (lf 130857723248810) (lf 130857723248810)) (lf 1116987273641295883)) (node (node (lf 87046201075363972919820304) (lf 98964502691892) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13893181639) (lf 6272568599774962565128) (lf 13893181639) (lf 13893181639)) (node (lf 16712130743) (lf 999913473465630800) (lf 16712130743) (lf 16712130743)) (lf 105558217064459)) (node (node (lf 12416589961) (lf 900819989488533558) (lf 12416589961) (lf 12416589961)) (node (lf 132506252353681) (lf 855768600991186956) (lf 132506252353681) (lf 132506252353681)) (lf 3260711) (lf 123154631475296))) (node (node (node (lf 774704907479523466) (lf 85770363306012) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959840787) (lf 1035933474257207360) (lf 3959840787) (lf 3959840787)) (node (lf 1876069) (lf 8191120065332397817882) (lf 1876069) (lf 1876069)) (lf 3219847)) (node (node (lf 5972959255) (lf 8855337969871575646252) (lf 5972959255) (lf 5972959255)) (node (lf 106115691372719) (lf 125352782102604) (lf 106115691372719) (lf 106115691372719)) (node (lf 13503521126143398363182) (lf 891817190964641830) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1008905279020367883)) (node (node (lf 2885984291) (lf 900818889976905780) (lf 2885984291) (lf 2885984291)) (node (lf 12101532535098593321030) (lf 720650714149552136) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 1941693) (lf 1008916274136809479)) (node (node (lf 24741897609229) (lf 8855446061760190873654) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769417) (lf 747674510937079820) (lf 66526963769417) (lf 66526963769417)) (lf 3391797) (lf 1117024657037197323))) (node (node (node (lf 1695883) (lf 8855473069064303984668) (lf 1695883) (lf 1695883)) (node (lf 12416622757) (lf 9150611986836148224064) (lf 12416622757) (lf 12416622757)) (node (lf 108203214755541699262988326) (lf 7453277327278972731424) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 85771235721244)) (node (node (lf 1279039888305635340) (lf 8412724198492798189612) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197744825) (lf 8855473103149164445786) (lf 141300197744825) (lf 141300197744825)) (node (lf 1657386792661942320) (lf 114361961480272) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 864791188308672523)) (node (node (lf 10773132750418740527108) (lf 8855446060660679245876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436465223) (lf 792708307113869320) (lf 5436465223) (lf 5436465223)) (lf 3449251) (lf 125351037075467)) (node (node (lf 8707709976289488437388) (lf 1026926274868150330) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 745501) (lf 999903580276899852) (lf 745501) (lf 745501)) (lf 3440961) (lf 8264952078723155656732))))) (node (node (node (node (node (lf 286731) (lf 810733703289798684) (lf 286731) (lf 286731)) (node (lf 7449468971) (lf 1008916274136809530) (lf 7449468971) (lf 7449468971)) (node (lf 69825498701915) (lf 76972793987084) (lf 69825498701915) (lf 69825498701915)) (lf 3211591)) (node (node (lf 1695903) (lf 1116978477951549468) (lf 1695903) (lf 1695903)) (node (lf 1396146124410372118) (lf 9150666030031676768320) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 135805189808295) (lf 891813892027105312) (lf 135805189808295) (lf 135805189808295)) (lf 1026906483658555403)) (node (node (lf 12684894365) (lf 8855464070661142249516) (lf 12684894365) (lf 12684894365)) (node (lf 106115288670369) (lf 1117012562812010586) (lf 106115288670369) (lf 106115288670369)) (node (lf 141303419363505) (lf 108863999901766) (lf 141303419363505) (lf 141303419363505)) (lf 1008906378532012043)) (node (node (lf 125906229436579) (lf 9150611980239078457396) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 936849886690279432) (lf 7449731143) (lf 7449731143)) (lf 3227913) (lf 136348502523980))) (node (node (node (lf 2483134469) (lf 1035913683047759900) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605713) (lf 1117012562409111610) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332690018385) (lf 792716003695263766) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 14026940557) (lf 8043600165833586163756) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 8855446071655795523656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66528037642313) (lf 828753601907441700) (lf 66528037642313) (lf 66528037642313)) (lf 900814488306286603)) (node (node (lf 14966579355) (lf 9150404814656219037748) (lf 14966579355) (lf 14966579355)) (node (lf 1646787) (lf 1117018060370149476) (lf 1646787) (lf 1646787)) (node (lf 1859763) (lf 12751536216) (lf 1859763) (lf 1859763)) (lf 123151745236999)) (node (node (lf 15503646887) (lf 8043645207327418089526) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192777) (lf 74773770731528) (lf 62128917192777) (lf 62128917192777)) (lf 3162395) (lf 1035951068658057312))) (node (node (node (lf 614411) (lf 8412616103305648078876) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 900825483691229248) (lf 132504104607917) (lf 132504104607917)) (node (lf 6778806339) (lf 6272613645666841002010) (lf 6778806339) (lf 6778806339)) (lf 3482023)) (node (node (lf 1286291) (lf 7379562415175108132908) (lf 1286291) (lf 1286291)) (node (lf 172627285393434) (lf 1080983764853276748) (lf 172627285393434) (lf 172627285393434)) (node (lf 1941733) (lf 828755801064947750) (lf 1941733) (lf 1941733)) (lf 98959939239947)) (node (node (lf 123705863938193) (lf 8412580087702768582708) (lf 123705863938193) (lf 123705863938193)) (node (lf 1646665) (lf 7453160220494521352200) (lf 1646665) (lf 1646665)) (lf 1693419988264484952) (lf 1026926274868150283)) (node (node (lf 101166882275464) (lf 1080963973643862070) (lf 101166882275464) (lf 101166882275464)) (node (lf 8855446076609906933904) (lf 8781343810401557757964) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3260715) (lf 1080989262411497483))) (node (node (node (lf 385035) (lf 9150566931048665137180) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 15369789605) (lf 936833390794637338) (lf 15369789605) (lf 15369789605)) (lf 3441023)) (node (node (lf 85232590831888008332066826) (lf 1026915279751970860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935485086) (lf 131949851967564) (lf 105565935485086) (lf 105565935485086)) (node (lf 132507192058031) (lf 855780697632538666) (lf 132507192058031) (lf 132507192058031)) (lf 1035926877187244043)) (node (node (lf 15235063971) (lf 1080962874132234292) (lf 15235063971) (lf 15235063971)) (node (lf 114362699792520) (lf 738665111585325064) (lf 114362699792520) (lf 114362699792520)) (lf 210015244632158) (lf 1035937874518523976)) (node (node (lf 97318390292645) (lf 1026920779055136822) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376087579) (lf 765688909446594572) (lf 6376087579) (lf 6376087579)) (lf 3408183) (lf 7379472334386467536924)))) (node (node (node (node (lf 1204359) (lf 8043600157037493141532) (lf 1204359) (lf 1204359)) (node (lf 12819243183) (lf 1117002666804314170) (lf 12819243183) (lf 12819243183)) (node (lf 15101321435) (lf 6272631657866327261206) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 1140957193) (lf 7379508371979579588652) (lf 1140957193) (lf 1140957193)) (node (lf 1396180759362191382) (lf 1026930672914759752) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1108012517094375590) (lf 101165808025632) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1080949679992307723)) (node (node (lf 2214846491) (lf 1035922480751755308) (lf 2214846491) (lf 2214846491)) (node (lf 7121298999747529801888) (lf 1026943868799320160) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1153054011731837136) (lf 114361558040656) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 1026920779927552054)) (node (node (lf 1026919682631049378) (lf 1035926878798266420) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966989007) (lf 104462732165128) (lf 14966989007) (lf 14966989007)) (lf 3195149) (lf 1008926172627337306))) (node (node (node (lf 581639) (lf 7379562406379015110684) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 1080987063388209210) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287299617) (lf 101165136805910) (lf 53332287299617) (lf 53332287299617)) (lf 3457381)) (node (node (lf 11879587985) (lf 9150404810258172526636) (lf 11879587985) (lf 11879587985)) (node (lf 9076653868811560468630) (lf 8855464086054305038408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906660555) (lf 765702103586127908) (lf 15906660555) (lf 15906660555)) (lf 981879282806915079)) (node (node (lf 8191210140627843104918) (lf 98961147248692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15302459586) (lf 1117024657439916144) (lf 15302459586) (lf 15302459586)) (node (lf 8121147495) (lf 936857581124190278) (lf 8121147495) (lf 8121147495)) (lf 126450682773515)) (node (node (lf 12416508069) (lf 9150449851752004452406) (lf 12416508069) (lf 12416508069)) (node (lf 101553901350691461298454544) (lf 6272568601973985820684) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326235) (lf 1080987065200279648))) (node (node (node (lf 1663115) (lf 900805695837372444) (lf 1663115) (lf 1663115)) (node (lf 132504104607889) (lf 8486403099391829803072) (lf 132504104607889) (lf 132504104607889)) (node (lf 15369789635) (lf 6272631660065350516762) (lf 15369789635) (lf 15369789635)) (lf 3408249)) (node (node (lf 1237015) (lf 8486367059599694495788) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 1035951066443415628) (lf 12953559221) (lf 12953559221)) (node (lf 15906676909) (lf 891813892429758502) (lf 15906676909) (lf 15906676909)) (lf 900818886352863243)) (node (node (lf 1008894837821505680) (lf 900818886621462580) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57730333745223) (lf 6493947543058389352456) (lf 57730333745223) (lf 57730333745223)) (lf 17181909238) (lf 1116998269764829248)) (node (node (lf 11745468587) (lf 8412697182392592056374) (lf 11745468587) (lf 11745468587)) (node (lf 16577716375) (lf 855774098549407756) (lf 16577716375) (lf 16577716375)) (lf 3391789) (lf 125353386295396))) (node (node (node (lf 1187979) (lf 8855446047466539712540) (lf 1187979) (lf 1187979)) (node (lf 20669964338) (lf 8412724209487914467392) (lf 20669964338) (lf 20669964338)) (node (lf 57731273482279) (lf 738678306798600224) (lf 57731273482279) (lf 57731273482279)) (lf 810733698323546119)) (node (node (lf 8043492070650799079562) (lf 94566456328236) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 21475369008) (lf 8855446081551400173658) (lf 21475369008) (lf 21475369008)) (node (lf 1974385) (lf 936853187909517360) (lf 1974385) (lf 1974385)) (lf 1116991672695062580)) (node (node (lf 12013887651) (lf 8412697181293080428596) (lf 12013887651) (lf 12013887651)) (node (lf 14698537163) (lf 6494019600652427411464) (lf 14698537163) (lf 14698537163)) (lf 17248952545) (lf 1117002668079775816)) (node (node (lf 103915728511141) (lf 9150666024534118629430) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610245001371) (lf 792710507210866700) (lf 122610245001371) (lf 122610245001371)) (lf 3391803) (lf 774704906270769180)))) (node (node (node (node (lf 1335435) (lf 9150404801462079504412) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 125351037075514) (lf 16040452267) (lf 16040452267)) (node (lf 15101321375) (lf 855775198732140566) (lf 15101321375) (lf 15101321375)) (lf 3178833)) (node (node (lf 3288473609) (lf 8412526040109193527340) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091735) (lf 109959619117128) (lf 105015777091735) (lf 105015777091735)) (node (lf 66527500755045) (lf 104464342908960) (lf 66527500755045) (lf 66527500755045)) (lf 85770362912779)) (node (node (lf 6375596059) (lf 7084369478396991160372) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933327044768) (lf 9150666047623862812768) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153054011731607728) (lf 122058139566174) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1116992771199516683)) (node (node (lf 10847144907794593103878) (lf 900819985864540214) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 7674737322161552801800) (lf 16040714443) (lf 16040714443)) (lf 3211535) (lf 1080983764853276683))) (node (node (node (lf 1630343) (lf 8412580074508629049372) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 1080989262411497530) (lf 106114751783085) (lf 106114751783085)) (node (lf 141302345375905) (lf 104463671820310) (lf 141302345375905) (lf 141302345375905)) (lf 3244399)) (node (node (lf 1204243) (lf 94563100737580) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 9150620998433449492552) (lf 12953526455) (lf 12953526455)) (node (lf 16040681643) (lf 7674638258362913259556) (lf 16040681643) (lf 16040681643)) (lf 1035922481355735084)) (node (node (lf 53330676293661) (lf 1035926877187293236) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 630578720528236552) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798647) (lf 936859779073704010) (lf 7986798647) (lf 7986798647)) (lf 8456192011)) (node (node (lf 12416508041) (lf 8486403093894271664182) (lf 12416508041) (lf 12416508041)) (node (lf 132506252353737) (lf 6272586616372495335436) (lf 132506252353737) (lf 132506252353737)) (lf 3162407) (lf 1117015862219309152))) (node (node (node (lf 81000833945388945089052676) (lf 1035913683047907356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 981890277923455040) (lf 3959857203) (lf 3959857203)) (node (lf 15504007331) (lf 855777398023864346) (lf 15504007331) (lf 15504007331)) (lf 3506553)) (node (node (lf 12282224791) (lf 8043681230626878980140) (lf 12282224791) (lf 12282224791)) (node (lf 12685058205) (lf 1035953265466703948) (lf 12685058205) (lf 12685058205)) (node (lf 69826572574767) (lf 999900283486847014) (lf 69826572574767) (lf 69826572574767)) (lf 981883684142137396)) (node (node (lf 1008911880453062800) (lf 8486403092794760036404) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933703852041) (lf 855771899257683976) (lf 48933703852041) (lf 48933703852041)) (lf 17181909176) (lf 109960223096904)) (node (node (lf 1417261) (lf 981884782781349942) (lf 1417261) (lf 1417261)) (node (lf 16510599318) (lf 828753600296828940) (lf 16510599318) (lf 16510599318)) (lf 3211569) (lf 126452897923174))) (node (node (node (lf 1695889) (lf 8855464061865049227292) (lf 1695889) (lf 1695889)) (node (lf 12685058227) (lf 1008911878103760960) (lf 12685058227) (lf 12685058227)) (node (lf 61029808136231) (lf 7453250305681208459296) (lf 61029808136231) (lf 61029808136231)) (lf 864776894657298443)) (node (node (lf 18143888236557) (lf 8855419034664868462636) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421881) (lf 8855464095949909688410) (lf 106115691421881) (lf 106115691421881)) (node (lf 62129454063665) (lf 909823887658270768) (lf 62129454063665) (lf 62129454063665)) (lf 98964502642699)) (node (node (lf 29140078338083) (lf 981883683269722164) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436448781) (lf 765686710423339016) (lf 5436448781) (lf 5436448781)) (lf 3187075) (lf 123151745384459)) (node (node (lf 8707655931444491223180) (lf 105558217064506) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698496154) (lf 909831587729326092) (lf 14698496154) (lf 14698496154)) (lf 3350935) (lf 7379508363183486566428)))) (node (node (node (node (lf 1597603) (lf 85767007715356) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1008926169741606970) (lf 1450033) (lf 1450033)) (node (lf 1843297) (lf 6494019608349008805910) (lf 1843297) (lf 1843297)) (lf 3211615)) (node (node (lf 5436219409) (lf 819749694074175532) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 9150566955237920948296) (lf 105015642742935) (lf 105015642742935)) (node (lf 66527500755017) (lf 8781587015776552484896) (lf 66527500755017) (lf 66527500755017)) (lf 819749693805658123)) (node (node (lf 12819112095) (lf 8264961099116549947444) (lf 12819112095) (lf 12819112095)) (node (lf 1663171) (lf 9150621013826612281444) (lf 1663171) (lf 1663171)) (node (lf 811059) (lf 114361960693840) (lf 811059) (lf 811059)) (lf 109955995090955)) (node (node (lf 12282290339) (lf 1026920777309962294) (lf 12282290339) (lf 12282290339)) (node (lf 1712209) (lf 909801897425715208) (lf 1712209) (lf 1712209)) (lf 3326223) (lf 119856096591962))) (node (node (node (lf 1138699) (lf 864776898818342940) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 1117019159478976570) (lf 12953460909) (lf 12953460909)) (node (lf 1153045214564843680) (lf 8781541974282720559126) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3375473)) (node (node (lf 1466515) (lf 1035922479140782124) (lf 1466515) (lf 1466515)) (node (lf 16711622837) (lf 1117002667207360584) (lf 16711622837) (lf 16711622837)) (node (lf 130857723052202) (lf 909831589339938852) (lf 130857723052202) (lf 130857723052202)) (lf 1116987274916986924)) (node (node (lf 106113677910173) (lf 7379562419573154644020) (lf 106113677910173) (lf 106113677910173)) (node (lf 15503794375) (lf 6493929528659879837704) (lf 15503794375) (lf 15503794375)) (node (lf 2023655) (lf 122052770775128) (lf 2023655) (lf 2023655)) (lf 105562445021248)) (node (node (lf 828759099600830600) (lf 981884780365316150) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1080987069898670280) (lf 7674539165976971395084) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3309863) (lf 1035953267681312868))) (node (node (node (lf 85771571798154) (lf 8265123215508996046876) (lf 85771571798154) (lf 85771571798154)) (node (lf 12282405043) (lf 1080969471202000960) (lf 12282405043) (lf 12282405043)) (node (lf 195720049893474) (lf 8191147086930162090010) (lf 195720049893474) (lf 195720049893474)) (lf 3416479)) (node (node (lf 5972877321) (lf 9150485875051465343020) (lf 5972877321) (lf 5972877321)) (node (lf 106115691372703) (lf 1080990361923141708) (lf 106115691372703) (lf 106115691372703)) (node (lf 16175194343) (lf 104464745562150) (lf 16175194343) (lf 16175194343)) (lf 1008905281906409524)) (node (node (lf 2886000675) (lf 981883680853688372) (lf 2886000675) (lf 2886000675)) (node (lf 14027399367) (lf 6272631650169745866760) (lf 14027399367) (lf 14027399367)) (lf 17181802684) (lf 1008916276754251848)) (node (node (lf 26941055082509) (lf 9150593966940080570422) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510288969) (lf 8781397853597086302220) (lf 6510288969) (lf 6510288969)) (lf 3424565) (lf 131950456062064))) (node (node (node (lf 1302663) (lf 9150620974244193681436) (lf 1302663) (lf 1302663)) (node (lf 12685058213) (lf 1026926276613275712) (lf 12685058213) (lf 12685058213)) (node (lf 131407143526599) (lf 7674638256163890004000) (lf 131407143526599) (lf 131407143526599)) (lf 981870486713761803)) (node (node (lf 10805813403) (lf 8486511174787770613804) (lf 10805813403) (lf 10805813403)) (node (lf 106115691323553) (lf 9150621008329054142554) (lf 106115691323553) (lf 106115691323553)) (node (lf 1657386792259289136) (lf 12752191576) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 900819990092513334)) (node (node (lf 11611185315) (lf 9150593965840568942644) (lf 11611185315) (lf 11611185315)) (node (lf 6376005711) (lf 792708308187611144) (lf 6376005711) (lf 6376005711)) (lf 3482023) (lf 125353654517836)) (node (node (lf 3288719403) (lf 1035933474257109050) (lf 3288719403) (lf 3288719403)) (node (lf 794701) (lf 7453376395475658784780) (lf 794701) (lf 794701)) (lf 3473729) (lf 8412526031313100505116))))))
set_option maxRecDepth 524288 in
private def p25417 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38a630082f09c2f0c842944e05822e180a701c2891bc717942ed465d8126009c0ef865c9b0f02c41e04d7f87f6039a32fc0bb1cb50ab62a182a6854b0a9429282ac8cbb010470145b7808216da32dc02d1bc5194e2988e16833708240cd464b822a38a22bbc02f0aed191e6bf83d68c7b00dc71f463b808238ca31cc2051c0918d61ab8d86807300a401c4059808201620e6c0450399039e02180e6866b00bc19a4333805e0cca19bc02f066d0666016819881a700ac069436b808e0daa02bc04100ad0db6023836c8a43194c29045e98ca617a2316c6530c59185632f86148b9f197c2e746278c9618d2301c65b1c61180630186008beb180c2fa45e38c06178a308c6270c2118ce32386328c1f191c307462f8c8e18ba2fbc5f70c7918762fb861c8c4b189431d46238c72188a2dac65d0b69065601681949cb709f40664e598a72153a72bc53b0aa536860268da083d301340f44373809e0dca031c04900c506ae01a81aa83ab01340ea4d5d809a35721a2c0370689036601980d8807b00c401e40ef809603ba076c04b01d9395629c8dc49a8f00d46a3405f820a017a729c11d1bd300cc6f44e5188b20082727c1e51c9b17842e9c6470ba5392e16881f49c9315ac6be4e25814237ca02fc0490146017a2d5c3f708390c5e71285aa861f0c5c2ad830e8b4f196c2d340558082024c0ef802700a9391e05e80209c8b04740454e43867e0f622cdc9d113a612544e74197805a065a036c59b00d939060508dfa9c7f02cc1c6808a9c7b02cc71dc38f011516de2db80589c7308e4045423b8476022a71bc3b70a3118163028584832b08140ca46078c0e184e32e86129c6b0134105808a9c67008c02c459f8b3e01b22cac06d0b2a196c2c280389aeb10ac6ba4e318b2a01b26f1cde3032d172631285c89c5f058c0fc460d8bee18322dbc5b700d9165e2cb806c9aeb01b41d78d750b2938b6108850e8b23161c2c84e2b841e0b9a714c1191bae0b1c713c6650bdf197c2f74e258c72171a711c6510bf915e62bc861c9b7314b42a445ed9b7217b2328c6530ca116762ce806c9c43095c1374dbf85de36fc2f64e1f9b9e09b270ec25704d9386e09282ea9c33125c6ad4df984b20b1a331c0a31bf1198633186611bad385e12b82c70bda198c32685489bdf0e44045405d80e601e402e4297806604a414b80d88b7b095c70b419b805a166c2de806d09b2066a2e2c1cd00da37bc2e245c38cb6170a2ddc64b0b75161e32585869c2f09b46d782c69c2b198c2f64e13810e0baa708c26d1c1f373c2a44e018b8a38041184e0d9ba215222c7c65d0b1d37866f082308b07160c33085649c17353c3144e05808a00b40af8e05039a38262dc8e078cba17126fec1490631018602480a700c116fe0168e048b6f165432d858c8af7012402e457980da15ec2cf45778b6e16fc2bb85790b0a182c6fe45998b3201b26fecdfd0071182632586089c0b057c0cb4e0380aa08bc2c78e018cba175a6ffc04f0716022a2ecc5790bb137f600283349bf701240304df98092041402e45a18cb616826fbc6390b5537d61af832e9be7012402f4df184320aaa2d4c65d0b51181632d86049bdf19742cb4ded823e37ae10782ff05cd03c602580f09bd302ec06c4de78af216fa6f2c149087d378e2df806d0af216720cac15f0329378603685d50cb616526efc0731bbb01d41754645857615422bfc57f0c89355629685631aa2151a2f5c18d1b3103ce02580f285cb14b46aa42e385ca021417145818b0217aa6d7cdaf0bd905ae0b5816d0a51376e1988443092537666de8dcb9b9619826ebc52d0ac936a66d485ec9bab095c6e9c54b1ba309bc6e7c64f0bbb197c2ee457d8ca215f46e6c5fd05dd372e2c1864d0a95372610f82ee857314f42b682b90aa5371e2b485509b8b15a42a74dc38a5a152a6e0c165004136fe2c185f89b7b14d42b24dbb82760bc26dcc5830bf20bc26dbc2f1051636d62fc85e58cc617926d9c13705e1177e2ef82f10afa17f26d8c6611b5f198c2ed4dad84aa09ba324c56d0582154a290c6490a4136ae05883189b53198c3264da7829211026d2c57d0bd20a2a6d1c6530bbd08f6127823d0115368610a81d49b3f15ac2a743c98cc2198c31f43bf877e01dc1e44d9d8a6a0a220f4c16303d207526cdc279017e03326b8c3231ae1366615e8d97859e0a026cac0bb0199364e6c98adf95be12542508ae095bf2b9424b8ade9b272b6c56c849b15ad363e6c78ba106962e626c8c56b0aad363e6c38ba3069e2e5a6c6c2310b6e196c2ea4d8b85a2157a6c4c077010e053a6c3c35506922e726c2c0370a7e0d126c1c031015200f22d2c6390b49360603e8083004105960b281670a5135fe29f83d5006e0e4c1a24d7d8a76153a6bdc39d011535e629183d69aef15b42ab41578a7215520a8c15700e605426bac65b0c2d35ce10884ec9ae3013c1c983729adf10c42af4d6d87ae0f5429f8d6a9acb013c18f8d649ad70e3401b835f063a0d126b4c12108660e3c20e4d67806202b41b2803c9acb0e2c1b94d638a620f842a54d6185b2157a6afc2d30abd35760b481d49ab715242308d598c9e18ae32f862a9aaf0ec41dc808a9aab15246a9c5631aa319346a7c6630cc13536298854a9a9708a427f4d4984b20b126a3c169042606aa6a2c22903c1350e1d183a715a5) (q (ReplayFast.packedGroup 6 0xdc01983d89f2700dc019853b07b13e467c8803300622d065c480dd16813e460188b549f1f0554169814e9f1b020c03883c09e47020403f803500660a9429e8f2305cd3e2e6de8f8985de3e1e300866a9f0b087c0e14f838ebe04ec39c4c2d806600c46168b8701b6322a7c0c037006a3dfe225848e9efb12dc25c84889ef7080432d45778aee065a6dbc1151b6d398e1d48e630c353de6050803c9eef36041a24f7587360d127b9c4e908a612227b8c31f06e53dbe08a80b901a5145e01581190b39144e28985590a2d3db60818ee89ed70b6408580bd01e53da6327862b08bd3d9e29785469ecb150c2944d8b8ae6362a322c53d0c8909c628f82709ec7150c1eb4f61894a117a7afc52d0a8d3b9e2268e791dce12ea7aec54307a53d6e6d1862d1dae09ba76dc021018e0532194c32900413a0e027804d1d052eee10f84fa8c8718b432147098a723c8a34acedb0c611a062a98049009a08fc0c481f28aa7154c34a872b189e19d41fe86808d2b0fe4340cf2f0e49154e35a87090ae61a042a9807d00f6013c02685230a723d42340c709189e1a0435a86bf0d2a0124025878b00a63cbc5dd879a8e131a043848f58977703945dd4f598f6e3cbc1fc879a9eaf077c5f047098d6a35da380c3a309f10fd6027804b07e91a0679387010e121a047978f4c8d033cbc33ec68107f619f23b2cd4f0ac51c2662787650e113d56265855e8ecb14c462782d3009e013406586df1c42178c32c8e790eca1ebc7a9c5711dc91c0620087011e5e3d4c1fc86809ea73cbc06583f90dae3cfc6b14f518982130c26284ec9e9f13442b14f4b89be144279fc64f19cf177471046b599ce3d2c79786b11e7e313c1fc86b49e9708fc7a54f4d88060ff43ba4f4b85a23d26024804d1c613d1e23087c18c5e17823b2c5490942126c25387c11c861d927a1c2d1009201341238f38989f0b4c024804b189d390e29f8e4299cf339c79f47019e5e0fe43804ce7857a0b4c794830705f63d1c7a18049009a339c0ef8be29e870af41698f29060e0bec7a3804d1956013c02681d7002e3d0a7a3c1d7009e012402680171e823d0c5e74f45802a03327a1ce79031d3d060ee81d917d5314632785dd1c392f3e5e781db1965313e0a4810a97670124026804b1766313c0ed8c509e7f005479ec2bd01993cde16a8f369e7715fc27c4f39899a07e279bc18903f53cce2988f329e6b17bc2f34da59b4a199a799c28b0a96160432c4f319d0a12fa797c04f00960fda796c53104b209bc6f1828a9e5714c412c8db69e530124025810a9e4f005403c80d897e72fcc07b8c8c9e4b0ff43924f238ada154a0b7c16f02e214a2790c06105b237ca78fc0b3078932de04b8099196d3c7629985629e3702bc78cc11f01153c5e05781210115079e10581e71e2b058c0ea42e1841e0bfc1704ab5894a128455a4f138936127c24b8aae8cc319843264ce39a82338c23b8d329e231284787c4651ab21522786c3cb1d3d3c2e19c8020983300cc60c4f0989f63c1e2bf86549e0b051c6a64c3f86e6130a60cc03707a90a3e61e8c3f08e63062143c2870a3a0a3a664c2031991172e2fb85ca9e0712140d54f01841e0ba277fc04d042a022a77ec5410a513bee0ff815d03b20732770c3931dc13be6092821505c13bde6d185fc9de73bcc18c4ef5873a35ca779ce8708813bc622284609ddf0b046bb4eed83120a02775c56d0abd3ba605e80ec9dcf085c0f44ee5898a157a771c0a707893b8619183449dbf132c28c4edd8a9e148c2354edb8bc609b276cc13108793b5e28f845e9dab150c1544ed38ae2092c2884ed18ade157a767c56f076e1102397c25505151b9e167855e8d171a2c06586e70e5e3b1e7638ecd8be2368c7104ecb880a0fca764c44d09753b1e021804505913b160a483129d8715742ad850e9d8315c412583189d7f08541734ebd88a2113c0104783828210fa0a3ce2305e105060a3814101151a2e3c1868a9d7702bc0a6478388061e0a0f1c22903c53ae62e985f29d6f06341404eb5889a11aa165c25705953ace11f83109c370e3c1de808a859b09641664de7842a386a305c02d0c1618246f38599000e065a758c0490146022a5f6c0a71be5054e05881528c0b0264047809717d90cd619a860500713ab67568b789c7704840588e3a9d5f114c25d4ead84062e52755c41907e13aa609180c101d93a9e20783f09d4b02f408d8ea381fe03b273cc4c71cf13a860ec815d1c01394622d8e50890711fc24185289d3f0c94294430d85ae0a02182c30d060a157a74ec38d06893a6e08f82e69d33148c2a84e9784be0a0274ac0330252022a749c12b01b13a466da82ee9c8b00cc7224e8f810a0532746c50d0a16157a745c44508c53a2604483c082a710cc0a94e87841e04b471e4d7b825a35ea742c4ed1d07114c2604e81885e0ea273fc4e1011539f62fb85c09cbb0e7472e4e7b840211cc27984dc9af708746bd4e79889a130273bc453091d39d626284c09ce7095c1624bff97fe11d46024e7184da39be2ee85fb05dd39b61c683c09cd701d403982e685fb0bf42af4e69803e0cba6c6cd8d032d399e1fc80e69ccb05940c74e638b0e00e2730c39b1cbf0c741a24e5d843a13b20fbc1291bd107ce0fb855d03e5396e26481f49c0307fc70081cc9c7f08741734e33863a0cba718c4c903f1) (ReplayFast.packedGroup 6 0x3862829c98709322632828c52f1245413e1258310a09b1f041394e2d9c5a1462825c5410555412629d8dc4a05f1504817504782f6387e70f8d4ca08b15a4322423b849a08ea821c53f067e0f4a820c17b088a095434a8462a04b14bc812503f82f640f612a826ca07715a428750398aa206cc2885037876e143a81ac3891bc140ce10f81f4a0630e2c21c502f834e123a816c1f917da1462815c45f1ab23d7a814ce2503f914561c583970a29409e2969025892e1522811c3b71fe940861218518891314fc244501f9c5219aa80ec18b03e9406e296853513bd387e12a8e1ea03305fc0fa4f8d9f1a0f5280bc5390925267e710826f04aa267a80ac23f007a070a7e7c2d11f9d404e0728846a02312442a5500f809e0c7c806c0c70041402e25084a512b1402609a8836a00f0f841f18aa2a00b021c1744e47809e0c7c7235003856e0a92775c2d11dd54006752843c9fff02443b84ffd81221db239cc0910e713fee10a8ff9824a0b9a7fbc56b0abd3fd62b784389fe714d42b14ff1834e12326d7cdaf1ce53fbe6dc8da91ce5373e7108dcf1b713fb60b8816308d53fae24d8fe11f973f2c3334f6789363d9a7f4cdb10ac53f9e25385469aab134c24d8d549fcb387c2a64fe38bbe36b27e0c23f1f813f8629984d30ac13f7e29d83d2968b368c13944918922193a31acb450c693f7677b82f49fb7353c6de4fd99c4615227ebc56f087d3f5612281fc9fa70b2c6d78e1c9fa319842a54fcf847e07f2699cd331a993f3609b8f049f9719446dc4fc98236022a366c0910d993f1e42684a110953f160c5846a9f8708fc1874fc1831607f27cdc24103f93d066fc8f1b9c4e158a731c4951f35376604c8e629a1f14d46ec4bcf892e343a23cc53308f101667a08bce804f009c02c4ee78aba3b9a55ac4971569083e1078f1a9c6f15bc71b4f21824e3c827d0c5711f413efe24a8ef09e07086c78141538242054a764c4cb1d6918ee047863a9abb131c76441e9842a07a2109c2131ab91dde34184030eed3ef67dd872c800711dc0014fbb808601141654fb5873a085c0454fb382f607927c8c2c90d8d1b4e36e83ff0da518b631684609f1b3d747294d8f888a125422f4577889a131c23540a7814e15ea001c0030aed34b6250849b14692e8e251849d094e2c7a5a2cb451b1d18d65a28ba30c6a2e9a5a2cb451a592ade24a84a309422ada789cab11e262ab27c0c1271dd13dee22b80209ed315c428a4f21872a0fbc20e4dcb85b234d62b78baa852702ec14980d89a6305840d54d13829e362c0a64d0f8a5e111464dcf690a9130f66e58560975315f42a64b9b89be1232077c3ef01dd2e5e11482f4821304242af4b7b806e00d429f848e96b73c1c27c405983be01622bcc579075911e626984788c23134c78e45d78c220d72048c0910863101460c41778ae6157c181843c8223003c16a8110812302442eb8351069a2e5c2188b5b16f6343c0bb84409733057c32d4b7b972e02442eb835116b62dec1a980331942036c6214b7b886605dc6894b7582f609cc5b3c7c108c92d6e2188b45068e2d642af4b4586a20d4c1a68d3a8baf024401b8d2d172e02442eb8037006610cc5a28c3b01b632622dfc2050b7d2d16048835b172e175c2198037168a326a5acc08300e23eac1e14b45806600dc06d8c3c966f1f6c114874e8baf00dc5a24431806e175c59b8431168b34c41ad8d34966f00dc69645d7869a0d4c1a88d3f086234ea048c037006202446c78b9d006e00c46c78ba7006e00c46c78349174516d63308db882ef003c13d8107019902465cb8b9b08663e445cb8b9b086600dc0198031012205dc1a78b4501ba2d620bbc177012106e62da85d682ef10cc0198031169a03745ae4091806210c4038834701060f0c7908b3700260cbc5d384311ef609ec007809102230b640664091806a00c45b68037173211d42198b5b012201040198b4b02222dd45bd8509091a2ea40dc86b70dca08241c38b6702ee196a5bac03500622db401b8b9908ea02040088f8103b607545ba4f819f021ada7bdc3471f56157a790c0711e4201845d5c4cd0abd2dee01b803116fe2dec1a78b7c974b14c47078dac973700c401b8b9b174a0d3c5d54b97972e3dec1a683531f653dee7bd8f930f6600c47db87a7093e2e9c7bd8f9307c61eca699c64f1a5f17746d64b97868e020c038803700620f046998d2f1a5a2e5a699c347010601c41e08037006234b45cc4d2f806e00c431a4d2d9a5a0d5c1ac8d329a5b34b41ad8d2e9ef7107c7da8f7b07be0d1c0188f8d17413ee6225846a8caf148c1ec46118c22195a7dbc53f1f293ece1a3808300e20d447d94fb59ef60d1c01b8fb51f6e0d6c7c68d2c9f6f0d1c0418071006e0f046974fb586a20d1c1a9808300e23dec7d9c3c11a7512462ee8272891b1244291848c9f5b0d446844f7b9ef60d641ab8fad006e34ca7d8cf690a993e0629f8f809f5f14b42b04f7b87be3eb401880371731056e0ad8f7a9f5b0d341a5834900622e9a7d5c01309960cba1b5c31b06d53ea635d86ef02f61f227d3c5dd04d93e96222845e9f4705ec2324f238bbe388219ac2bb1e45000e005800306693e86168824706313e7e267855e9f3b00dc01883669ce309547384f9b8d2a3bc27ccc03700622ea423b8b989f2f00d4019803116da306c06d8c729f2b))) (q (ReplayFast.packedGroup 6 0x45828d5c259051146a62668571048e14427e0c2d11f81461e2629186a2370b3c88d4de58ae63792013c093004d114626784509b6f043c6db4fdd9fba3882122c2430312072211bc245046e022a776c2d51dd9469e16a855ea34b132c23551a3828e15227afc2111e2d19863308f5ea343101c6de4fd580b63f528cfc0cb0e39467606a83d922d20f5a8cdc55b0a31466606a82aaa32f0aa40d782aea32b0f9c6eb471d89961c740c58eb4a327127c49b516f8a4e148c1544fff833e05ca672c3fb0f351c76265844d08d60cac0ba818319ca464c36680911ffe45bc38e51939e5e40328c8c4050879463e1f883f71d56049c0454cb58a82123a228c451030a11aa062c2d70216031465a4fe99fd238728c6c40f07e5462e0ec82eea31322dc1ff88baa30f137c25e516fa28216f470e81cb01c6176c25e83f31a9e134420285669eaf0ffc50d4ce5a2ca45b47b8816322dd233646483ff119932d60258020995b084c89a4bd197a232d40ed8cac995333947ab8ca8a2e3013c8b851858ab614428c1d1531ec9460607583f2a2ff082c10884bca2fb11342658fb909be45ee0f384bca2f3082c0ea50e580e643928bbc4cb1e9545d620e8f5ca2e7048c06080d8a2e30c7c0104515863e14541b9516f811207528b6c44d099612f426084e11ee145ae12381fc8bbf177c136516987320d128b3c5350e5d459622684cb1aba13040b19156a2c7097c7b24e9d9d3a3dd42895161a07a378c397515f81d20fca8aec54122a614a28adc31d22a945661a583591705455e26084e303a9455613082630041454e1329152a18700d404090c2a2a7099c0105151871e0f026a9c52d1aa530f62968c3ca29f33f42178c84a29b159471382c8a297150c8a4c2670a513c6e78d82c8a28f03a41fb51458bd2199a8a1c0bf0a5145066d78e1ca27f095c12a899ca27b11347e2c4c91f8931466288db88187030c1ec50c3806601fc17382a49ed7016c08541418282022c02d8f6a9f9715246dc90c29f5f3f2c7d7513b80b607e289cc4c91b1541e60bd9078a26f128417251358a7e122a5b3cb6704d907860bd8b450ba20782899c3d91d260f4a46bc8d507f6235a898c95107f6253a897c52d0a6227c2896c4970942262a84ec17b213944ae4b9912987f6259a893c97707f625aa892c56b0c89448e03a807305d144864c884a312b5447e01e81c696531264594511d876e0d9a88dc2bd1d8144662028dbca13f05ec84f51179b320a0288ac91102f62642889c6670ac93e1e7c38562a223407c7f9510f8a72367a886c4050b05442e1ff8962a2130ffc56d510787f243da882c3ff137d1a5634a8460a20714fc2948f7b88aa3dea86dc45721b53f462968fd0a09f15c482750cb84aa432a6ccc18100410cee2a081a708aa0cec2474d5b9ab605d46cc51018b9e17ea87fc45520f5433625090cca1fb027c27a82031bc143ee12683bb0a251d963b2863e8c4701b4311840ca1f305ec731470985821c2287bc3ff11c543d615f8554a1e736f46d8903ca19705ec86550f184aa3bda877c2291a9643b62ff82ee9def36ec77b826ea1d70ffc54750e98f82118a873d08307ed398e12a8e629aa7354c2a545ff8afe17fa872c0870781438e04383c4a1c30afc75b50df8576155227dc22909f5437626984faa0e7044c8394f67a1523c1c7b350d38a7e434a86dc1a1091d436619f8488a1af150486950d589963ee2869c33f091d0bd609d82f4a1a30fec57850cf88963bf2866c2290af9432e727826ca1930644863c2550a620a22862ce531ad9430e297898e9a7f34ec650842b1a7d27b629685310a5e27b2860c0910ebf1d5c1ff875ea17f0e941d3894ea17b0f8c4a950bb894e12744c6508b87fe25aa794c3ff12cd348684583ff07f2257a64ac06f00f205547944c91992234842178c94992310a42138c90a173324c68f842b1a4942de1ff8a60966f2cdc35d50b584520bba859c3fb15dd42c61ff8ae4a15f14b46e950ad8a82069c225848a9f133e242b14f3b8caa0e8c2538f3aa15711442258f769e133c246dc50a989a6126c27c4b5b874e129c5ad8db8a14f3e247f950a583b213ea708c1751c21428e47883fb11c942860bd84a1213f14b484e50598452416284ecdb91f4f356c327851f1f4d1a5628e8694a13719646a6509982fe07ea84bc4d10a2142561ff83f91585424e0998fe2a12342441fd83f915a5424657883ff1591423e2a084570a5142368468af107fa21c2846c3f90802219a845c96112db0fec4b65089a1121ff41fe896ca1130fe420087fa94cb29941fc8acb87fe2b2a56ac3ff1395299656a83fb15e529668448a5907f62992844c3f907fe295a843cacd07f62baa842c805080625a26accd590a8d420e18f832ea103100441e507f88a2060c235507d87fe21b243cc87908062b6a83dc53f0a513f9628e8fe4a0f33d1c13950778802201283ad07510b60ffc43850758806100456950738136056a837d06f085a1084838c2f11f0e36f2837cd4d1e0a19342128fdaa0cf419c1ff840110a941b6834906b94b2100c41a506987fe10044185067959a100c4355065a0ca2b542018872a0cb0ffc200885ca0c72c3c1ff8adca0bb4174830c96120bf100c3fe505d87fe10043fc505b92c6100c3ff457d8afa152282cc17b1ce1415e09b8fe2a0ab05ec70cc4450a5e) (q (ReplayFast.packedGroup 6 0xff41fc8822a3e721a42008af2a3e30ffc2018822a3df01340278e78a3db07ec0528df2a3d70b540c481f49f0f3e1c17847878f0e0bc28f4c40f0871479e7a18552a25b44b44c1849b1309383e2988e0f207947961c583c2a3c7052421e4493892621ca8f0c1ab037d37661ba8dd8a34714c48d151df803606aa117c22f0a1d47761dd8518a3b713248ecc453097940ce6a482ef039640ca8ebc3f71f020fc28eac17b06513d7e267846a845f0e747af41b9858607020bec09703fe057401281d9045e06e40be51d38132025463f518788a6461a8e8c0bd07e53a5e1598e96a39f137c75751cd99f611d466643878a7e436c22a802080070e1c00151c9811e00e26dfcdbf1a913c1e21c80b1087939de73b84ec985f3c1c27f47cd8f9a1afc0bd86f296832d0407080db185d309e8e480e101b6309a8e4d1c9167d472e2d480e6a39303745be51c7803603328e2c3fb0fd546d622684c72369160e2c185daa37f450c06651bd89d6074c25e51b5a2fe38f28ccc2d30215446e0b781d4a1f70e547b850df83b607fc11750d59d1a02cc1e150b980e6021c1e140ed824e03b2818c0210656063a14fc29f05320c3a5dbc04500862eda7fbc467031d3e9e00e832e9d330cbc74ac01f003a09a470b480f901e0fec4064e819ace1102725c53d21bd366616c84c91fed3246436813b1071239e4278845080e210a32dc56b0881002e64890b880130024005865a907f239c53b8135107d239e09d813310e51ee61a48e808d5b132c76946a9898e1ee234ac4cd1c95139618a855d0a31102626a84090ac11066208903107e10ca6194851b0d290ca67d38548856b0adc15382ab038e0b741248e94834b086c69840c39d3223b4061853f237d030e74c88ed018623541f180c3056a224474c88ed11aa129c47584a511ce127c47488ef0a5a43540ba901081873a6447681a511d6126c474833f0942239c22590db0d521ab419480c30a51069674c88ed034a23a424b8d98834b1aa4356833f034a139427383d307b204ac04583bb00760d9a0d2c33f091a06941e990fb0d521ab420c808b082e106c88d4419882a106488dd1b511c53a6672488e51d320ad444882bb0582229487888c89d33155c2b488eb2236235424e8e98a23715a4475815711d212546ccc32d11cd0d8e29d8554856b0ad447682bf06c6239c6cc856911d6125474cc15711d1366615a88ed057e155a1b1c2bf031a0d8c140855d0ab63a6423543638a4a149c2a8855908d50ad68df82b5114a366447384a1094a23ac46a8363119223bc26f906f11ca43861db856f098a143a6e3c3e11e090d8e35486ad059e092c88d82bd209e047c1b184e705d50d8e87d85130766022c10c848d06c6071a6ccc18d21aa23ac25391bc856b471447682b50a7a15442ad8e971b8e23ac12f86a90d5a438447384a3092a2354474833b034e46646cc51c5a38646fe8df88e8a387097c8e0c54108a614a26e3c2b51b8d115622a8343091d46fe24b849f11ce46f619688d4a36b0fe447250278a4a0f5a30fc40d01ce16a430f483589a6126c17247ed89f2190e321845e892720d42498eef10e1124e24984c7106a124c813886b098a21bc2a287eca13b0e8c68847ed90e2128484e84c90fd942764388db90c9e17bc296909d0ffa369441188111bf216d407183e7080a46d2813c83502ea131c435902710da1c24438852d098a3c4443750279c1621bc26687ed237a409c6bb8870a37b14cc15e82c10ffa21c424b909ca04f125c778862f0caa409a8ddc1a70a8246e6229848aa36b0fcc42f51b3839639ca8d7c2df061d3ad631986688baf175c2a34da5859e3692249c8351dde208c249886b106a46bc32785dd1d6a05d40c691b28d0b0b3c0c68da4892720d4438852d235e19346a784930d0a158a8d8c37107e11a16438852d236246e443787ed213a1ff434291af0c9e17bc26884d310da114c25e88231ab7072c16246858a3e094c6ad4493906a46e443791b110e214b48d7864d0bca353c32785ef0bba1a1436d82d1047e46d40fa81cb03a2208c17286111ce6134443687fd08a63abc15e8eed1d2e094c292826310220a2401081910646124a8dac175031246d28dcc24b0ae221c429691af0c9a353c7a78510a36321c48d8886b092e128443691ad10dd46c68d7864f0bba3ad40ba818d236946be8d8886d1dde21c46dc9025093e46ba8dbc32d108946d641191b39c3a1ff28d8c70910e236e48d6886f094e12848d7c845065a21aa8d6c57104963d2a705c6111c163efa71dcd47038136961588e969a5f38541634b53812e027c5a94c398a6a36946de4c339c760e341e94c17823603b22cac0290b290c6e1c1831b066505c60ea817109751ee622684bc8f0f1e1c2fd47b39d9a0b1a3d5cd2f0cc91e9e6d88e208e770ffc39d47878bde1e0612b82c68ef70f846e9475f81c637e23a1c037006a00cc61c8c1708ee30ca368c6d10a761c2e36d83ff0f0d1b4629f86db0da21c161ff87808da31b44048875f0db6150c196870504aa0ffc3bd8dd120491c165e7870a8da31b6c1ff86d08db73e4c3d98fb70f4e1b6c3d5849b0f72134c2188fae8db71b6c38285431f291b6e01a8031235a1d0c0e191af04fa1b6a8d7c1751832101487987b8a35b00d401881c70e87092c3a1821f183210147c587b89e0f3c1c2a451618a6a) (ReplayFast.packedGroup 6 0x3fca5f5c571099a091c28c479d89c639fa1c3c79d070e14b42978b010a62275c5f5833f1fe12fae2968beb15f6146c55084a51f612fae296853113ae14bc8568b008f3b14bc2968b0109be14b45828beb12ee14bc580853113ae14740d38bef070e37442a643878a5a14bc580853113ae069c3cf879d0a560f8c550833f07b203541c34bef8a5a14bc580852b0942129c57d8aa1067e3dfa5f5c5310a5a275c12f852f23822c025e9c2d503123a5a5ddc85f08062b025d8c01d01992ade55b8bef17a607645f34bad8ab215741884b998ae60b4c7624b73848e0c425b8c04103fe076c6f047ed892a11143f64291840a0a425b2cb410b412d8e12a8dd296c339341364b5f89a21aa25a9c09b1bc10c5e6a48df9039a0c5c0734b4f9bf2038c7658fd0969313248ed81f509a22eea5a3c4a508c92cfe267818b1f712cf610e8f18967300c48064b3185a60c5255bcab719d2077465c4ab783be076c6574ab584221424128480b9e262ad455b8aba8cc713b41cb84c081330d3404c460b899207f2302c0b30c090e561ca83ef06e500263058009066d121e24084870a51170e08985c28c0b08446f745cb815e39122e1c37f1ae9169670b80208b47009404cc0990071121604f84f7075d0a8610381cd0b961372148c0451731065e0ec8638825f39f40cb41299d9a1e02091c24d0a3202b40e440d387fa2b0a000c00101a604b4150812907ad0436266824323d5034e781816d0002049409685a31ce90006242821b00020c8c82484c50966034c091856f0a0e141408680d707a205ac781410d896604340978543052214a2097c48509a23c0c2d285c3025e038c005866320361812331cb1b161e2f3c58a46058ac6199433385ef0ca218146fc8a2b14624094516460593b2277c81289da8b870f2c0b545a58242046c2d1c3f31ae104362428ee106c2121410d83ab1daa043481343ab9a620722091c48500023b8426283ab1ae2157c20d83f306c209ec08d81230b2916866468b5501be302a2cacb41190916166a689e681a701e401a846b1a6206bc06943ab9ae2106c8e8915f01990e6e1cd81dd03b22ec21cdcbad03b63042086c41b1ae1034e06b8097a2a63b5204ac0d71ec50006262848504360e6c277880b0ab6141c28284c10a4e148c192816d068a06ac14180d71daa465c0db81f50002025c67a8cbf068e009401c80950b0a170c2d080d31df6308463b80df1ede046c62d40d398fa04846bc409796e62d1c0868b6280030d1c000809701a62dc4086c10d16923dbc2d18e071df62de2086c1271af1034e59f8b3c812f011c0868073004a025c04c837b007216542c5861d07560dd406981ff1bf62f8a069cdfb17d5025e06980970c0a198c8e940d3969e33aa000c347166232dc0698cc1008e0dec00040d3995607fc659400180520434039806d0b2a169400080231bf6034c5d64b31808e04340398b6116be2ce45b281ff00560dec04f8de11bf62cc25a7cea119dd2d265a78b531d412cfe59f8c25169133d604b809919e931de63b809516e5309604f8ea09017121410d84c10a4e05b40d580d71daa06cc6b58518812b025401c85850b86036c6128efb18411e4e04d8ea08f1f0df42178349075d0fae1f581fa8f1714e43c2c4df23711dfe48f88a902f627623bcc453202d1dd6056803c8eb713148bf84e30a211d6655583ff152d1d064a98e21140d1c8e4d8840310151c768348a4a8d63060c2bb46858c020bba33ec04f009a39d20f9c1f30d0a0032062cd4d1b52352200cc049009a3cda006c00d0092006400b8f2f1e9a1ac4062867c8d0b07cc391871d1e5e3b3c342473f9e9a19f238ec72304d6006400a871d01991c963bf83fb0f251c7638e832e8e471e2c39184a70e4a3cbc196875907f61d6a392cf2f0e491c8e797879907f61e120f9c1f31e5e1c8c392c72507f61e2c3cc84a10f251c963c5878509421dfa391c1f31e5e1e2c3918799094e0cb43ad472383e61e2c1fd8785094e0cb43ac46d79e5e1a1236ac4cf1f8107ce79781f30d0b1a143bc83f90ee91a161fd83ff0f1d07ce79c868503e6087c79781310d621c941fd873f1fba1c8a358c6d707f61b521f5c01721e907ce03c806f1e7205348f78685002e07cc0c782d91d6507ce79c91ef0d0a3cbc098804d009207cc02786b10e4a0fec3bf86d502f60faa392c7410dae3c8c3924f399e86154c262824b0d0a47bc00b8f43031e01bc71b803d056e0722342c07900de1a14348c0cb02991a1603c806f0d0a1a26065814e8d0b1a04373868502923cbc262878b0d2212843c983fd0d111a463cc83fd0d211b9e2b986e6966b01ec03c8b348f171e2c79c8f58a1eb090c0c74f3980fa01ec027804d21ea412479c8d7c992b156c64a51ff809201342ac855b03f543d638491ff0a7243d28ffc78b002a39642ad8ce5992a03323c5ce490f163cbc67251fd848614428fdc4c91d053ce62ac84ed097d3ace024804d1e712cd61758bd08d63030c1fd86b096672ccc598ceb31662076459a4eb383b607745b04bd18d6a3aca5d9c07b00f20b9a1f5cbb307d62f427a8c07d00f6013c0268f50a3f300641974eb3809201342a982d1047e2dbc2ac81f896df0b447594b3396662d7c0ef8b6ea3ef156474150218ab6157481051f5803e007413440ed87ee03b41f84a1fa3ea287c2008820a3eb)))) (q (q (ReplayFast.packedGroup 6 0x20cc1fd88308b270ff42018a568a47148c7ca832d1d7a02ec1eb91690cad15e621e811d19250eb62758eae870b00dc1b38738812f01ec8a9809686f7266c1fe880886d3275c1fe881886b3010c1f683850c450b9e0bf8020812f150c6f8809681f705ac24381a704d101ae21682d905aa0b442ad87f5019a02ec05e806b05ce2fb46978bc101f63132173c4390882105c65b82e718c901ae16882d903ae0b5421687f502222fcc65b855b19ea033405d8d2f0872105420b8eb105ce2df400d8bb1002a3b6c0548f17008602fc20f855d045e01ac1ac8f710af10d662768b4b1d2d01ae046855d06d201ac74284ed096a41ea035cbfb06f601ac7568d1f06ea18ec2c9861d07520eb41ac84d71a8115e667b8b9f1a7234dc0148fdc86f72df42bc837b0b6d2df608a8c348b6f31045d081150b6d2d2e24184ec8af3010c2db8ba116962df45d38375005613dc2bc45b78052008c2db8d1e9a5f35a46b64bf3819a156c21e844117e60f2c6b59143089637d25f9c44117da033405d908f07b2150c1618bf28b6f0dd41bd85b699eb1fd4216855b19ea34bc1fe8a289a5f095c1fe8d7d160e0e1c6e94cf58fea10b416a881b87fa25da3fac2d905aa0b4440d88070fea33d4724880499eb156c67a4c939e0e053421e481b8ab634bc20b82d905a210b440d8e6b029a1104173821d1d7e15746b284be90370b642ad82d5103611046b380cd01762e3e6498b8f01b630d240dc2d91a5e105c2ad82d105aa35642ae8d1300de01c421980cd1b2a02fc40d908f07b2150c415c2c319fd206e09884050ab615741e58d7d045e3aa440d882b10523c1461e84d3101243d44134ea984ae3c8c857883c9a5f156c16c855d08723c1c21e8d2f1a2535664168257019a09bc05d80bf0bc619646ac83d91afa221c6a6854d1ba620642978881067e433c42784a510f53566295853b0a96221a697c11d1ad933d60a38fd1190704c48c8442d8ab6400416882d919060b546ac853f0a8633d48ad8d2f1d523c74200842d23e2207a216c42d08493c7678e83dd080220043fb8bcf065a1ffa754d0691a5f456c16882d505b2320c6ac854319ea14fc7548d2f20d53aa616882d505b2320c6ac854319ea14fc291897b1f8a2f3c4bc4d2fa27e34bc4368811106a21bc862826e9a5f44fc8dc8e211e46176c07c8d2e99eb457c67a897f1462277c89f87b3a1be10141f980e30f6533d683b908108023aa467a882a9ab3456c6ac916a9d5320ac40290df102d35667548d5920d30b4416c90689d530b4416a8d591d5227ec1f98405204e25126accd59237b0b6416a905c9ab30b648de84011ab146f675483f3080a409c16c91b9a3e228526acc3ff1ab2207a754c2d91f020b6475483d6a31f47c450a8401103d45ae64182d920e9457e44384011635456e16c9064a2430ffc201886ea01716f45074f1d880210943fa4c9fa0164482641c55b1af931fe6a78f1c89e313c463f84f3193d13c627b84f11905455e4bd84011001453e0998f22a1fb25e43ff8137128d43d624382ae828f051c6e146478c8e0fc286fc7a71b79431629a855b0aba176c2ee8d4f0bf6158c17790ab89a2087c2884e279bf2389c6de508f8a7636541ec46d18da23e52323c64707e5409e3d38dd68833103c20c8ecca00346342079000982f3e0460b843a8baf129c2eb4b3d81622cf223cc49508f13d3e09d8f4e8f1f02743c74fd58126437a1c1c2d31fa90dae1c1836a8b470d642d1501d8ae6478a5d5c57117552ad60598ab49fef115c8de416782ce3fda34ac2470d29406e01191c888ab14fc22a4ee387163b8a7e0c4cd1f81405e26291ce976f01045db4ff1898a455a7eec38121f93f06168916a889f113c8554fbf84ca423a7d8c3ab038d39b61af8e6c9edf058c6d04f59818e3dea6fac31d1be93d3e1788e231ae9395e0958e569e7313346b04f378bd20a22127c571049e132c8ee4f19826e41c2779c57305a63bcc5cc4f1386d20de2785c563079213f2781c4d30a661fb259ec39116793bee8d58eeb8c72352276ac4cf05a208fc80e4b7385a215c45b94ecd9e0e0f0c21c4ec588c21f0470e4eb5960e03944434e978a7e0f62747c1130cc139fe8c7836f0116106e20d915e88f311147f08eb508f12ebe26084bb042e13b23f6c76509f1171626987ec845f08bc28c439b808a1712028c05107362eba323cea90c8d39f68a78cfe9c9b10e4862843c9c8b0f6405d91329c5323641ff88d49bdf41347df4dd1837e0a4e10c81aa82570cbc00e8321063a0f4c1ec812b01b20a4c7b24db59b6a0a22138c17b04e136c6221851b1e9e12f2212cdc31fa219642128e28885b10b47914d7587c2370a6acc52d19ea15947e8866b085a38a267ac405084a0fcc071878699df0f746e14ceb847a15c45984ce98946128455f4cc184920c62283cc251cb9140e28385030abd2d9e12b8b66997f15cc2b582c2983f3d8c7ae80d51e15303e01b915a80a301441cd8c0f03be307a65cc05103b632a265bc0751d1d32ce051857a995f281c09d89f499570e2c1b94c7d882a10ec1c683d498ef13247754bab85a22eaa612c56f1dc930868aa8528974713041cb8f709017202c5d18b29094a127c58e4b2997462ca45914c118826457a594c45d17462ca25a3cb47094a3562138c62b0bba09c42304c0b8266468a5f7d03d1b62) (q (ReplayFast.packedGroup 6 0xdc01a80330062190c60d828f01c22d3423a8b3a8c87037406d874e88c71cec3bc8091070a0204038803300621db43e4864308c604ec36d8b6d04a22cdc6134643806200dc048876d06ce0e7c222846d006a190c0e181890d761f6c5b686d08d7717143f14643843e090c3ed86f90c8613fa231c7c9088a00c4048876d010201c401a846303861c2c12844638f921aec048876d070a05d423186310c022e5c3ed870b96da1c2a39dc32d0e75306e01b80350066306c61d847518851cee3bc8091010201fc7fe833505d21cec82487688e771dc42368083010200dc01a84ef0e7613b45cdcd2b19c22dee23a8d1c8ef32f3c5bd877917360244297849b0a9219346a786110ee110c63e784311fd52e6e2978bcf16f61de424d85490caa15fc01b803106ce0e7c19690a90f9d2dee5e7838500fe01c401b8b9b16da1b6c0aa83e102762dec7cb4b9b81223eac3b18b9b1da21a44007827b18e7467c0664b9b812201fc0388037006a1b6c7c1815507c231cc5bdcc9908ea32825b6c037006244723bcc0910ed20cb43e24753a31635223a7c03500623e645b6474b806e00d45cd47498dde1f6c3e48e630fa91be625084950fa91a46019803116ca020403f869105060ba467f808100fe1a4414182e900621d24361c0df17011a4609883850d22430c3618f230df11d260198c2a8d2301fc0388691006600c45b2473b806e00d426884d30ef21d9a39cc037006a338a1c2c7530e760e1401b80331832195c20287391c921d3a39ccb7b1fd61d221c2c74b0e761ce41db83848e771cec36d438580620e126bcc1451ed535b625d84c1042e446a412c403104935a61ff8a029ab3096412b891e9aa3450c6e04d3f80963f2269ec5730879328e651842f1a792f360ec8bcc9a7320bc0728a489a6f150c1ec43af899a38da1c0c38109ea0eba2bcc56b0a76103c2bc83d69a5b11040908438875b11341d68bae89270ffc201849299ef2904543914f132133d655d8abd12b23fbc5064cef82be08140e64cb78992116c0e884bc9927351c25e4c65a24221642008ad0989b35e489a4c41809a3ed261ac0431c09000e0478002878f01cc04383c697cb35346a88ff297832f045f28c9c97e700ac0168c1c97cb109c69f4bc1885234fa547ca8f0806211a5d3c80b1a292e8622c837109852e7e5968b2f092a2c9a5bec90d122212544844b4b9dc214fc1eb4599808a07fc2cc4a5781660f1a514c04500822f92303c36b0c0e0c6a50fd01f0c2121ce0ba8e1c90cf12647d2485d83a2116c7ff480987f6219a2f6c45b02e516de6da82f0885b14ec72b406b885a01ac8b545238bda37e2216c5b707c610b442e8523101237541fe83869013217429185b700d60b6450f88091b9e21ca50fc85d0a4638842f186590b6e01ac21682d919de0fe48f945b7885a0b642db87f588021fd22dbc5b700d60b6450f83fd236d287e2db806b085a0cb454c45b780d610b416c85b710d60ff457545b790ba148c12b806b085a0b6450f8e0d070e0ff42db4a1f892e287c43683fd15d9287e0f98a1f108a288e1fe8a98943f14fc36d8327067e436c1ec80bb0041217603591bc9037454c010845b1ec92026252849f10d62cfc43647f587f20ffc42845b787f6214a291c42d05b201ac50f43699aca12ea088c39706e501ae1b485b7022209640358e49085a0b6416a8523101209bc2ed85e51c2a37e475a8f2301ba459a291c3690b6e0444216855b00d6392416c82d509ce206c3fa885d0262148c7958405019e10e41af83d490bb096421e84050a4620c606e8c38903701ac1f1806b0b6e0da408884e7085a0b6416a87f707fa2542273c2591e5a09bc1bdc5dd0bf608be06e82f082230da4216855b045e392408885b705b20b542ae881b145239342028dd70b6a41c433281310bba11041bd84a70942139c196899f1269139e6d6892c86f710146eb86650bba3e2c10f9071026216d40f9841706f636b476785111c3624b427391929037291449d88179fc636b409885db087a353c88c437b948624e43d58dbc86d316dc16a822f05b210b4724837b06d220c4202881b204e205c1fe89d49063156c21e81311e46206e48e83fd0fe1025620b8094845f206c117854310ba0f6459f8df490370b6416a88311035217616c82d510630354066481b8a860f646b5822fa04208ba31dc2f11c4636e2291cf2305e217e46a78dd7101108be11785b700d610b416c82d50a4618ea404c97507fa201231dc5430ab6033405d83d907ae101431d8809204e388479185db0bba04c409980e101ba353c2fd84411106159c1778d6709e62d32404c809100620141f185b50fee128424d832d067e260a404c13307fa25d480f8dd68c7718ec3fac81b100d18ee710863b10d20fec42e463b8bba17ec09982f08a47156c32244798396476a117c55b0c8a10b416c822f1e4a19d2117c55b045e11042a182d905aa365431d83d908a635aa117c7f505b20b441178071029908be41882d1101239ac16c8153085a10142a182d50ab615746ca83d9176218ec1989153045e43d4291847914ae288c514ca2907fa20b252bca3d179e28da511cd2d1f5e134c41383fd144511e65228a41147e11e451c48318fea0b64168814c90130b643fa82d10ab6324a3fac55b082e035c6b684388c77452c06645b785a20b6421685938b26) (ReplayFast.packedGroup 6 0xc5c1378958862f16d46fc83e712a2428418b4e1b8a6238344ae4e05937a373c48c4a2389d619342f28d4f141a1c7c4cb892d142227d489b85310652431c2da8611234615f426a907281db03b40f9880b144634be16782bd0a7e03247228c0f068601c2511ce1b1c0a03b4674880b04b214c40658a231f8e17fc09985b720e23e1c7958c0b8322101426880cf1899288e0658a8e81db386c0658e0501da302a421c84f08062a5a076ce231086032484180ec9087210c51185730b6a101421e84391ca634ba421c5310a8e198432784050bde37e407183e707e617ac4214e23909e10041fe8aab1bfe2a82605ce1b019638147118db90b6a193c20285ef1bf2038c1f383f31086302c5244a238b6a108451188e69c47388c32784ea9c6b212c0728a9c9c4717bc6fc884f14aa03e48d14e1b81961c8a702c0cb140537fe2b990009b1715cc0a48b30940b36e43268d4f226e16d430884d1080a282c22984c9196e362c50391a1140a41ec6fed18104d137c60e58db09bab18e4863429184b214b45f28d4d1e0a193c32686591a1e044c2f785e50c020e246a4828905de026c148468584521a123efc149189e1f7c80e46918d2216d26e0d01315351ade35b89b499d32acc6748abc89d715246dc8531137913a627484eb011536d64058d00872713a47b983931d5d369e09283f29af7100c54a4d6f9e6a0b12695c5eb1a5535a67d380cc9aaf21341f088449aa32ac41f08aa29a7f47440664d2b90860fec4204d1d88022aa2675c4011545338e40e8401140d326664c840308022a32670c4a118c9326642283ff1081280e40e82418806280a11ac2350482022a549c4031525311654a84031099310e03b80870299181e1f68606988303cc8cc4c3f952a30ee1fd8a9e98672a741fd8a92985b26cc1ff89b0984f35a45034c21948e0ffc5254c1f89420f845534c1d84ae3bda60dca9307fe2a9a048c0911549306654a83ff15512e764a983ff129d2dee8758aa296b32d644ad46e794122ac44da86e712a92db60e281c1015600f2366c6cd141d2d7e70c895696b305ec46f46e9810a1ba23c1c2490f052d360a58440801f003c6a84b3d801e310259dc00f1a7d206e007881a966f003c6e042e7801e0b9a04bc00f012d2a2e0078f5894af003c73f47e3801e2cf23efc00f1de508ee007823a8fb7003c7bd47d7801e440a3eac00f183d1f4e0078c208f9f003c675479d801e1e723e4c00f1bfd169600785a48c0b003c30247c5801e45723dfc00f1d791e0e0078e388ef3003c8da4771801e40c211bc00f046d1db60078c328ed3003c8b84767801e460a3b1c00f20191d5e00791548e9f003c8a94141801e05023a5c00f1c8d1d26007900e8e87003c71a473b801e3c5a39cc00f1dfd083e007820e8e2b003c70d4711801e35ea385c00f1d0d1c160078e3c847b003c11e408b801e022a37fc00f1aad008600780208df30b5c77246e9801e021c85c87828dcf14c4372c2571c191b6e0ba8fce8da3072c25e46cd9412128450646b7937212844dd45ff94a2128452945eb88060ff45454463a2fe029412844318c8213ea147c00f236200820f0c0810a5102461ff8a9081073cbc040c00f1ca101c60079116806f2e5c2ff84fa806b072c5af40338992157a018c2d91169004e2b7903680233cec7f3400f851e003c160828f1aee003e038828f00220af400786d1203a1014372823f04960cb415b821f0106020401b803300263edc207865709da118c61f81cb006210c45e781e10d6d00c6372828f047e092c7d487490e290046038832d0dca0a3c11f80350062004404886e8850b15cc6d340918196003a038c28f001e01c40a4857305a61b9404190d5088101c67fe828f0db601c415e82b701221b3437f807f87c234ca038c0910dca020c147824b14ae1b6c3b4807f05fe01c4616407f8db63ff41f0800f006a00cc15286ff0a6230ac66682850196374c3664071874a1d5a007c28f001e0af4019803116ca003c14782bd0df20b3c372824b00fe01c401b80330062053c1ec85250a7e1b9c5ac85eb050218d43b181750ed21dc470587668df30a3c00782bd00fe01c401b8033006230645b2814f08660d9a007c00f01991bbe25091d48007082400146e9831e0712372c6e50dd200c401a81c300220cb40c784c90ddd1b9637486e5051e003c3688c19019a2d641698d6e8deb15c476f46ef851e362c36844318f8a10c43df46e59f3a1b92374c28f006a00c415e81c68dcb43041478573006a00c42208149038e0a3c0078f3c8d7715cc1698dfc8d23101480e4643899212f2231c6ef0dd21bd47f586e4866b15bc7aa428f866a0a3c01a8037091a020c040853f1ced0e160c68576851f0a3c19a87d3006e00c4048876706ce0e7c3eb80910ece0cb43df83851f261f521c2c035006214b478884a102ea3e146174335851e024419a8b6d1f6e1d9a19ac6db051e1d2c382428f88c64124231873b08da0e14041808100fe13b414787cf0f8a0cd41748a1f0c861d0a147c463051e0aec348428f8d76118c040846d010613b4348828f057e1be2147c03500661ce4147870b183a11dc622470b810201fc174803101be2e4a147c037006a00cc0188b9d01be0a3a37cc08100fe0ba4236808309da0e1401b84950fbe1ba4388853304aa16dc2398b7a8d770204236808309da))) (q (q (ReplayFast.packedGroup 6 0x3b4c15b824b0aba0c6428980b10d1216ec15b8c3305be092c28981f316b215c4769855d063202c48d4911f029e067c6c180c70ee20722619c2b7186531366b58f8c987337ec8cc4c338b76092c5d64c1f827e0c4a5d6c571175a14420b8c171097d2d8e2b88b4f06212d6616f82dd15bd2d3e2ae919a969b25ac5a5c3ff13012b7e1d983bb01152afe2ae918483f701ac0fd4a9f8cb2370a54ed067094a326254cc3bd01150ebe12183ae94c70ffc5314a498b761e160d385410f0925468858978906304b404545bb8a8a16ec418880b092e12842a28adf064e2544511c40310f925460f98950940b125c2508b110a8a0ffc56f46ff8dfe2d3404549bb9e5225f22ddc5450b7620c44dd85451062202c0f989f5864e2546063881a8b7720c42a289510b7520c63d981a708aa0cba2ddca05093616ec2a2880b10ea27d44188af493eb07cc20789f523020ce440d4a05894e1ecc42381a708aa07cc54587c493eb103c7ae49bb92a221da4d9c0c9004125462018d9290ab21841fd885491cf20dc1fe8a66914703342299142908739bc70e483187f6364a417cafb0d9b0fec56e441188220dbc1f845bba0ce1b3458585bb0936188458441a9835232d2415c4530f891b36366871d87fe2b62310c1f30c411b3683380cb0a8a1c74253854507c21ecc3668ce912aa095c85747b388a6177a38ec3ff1b25194e1ff8a5a8c432a2c2ef45eb89e60bba2efc1a721ad16ee55184a7161516a60a58cc08b07095470842418a7e04aa076c0ed01ca051c120884d1a3a21342b883fd20022a7a206c2cf184909060728c190b06051e0728c1901ca2afc120884d028e283a120c24101ca256c076856f157e294c50789bb04b22ac42068f3916b2177a206c2e3105609060728abf141e032c426814787fa194c54f40fb823e37740a740e581f6326407280ed028e15c480085ea81cb03b407d8147081a16ec0728847103a355c12c85310ae2393420285b50aca30e424b86650cce17bc2f482891bf2352432580b90b7e16e42d48d7f108103962b88dc30c9e17bc31082411a1e37e42028e4d08020392120c2410c43370c3268571103a343c2028e4d0d6e239a2ddc0ed028e03ec4278621109e15c480083fd1541103607d8722828f03ec07687231086051c671871d0b761ecc099840c81cb038c07283f3153110367a7840c8f673d3c42245bb908e2a8c09b87b2828f1c8c2b78147140616ec41783fd200229222ddc56f083e14c44518831081a04c421e84050aca16ec332483184b22544098843d080a20c24a8c2590a6218ec8388f871e5616dc24b840509a2033c0c88c4d1091228e2b788470f6604c421e8f8107fa439c54d47b38a4613ac6e041478ade370c7e8864f0c9a10142f787b30d6e37e40a38d388f67228c4fa462188022aaa2ddc5ef01f237e2206c2590a620bc431d90711f0e3cac29185b70bf6125c1c4864b01ca17bc2068d490c4216ec2df40fb81f603b43a0c57105a63b922c1c0ed23ce15c40a4901d08820ef406580c70eea092c6c5812d0e221c548d48219038639a43b844e786e212ea07dc0fb0f6625442c184e714960f846ba8d0f0c9a101c35b8a4889cf1d040658f4f09ce254a3a0cd4d0c9e3d3c2ee80cb0e81160e07d895104b203b43d985310ade26cc065893f0b0639324d9c56f04b2051c72684051872269606e907092a303b407d87b313ea25445038caf1b8d2546298856f019624b472682550b0709bc202858291473b6478247b394aa28443d980cb09ce25723d9c2590a62374c065895c8bbf458406e85de828f15bc6878c83028d1b9e5a583d481f703b44de89a501f63d3c4d940fb937a265c2b780cb12323934202902681db03b455f8a0f01f621341fe8a9f08022aa46ff86539376294c09984ea81f703b450789bb04b22afc065895b0dce03ec329880b01da0fe45028aa881f703b4329880b019603ea373c7b3153d03ee3b780fa8ca703b455889bb157e032c2ff895b0ca6306235bcd4f1c2a1adc6de46538a6a194a35bc405169d194e80e8f5b080a444a2ffc0cb05c60b0c68044eba0e2148c18bc40501c60fca076c0ed0dce0c5c67486b709d6327c7e384a1212617fc1fe8a9d0a5a2d8c6ff8c1e89d71b9c42384eb07fa2a6c6ff8cea89d71b9c42380ed12aa0c5c35b909314990c5e37380ed1146194c51182591c3613ac2da864f080a17bc6fc80e307e638d42da840509d6193c2f78df901c60fcc2ee8259062e0ff41378950944738144514653956626d44aa86530b6a038c7658dc09147265c5d2892c8dcf1b9c40586cd19d21adc4518a23094228145538c1f1aea343c1fc864f080a2a742f78b4f8ebe0fca511ca0515460f846ba864f07f217bc5a78a9a940b14fc09587de91471b9c40581f301da03ee161853f1d2a031c7228a8b001e03ec5b646e781ea03b43738a051446228c71c85b5062e10144ac865301c60fcc619431784b214c427582e50b6a193c32684d7080a17bc2f28d491bf20a2c14480e3022e02e40af83f3062d38e645182591c35228e4dc8919137a13ac8508bcf05ca193c45189b71c4713442f784791ce5288e5598dcf12a928165048a0d132e24b450890a1140a22d2373c0f501da1b9c275864f0c9a17742f785e51446381429882591bf20b14145828901c6081408a80b902be386c2da840507e6) (ReplayFast.packedGroup 6 0x1a0415e82cf05021f5c0c08f9481f7092c07d4233a03616242ec82331faa332207dc2cf0ae20af41888319023e053c0378d8901f6369412f8543090e03547b28b37064a020c8ba44878a860aac69b8e9f090e3a7207dc2cf0ae20af407d4e8d888210f40598e8d1f570e3c1e14fa99ee22eba5bfc45320f52dde5b48b7f03b22dda7d0c0871bd13e7610681c89f332aec54a83a515513e5e027831f13653e560e38ebb1f620a4c2b98ebc8fc71f8c7d040fb863203ec1884ebd9d7a0c3a7c9ccd501be3052385c5730e15342e7c9847308ea342a7c9cccf08e2336a7c2c6630979085e10b81d49f073d0c6b9866308b236027c0c63501d93d0e25e84bf009e02023f1cf430fc537466cb82611ba137766ee83c29d7b01d4042814e9d77071c14983109ba337441884b879f5a2e322d4c5730b510d365c3834c9c270f7c58b434d971a34441a68d088c7b18f421f4ac587422b921e2c0891c2502c605883c495830edc2b78ecf1a5a3aea3dfc7bf0ecd217e75e8ac507f22b3a428c85f10a210041fe8ac091c7238c20191c491c71fa41fe88e29daf3b5c2018f809daf284c1fe881e904b209450b4e0d9dae38327acc17503c90fae0ba832880931334026804907d607e242fc40307f60ffc42f4e879eb23a1a7c0c3fb10413d662018f589ef714c42a4864d0bca096414580dd23453dce225907a9ed704cc41d4e3b967e062c2678e3b03e93c9629282629af3351c0df420d841a06aa407c9bf101d21be1ff897890a33c94428483b907604ec4374837906e04cc8048a6e8edb02243b6438185a235e204fc09f07011ee604e87b8905f02544174ba3974612f25b8c09316e11db603e876c8c3f045c30f4cb9843e32e23dcc37d0f711de68f787789eb7111c22f4837906e04ec4354d4b8746352a7acc3fd12bd39be29f8eff1cdd3cf620088609e770d0c8994f35864e26ca796c149017a4662795c1a1038207140b9820b0076094278fc9db07fe271274bd095210d1dc63b88b08964b2c9424b8b2a90fb3a5c4ee48559b26100c78f887c81a7215420180d2910b2b9c20188849e53103c821487d90fa125c43b4f2587f2214a56ccad9080621da78fc49b0942282a4d0c25513411b0e3618c2a9e3b125c4c44dc78486133416a810d1a8e06246e34f178a624142774c3e1162939fe73f880c975b2b3c20088568433092c0e481c71a62086c10c8bac824b04947744f07864e1d5a477c8ef07fe241277fc53f067e391273bc4130475098e13191328f9f01d40398077028a0bac3e7480d9cee2032408c1431d9d203640683ff10213bde20290709de7296c20188369db7100c83e4ed9881e393275ec3fb07fe2bb275ac4a5093e282a758c0a303f103962a280e4958f2b1c42c83fb10c92b1e20183fd158d20564e3840310293ab620188029d530cac3ab4e9787fe271a417c4171c9907c60f8882e9a0b3de40e1487b95ba100c43d4b87a2b22e1c1a98d049d0f1fe41fd87fa937f100c1fe89be9cef100473b4e7f9c3e417273bc403138120664e58403103139d629f8e6f865e39ae1a18e449cc7270c1fd89ce93cf26ac4ec8f4f13cd395e1ee8fcc96c72d8c5154e5193b2391e1ff89c29027204c20189c29c7b14b42b14e398bb617946ce4e358ade144270dcd4d0cb218045f283891e0a3846177811316a538164a283ff128137fe19587629b8f40a40e14dc186561d3c7b28ab90f7d338e1958ce29b570ffc4be4d7f880621221dacd1d0769355e2b98d5e9a7308fc35d4d1d8a8611342638b731f8a41fc3b48d6c99d7060c010470b862610f4385844099d301d404483c485fb0bdc17e4ce388961f12660cf1f1b560f1265ac2d71da132be182843e99230b6c7684beb929e100c3fb4b73889a452a5b7ca4914e12ae62a1919c949304cc64849f59be607e2417cbed0a250be62b882f9212e354a3f1d1a917d61f8c5b9465384961bd22ddc801080625921dac9f5076a292432985bb0ade07cc04a8ab9076e10e4767840f082a04c411d851309a22dbc417852d1f0d2dbe52d83fb14cd2ae62a180cb025639a43a48dcb065e0c84734818f16da084c73a4a4993ea194c2dd83b514922dbc505849f151d282e43a840315ad27d64fa80cb094a125c52481f3018e327c2a18ab9065e255c18e83d3080a409c50549f5894a125c32983b5149216ec4fa8b6f8ade07cc1db8ecf1a5a310c11d8b4f898a38da4fac84908062a423b8c3ff15ad194e0f98771169e127c3298aa313ea2dba64fc3271035194e3b8865320c52dbe3b890668ca73d3c3294b6387fe285a329c771076a194a5acc4010ffd2d3e3b88a49164229241da8a791e9e2c22436c3270ec51dc63b88497149207cc5a78acf080627d44364b4f94922d3c24b8a98969f0f8421283b51492125c552c3ff14b92a7658a8a9987fe2b8a3b8ca49092e12941da8a4f154a3d3c55c43b58b7615c452481f30ee22a7416e82df056e092c54c8ec10296022c1da85130a0e10e254cc24b03e615745a78ed307222a6254ec7710b7607cc15b824b175a2d8c187839101620edc0a1808b0436447a3b8c5bb049615c461985bb0ee22dbc0f9857116b214046af8a9c9867131428c4b6f8ee216ec2b882b70496413c5b7830f16c60b4c058814f0236048408e900322de067c1f98d651fe108f6270823c8ee316ec2b88c3305be)) (q (ReplayFast.packedGroup 6 0x156c13f81230682071410681c91a8e05b40008509097900061b38ec300021e720dfc18d0aba156c07d870b04fe09e40df8699031a15742ad80fb0e1609fc13b8279a0fe048c01e820c837f063413f80fb0ab615740df8123007909de734820c837f020c0c682d705aa03ec734834104f106765608e3681f7063413f85570eae020c0c6855b05ae06740df82d50aba0324192872501f506fe01d8d6709550676041818d05ae1d5c0a8855d01921ebc064818d04fe09dc2ab832701060b8c16a855d0b2a00ec68081f3136602040df8663038206746a384c08f5f45cc7938de91d260fcc04087a9810e3ea23abc18d05aa155c193855d1d06114c783827f01063cac4d944ab9a5a053422040fb895603ea331c1bf097a084c0e0432588b612aa0dfd17f04a103ee07d917f064a324c0df419d896e05ce331819d02e51c963ab90011f511a662ad8d830d31155e0c6827f031a156c2ab872489570204255804d1e851c9638580830aee1c923d2cf991a86384a3abc08900ee3e141288169037d1c961718db48e17063413b8b7e8d87345464780dd18611696207828e864b195c2d28325043606fa34cc77508811a3604490048d132c4c1ff8ae08d0311cc2388cdc8cfb346468f834b1a4d195e03a807709d912ae04084b5095601ec092418d819606322ecc4590361169610882508b1314d42b18f370ccd154e55a81c6895f47b40fa44819c4a35e220ec4df00251036207864687a32c8c5938611163d08360e4820d03890f1e6a18f98857b0af45cf42818d8633fa130c135026629d20c6c18d04c2060404182811dfe3cd41b08f270cae3d42140c3d11e6909860c68083050203242928261081a0f1c79a806f00f247fc0a6844106be44ca206c28104c2063404183c71e6a01bc03c807b029a3b3c12881c903823a048fb81aa878f06341e3828087b719f43ce8f42878f1b5c783434185c60d020c6c18d078e360c01e80ad00ea01bc1ed818113663e5c19081890882156478a84c087b70a040648525181e44ca1e3c3c701060f4603c806f029a3c9c5b243c7878e3aa475b43c7831a020c1718d91028e38cc73a8c250687202c5c98d1b06a2349a0c6c083031a01bc5d9803d06833c9c0a88594848b420c8eb418d831a06241a18245031a3bb413089b30a4a149c2648340868700f47bc80ab0c150d06722832306820d0c5d74171868a3dd4770808902e10eee8c3845309be32b21b7cd01063333ec1a58cfc831b063418c818104f326cc22c8f97036313147f884ba831b020c18c8181031a06c2042c08500e609420d8c9b308b200740a8827916fe14a429d814710160eec0d8803d00ea01dc0ea84ed1f2e0dba1ddc0d907a201cc1e3803d0c690c9612891e086330c6414082610a4e14942628f971ad90c6614080bf04c226cc16e831900ea01cc03b81d501b21074293852507b60c8c1a184ed09850c6601e828104c226cc1408261064a0d0c18c43259e4a0a0218ccf9d16d90c0624a890c85bb0dc48eb42bd964a126c2508b2081f707547c2408381f61034041429f84960edc2b98c3281070af407d87df010606340c0829f05ba3cbc0ba8ac70e4a3d3434c8e0b0d190b7619287b300e10b3e0708c8e8553216c1fe8ac881f70b3c03882bd064a03ec2b8824b1d82413c16f8689077630ca07dc0cb01f5049622c8f431b0213b207dc3250106060407d82a905be0492154c2bd010609e42a1818105520474092c29f00de053a07dc1890192150c13c8181059e0af407d82dd1b42049418083190ab20a7c027807d1d0a3d0a180c2bd0a8603ec16e82df031a06040ba830109020b3c5bf91631f06116404084af1b0207cc2d58cc10aa62f0465145538f521ef43d28e0b0f5d12062a18181057a34540f985a486df116426143258d02020c0c0829e861f0dbc75542ab95c2100c43f429f9e6a01c20d8cb8d191e036c6184083857a365c6d286811e0e01c615e8083059e0a7c6d2825f0a8606c4155803d01aa01bc03884591ec90a7e0418d83007a01d4039824905d60c3a041c0cb0105050e70b832e8107020c6d28543057a097c0a182ab02c2069c14f42a7803a2ae214fc0c907b2385c7bb41439b4a150c12f80d51eca05942d2846723f1020e14f81890106050c14f82cf057a15cc18c8e5303023aec29f82a68287020c2a9848104720b3c04182bd0b5215cc189814301161054726429f81060af41928d970a4a0b3c2b98319053e394c153c2a707b10c9615e80830d020c9417f82cf0e15120616782ff0ae63a32192c239057a0b3c6cb8261010616a434085250ae60c4c729814307b2022c1a089b2854f072413c907b0902071a14fc2cf1ba1020e192808304be150c74f8da50302470c7bb916901763d8a07dc2a7035a0c3a041c32523860c9412f8f650192020c040806f00f2053a041c325019203ec5e98da503020b3c2a182bd010606b414f8319061e0f6c2ac8da11cba3d0a041c3250192097c7b28da50302150c15e82a705be020c7ae841d00fa1692192c2bd1aee0c92243d169068a3e841eb4325864a1a042438181063a26ca243c3250d020af46078d96864b121c192823901f60efc15e8589031a202c31a80e51f3234422c4cd97038a09840d544878d0234ba192c2bd064a098413c81bf090e0a4c75e81aa890f0c9434087570a4a032479d43258192) (ReplayFast.packedGroup 6 0xf8c07646638cc6137c33e46638496198c34a8fc1075e351c68247258a8a3ad4076465789be195a044c4c70111155e2b785568e1715cc65741b9800206e2310c0011cc90d6608b83588b8713245d1409d813a170a1fad04318990eb63108efe851f0fd4147408981120eb2381c0bd182d1a661938b388cc715dc32b869909a2000483286631f5e101469f4699849615c400085771ad20edc61946578cae3d4a342c4c50a2119f632b8c248cc7419c471909f20b9195e1258abe8c3f17bc739420d989e10441064237899208da305c4d30e01018e1c480628bb31f047d145d58806201a11ec811047916563f284031121157610e8314847b0edc2b981f3098a30cc11e80128aaf0edc8f444eb9e5e338a274cf2f0f89139e4008781104d0da6621841508760e441b4447b850a11ec80e44af86561efa255cdfb0839124e0a48c3888f702cc7d5445997622ae4066441d82923cb462043038606157a1e8c13f235d0f2e16c823f1c750f2648d83ff123d0e1688390a2861b0c344c0438387fe22421b3c0c512710c3e51283fb143108de20d838305b20c3c52b8237039e07d2186c6b712650b5e1ee889485ab0e8c85f8952829715cc7b484411a5a052c3ce427b8a92193c2ee827a857f277451786b716310ace4b58d5512c90aa617684928523049c045427b901e36b4743427980b613a40de4277898a10720eac6a91aba07540448f7084eb01cc8714195832a382467742619dc23dd425f423193ee0ffc4fd41df84b216da0cecc6f1826036c5b441819ff23a6c08540c98552100c404409983a212ba041c2750a5101e625e84bf08b20dca029c02101760f5a012c0250131003619589b2800300340c0800104be3d9422c80cb033a1cfc4d9400d8002014c12f830d010609ac0648f65010201bc03c814d001906f67a1804d0102139c010419d9e5e0b744d94189888a11ea0a3c39d175d043626984fa81a30f8458840538566000200cc2591e6500061c280010032014c13d8c2480a70064029810d0396075c00082bf010613bc0c48147163628c44ef87b114ea1ed429a8d4904b236fc2f885f50bde17a433585fb23560a2c6de8ff305e20824068838916a5051e0c4801900a604340e58083033a051c51989e10a62077c062414781060064029810d039606240ce81d709de051c0de41df9a9209642f885ef0bd217ec117828a828f014c00c8001057e020c1f181df028d06f67e88d531b860e2432786590bde180417882ef0136080c11885d5037a03141648703186906f64ce87270e52386a0ceca6f14ee27ec4d4852d04b235242f885f50ca217a4335902505160a246eb8563181609da0c4c001057e067400c8053021a072c1218189037a073c16a8eb3010642dc83a805b1eae04ec17885fb0bde35241fc8a5713a906760298019021a074416a808307c206720efc0cb03be371a0cec2431d6606742128ad502763c120ceca631fa210148368a5923020a3a029c0cb00a5018e05c861e80a7000415f8083003241d40ce82e304c2018c029827920da4194406906f237213ac5e78a4884f341b476b880d10be125c7bd427794e235d4542405382a220dc5e583e111fa21ac0298acc84c327b42a5864d20ce09848369065101a41bc35b91b884c327b4130854a833b0674131c4df08a643620cec3bb20ea09144f68147033a12942a482618c9e19648368ed7101a217c47185ef0c021d4c70c417184c205c409d8870833b20dc0ce89e71e0a239a0cec3e31aa105ce77083f11e1a45a20b8c261107900661c2819d02e2020c00082bf02e600641318a8713de2cbc52082770196220a13bc3fd026613ac581426384c62cb45938915151208a417782d70bf5098e13b826304f20a441a1c6110683199416bc62b1b1d0a464f5890d04b208a41778f8b0bf617e42f786b7058e0f9c57f4279947e230c2698611092a0f2427d426387a2098c4844277950629f44d788d31402134c30884951c16096433286690bde15fc85282c484c71a143354173833a05c400082630033062426480c9003209d479a8081196e07440b942638106000415f819d13da098c13b8bcf04f109de041849b0a92193c32686590c56353c30086111f4a09da13cc0cb15b1098e4f6826304f228f44f48a8105223dec065885484c727b415e8fd904c509e613c82d70942152432c860105de08a445588bf1ef60a4216bc0cb141509e653c89ff135a12842a4864d0d6e032c2c9427794fe42d44854263950a243c85a8b2a8483090407080dd168509065ab80df18190836608808a83bf14fc19f826316fd06fe5c980db186d06367708e61097505c600082bf033a202c0b8808304ea06346c18775007a01bc03991231bd203b40648081087614a41e58c97186e037433e418d80020afc0ce808301da38cc31a818d068506f616a860a836b06840e1419d800209d45bf418da2461a341e1417180020afc0418171031a06f40dd81b701960b8c7bc880b0eea00f403986571bd22fcc0ce8d270f4a348a0cec0ed10160f8c0a88cc51a82301c67c8ca11a7601040ef883f1d1e3f720c6c001057e03b41df8e330c6905c6120800082473b840b880fb803e1762000c18d05ae156c07d855d037e1c2c04182e3033a00046b383610a3206d468081511cfa47345b78c848003020c0c682d70e1606fc2ae80fb033a))))) (q (q (q (ReplayFast.packedGroup 6 0x8363148263041a01fc16982b312d62b9c50e854d0caa15fc32785ef0bba2f3c70e8ae302ea46cc5a442b387fe03ac1318b4b0a9a193c2ee8e211465098e13183e1056636e4327826307fe17746d68e2113310ace03f820d04c60afc1ff891b05660b94687845309a210141c2907b196e37f215fc629041a075c15f8967138e28646dc864d0bca193c2f784d6857f0ffc131cdb90c9a083431480eb04c60afc296845d079219f2131c0eb1b7219342f2864f0bde08340eb8263078a270426b8a14878b18a4075820d08f60f1226bcbcf1baa39ca23dcdb90caa15fc32786150c5614b4176807f01ea117426483c901ca3d841d18701168e110c61784d109ae197478984ba87930f240ba8f10879301fc2648b35047e0b4c0fa81d110d90f166dc864d057f2b4415f90b284c703ac314820d03ae25f448f8db90c9a179432785ef0a5a24cc12c8262870b101c186c3ff12bd085677f80e4841b03ac10682152116475447742158f5e2602106c0eb041a34848ea8384841b083418691d51b7219341ff8214861b36e432683c907fe1eca10ac8b70d6e2292106cdb90c9a08348ea88bb0d6e22a2106cdb90c9a0c341e440eba27201fc07582490472124c10684ab024e4072075c21500fe313c0a485731b160f1421e8285025a0ee4255873909261c44075421580fe18a423d807f189e18a46c5866f025a0bac03a8215043a124c261c4ab01d70fbc5d080eb0986116c010466f878a313c2b98de50dd23772314c74100fd11de5ee84771801165668d847719bd098e6a488350c720a2203fc45d000201fa0d6cef118fe18a203fc27b02ea165433781ad00fe0fac250880d207a17742fd826314be2b446d9885884c7165403f866f035a0fac24b84a5101a19d4393840104c62a32393c263108119d613d8175207a17742fd8a5d159e36cc42b407f835a19bc2ca86750942125c3938ad100fe271a393c6570ea627b456782550ef5160e298858304f506b6337859504f619d42508727035a271c42c909314bd06b624b87e5035a2b8a393c6750cde165413d8729092e05d43a987271c3d1d4e32b89c48ceb0fac337d05d0b2a19bc2508497094a259c4b28277129d19be2ca891b0a6209ec0ba8f0e8b2b09ec0ba859506521284252866f0cea1ef4632467584f605d470c8eda8cdf09ec0ba8595065212940f98e190cde039433a8453064e14fc00746758652128470c8a228cdf09ec0d684c508060fec42488631c6e10442b781f3105e08ea2cad05d0b2a128413d81751c323ab413d81ad0b7516562018595100d06b62b787bf09be114c0d691348cc7095c4d045df9cd2063a1f5c3eb04f5165613d81751b72193c315846484f7000413d44e78396198a13dc27b0aee419c2bb827b01a611e62078d3e84f7000413d42dd9b52409213dc75305ba09ec2bb8bcf15c6114c2ef8d6884f709ec3a983b505ba139c23c89411b9e27da273c753076a36e43268d4f0c9e18ac3fc84e70992207c2ea845e89cf1e943fc4479826618ea16ec00108f21d4c1da859508060fec2738bcf05ba21a44318fef03960b94331c4d123b50b762738bcf08061d4c1da8f2f05ba373c41588808bab37c47f744e788061d4c1da882d1dae19d46dc82dd0c9e18ac5e7845f104e110c3e244798b2a198c3a981d7076a1ec42018e870ce219bc4038db90c76193c32a86590b6a0b942f7857f0c0210141c4811309a20bbc1f9809b04063f740718de12152139c23c82c88b2b1d4c2ca83b523aa100c3ab87ee8b2b198c13d82db0baa14b4201905d0b2a433461288028f63100c3f9466384f61d4c2018bcf0cc620e23a9c7530f6233843a9800120ba475440685310fd11ec63a9800104f61ec482e880d20da4194837909310a51fa62a4864f0c9a17bc2f28bcf1df6463a3d8c753000241741ff8403101a1ec424b84a51db61ef61318c988f6314c48ea85490c9e19342f785e5104646ac5e78eea8ea71ec4000827b0ea61ef42508a5f138e259c84988588f7b1d4c00087e90eae1ef23f4c7530002246c29885490c9a3a1c4b587b38d6e24ba3a9c0010ea6128420183fb102a200c4428dad0fd2176a3a9c0010ea614b429888188ea7100c3d987530a911fa643286b710511ece74387f10a62201c2a4864d0d6e1fca3d8c5770f62125c25287b30fca2b8c13b8a968fcb129424b84c50fca00044b289c515220ebc00980c309a205ec5f747b3894a15dc3d987e584ee03923d9c1f3098a15bc3d987d7876e1f060098e3709c234b411d47b3894a125c6bf47b180021ecc3d887bd92d62e944e547b18ade1ec412187bd0f7f13147a547bd979e100c44047b184f61ec23d9c27b098a15bc17284d123fa1ec6262800119210aa6000905c84f709ec2bb82a920cd1cfe1f0897885531cfc250827b05521ec432b8c648f63125c13d8bac8e7f1cfc13d90648f5f4754482473f8eae1cfa154c27b05511e968ea87e88e7f000413d905c86bb0e8c7b08541034e13446ed835c8cc71504451427b84f6369439f86628eaf14b46dc87538c9e18ac706473f856e025e2b98543105e0c9c066801b002a02ec0298097082a1bfa331c27b1b4a15dc6b4427b8cc615dc13d87298a8a39bc42a472580023a1a13dc5771cde27b400085731db209ea331c5770496198c2628e371da6137c39247278496131471b867d8a8a) (q (ReplayFast.packedGroup 6 0x15c42728b31014d014644d8d47033a01448b991991b2906764c6819d166215c44c884c3093a0be44c3419d8af6033403a91de82fb0004160816d1136034415b8d4705da06cc0db81af16ee330c679817d19d905b615b8d47036606bc1688e5a81a30b0400082b71a8e06cc0d782f701a2396c44d40d1856e0a4c00d829705f6351c17681b3036e06bc068819d16ee0a3410d40d1856e0a4c0b682c1000226340d780d1234a264424e82f9865a256a068c00105820adc493898d0a6e06cc0c8813f0986034414485810cd6120426885631329034600080d1124e096449d428d8c0a036c5bb413f858200044c18987027e261441a89888437308c0be8c28827f06dc09f82b7043a351c16082ed036606bc00084ef051a181417d821d12c609ec6c5886e827f000415b821d0dc6260c0d981af225a127c24084c50ae2255410d8e3713121cfc17c827b027e2cc2146cd470322000436a8f170aee26144908695112e2ddc06d80e10a8e19342f2828c8dab26444c386f50d2a018455b889a851b0a34342c259126918165ae8c6f190205f463c4097856e1f7c04b443f8c0a0e7421f45678faa4692240c5710d090f2e59f8ed50daa08fc0c583cb09010b5e2b380cf15760ed4072832b0aee2a4c425876b05ad159e55e8567019e2aec17284d10d5200040e58cf48acf033c55d80e50002159a2becdaf1c41033e60d856b085a15f40678a0c8bab14d414491451b79033e0678d91019e2a9c60e8d7714a1033e15d80cf0a9f14ec243c32b090e3912067c9b90a72153c29c800112b22af42ac8fb902ea43cc8b08405019e0f5a2bec00112b1159e4ac8aaf157a0c6446e83b50a5a15243268d4f0ace283426485d51579159e1da8c9a8ac30b6c70744399d921f548b64431892e18ec7f791d505ca16d42be809b0226081c26990348827134c89b43ef84e210c218cc3b5213d0b6e0ba857684c315a428841efa1f6359421c41e78bc638820c3c95d1c3a2842006c843141d000e001831f001a0dcc2bb839722da079c289400d8996000c0f78513096611ac18f804f001a061c4d9400d800607bc76f85690a2612cc196919f09960c7c25b84df04c2003416d846b09a21bd413183f3080a0cb40ba90650ace19942ee907505ca09cc161831917d50b6e027800303de144c259831f0ecd0036265800303de144c259846b04c63c84196919f001906160c2802083df132c226846b05b6156c0f742db8a060b6a1e0c76701b10b6e265844d22f507be12585771eaa07bc027831f00020b6c16bc0c719d5098e001804f099615bc76f850f1c5a0e5c7b882d707de098c7eb42d79cee0fca13fc1e70a2100361f9874b030e34fa001c57703060e2c7b880030e960fca001c38b009e1134209832d001a0f040568577009e0c7c2268413001a1d9c19687af001e14947b98d31089a013c2098003001b15bc3ad87148007132c226832d00060c7c0278577001e14ac824919f08261de40ba84050f5e00343f484d10a0a3d5413f806b05ae158444d8c3d11391586808907485af0b5c13985db1a9e15841f1891485af0b5c44d47e98aee11342658abf1f8a1fa2006c7af03ae00343f4cee50a0a3c5425e400d82ea2afc13f84d1001a1f96139905c801b176c6a7856120c9000e196804f233e104c00184e30e2a3262001c31f0716013c2bb844d001e3614824919f17da1de426584bd0a223fb42b88769001a2dcc161800288270e2c7b88413065a4392272c57109c919be551813b149904d641d81351ed629ca0dec45d0bfe137c2628545076a087480b91870196031c161866f037a420c0b18169091a0d840e2466f89be405c8c38d710cde12322ffc7850bfd19be0b487488bff08742a285fe828b2e2c1f68b50827f15c409f81450cdd1f563e0832d0fa9000e6668b8119f62fc40018d028fab467c3e0c1630002063a1a0c3411fc11ef628f8d5b1b61022673c80891e291ec60bd87b08f6705ec74547b18002249a2ccc3cf02c9024e0498598848309045c747af80ea3a222dcc5b9022a02e48e547a592020ffc47544ed872213b23bdd1d516991d9613d80c88eaf006c0c74753876a0b92278cebf1c5607e2102c4f1193a329427a8c8082bf057c102839a8e530b4417f8eb113e91c9e2638d568dd31274305466f95be19ba330c3dd0cc1154629e85510ab23ee422581a71efe452418e8cea8cfb2acc2038a9a8ceb0edc2b787c08cdf13143ce850e8cbb1004733414b898a0edc767830502950e16132826710da0332180c30112210cee1328384857f0cec3a740978002025c15f80cc85bf0b4c16f8c1e8bdb09940cf816502de17b2314d0b1162d025e3ef809708b1135e06a881a857f099c05d82be8987264424a898c88f71d9427d43c9888a3b121e3c8e102f625721e2c3c7162e2b1455d438582fe217218ac3e121790afe0d3904a851f022c20a87d484c702bc59d4147828e12ea10ec00101a103ae8c0828e81a3034489c845d00fe03ac25280d1029215cc0f982d301ca083680e8285071e0ee424981270dfe098c39c821d0985034603f80d1041a0ace2b88f38841b03ac252845d01ca3bfc50240d180fe1d040758497094a128422e80e5041a3bfc068420d81d612844dd84a1041a411c43e420d841a030a131c783062908361ff890081d703ac131820d08ba19f477f8bcf1dd1) (ReplayFast.packedGroup 6 0x9e0138025004631c4666811d01b2005417f868d041d009e0128bd7004631c466c81f3076a009c00f8321063e0c748b18cd1199e36541ba834b06c621b454a4027823a37ac0db402599962f5c0118c71000a00040e38cd9223e070427b8361199e00bc1be8025182a009c066801b017a0cb4629818f022a2dc466381ed199a047c6894027804631c41b08ccf06fa00bc66c84f703e62f5c07f8c53022a2dc466381630d3100960118c710002071c002911f038233640f983611b2a3e342cc86988047008c14b8b6b000a02ec000803d019a0d840128e931c960c9c66c81f3076a0eb40db81890e22342a012c29716d6001401e83611eba07dc666402399aa037460a4005999a0014292806f00460f6418e874f1bbd008e002829b1bbd0016051802b00de01dc0118075004e31c439d800516d60a646698f9301760f3c1e68e17166e0094667402b85320ddc6694027868a00160028ccf0156332c01182f70532334c18e836122d2336424184f70a260b5a002c0a117ae01040548c710156332c66a80230532334c046806f000a0dd4668831f21f60e541f28c5301ee043c01380e7016e02e40f083cf1829009e1be802f085e16bc6fb85a70c3a01b42d9878f044a04f2002c29919a60df40548c7119aa008c17b87b90c36186430486130b1e009c0028332804f02845eb80a918e202340398057005603d407b83e501e2314a012cccb194e00942c8802680570234039805706d603ba011c29919a6335c011842719a9008e66b8023199e00e45eb802b18e202a401d82f919a100ee01d80af199602a45b58041005e0a64669837f05ee0234039806f096e12cc663831f03fe024c70385c90b2e145c08b8c1518a603041e0409383b607fc01781cd02b21da417d8093022e046462980c1182900ae020802f0532334c17b802b013a0a5c5b580ab199613dc66c402b80760a64669837f05ee0a5c5b580ab199607fc663802b0c36182425b831b19a100ee66d803b008200bc14c8cd306fe0bdc0468073040613d404f809d0c36185c63885870c0630d405480250232333462982f9182a334406080d9054605943b44039814a02840e3402596d60094653402399ae008c1568cd100722f5c05282aa8073335c01182ad19a200e45b580ab0557332c10181ff0556336a01cc29919a60dfc1d48ccb015e00e21d4c2f70056186c17dc58720350ab614c8cd306fe0ab430d86190b0e163c17d803b999602bc055803a868b0a5c5b542fb85ee0a64669820303fe333466d8cc705f62f5c1ba8027194e058c80d8b6b00ee01bc18e836100420d146c2847f22850bee663829919a602845b58cd90b46329c0f58f6e855b0bdc14c8cd3011a0ea41ba8bd7014a0bec66540238046028e5eb80a1014600ee5b58039852e31c2015c2f705320bec66940238532334c66b837f05ee02340208023182a00ac08c82ac80470a646698cd706fe0bdc046807700ea01bc01d8c710152172c5b58ccb004600e42c5861d05f7121466c42f996d6008c14c8cd306fe0bdc6ec403b99ae044c020829919a60dfc17b808d00760ab630186230c2e0f941d48375055900ee09882f7053200a45b5803b08761d7217bc29919a633541aa8cd881df03bc66842ad9ae23342077c0f501ee314c05e80ee855712dc6634299815a02cc0e3429781c2335214ac53709a63e22146c2db1c3d086e1da85b483bf05d40dfc2291ce106de3a782ac8313062451f419d8b7a1e040ba85ef03ea17ec6e441898312067470e85bd0bba038c2fd81df162606fc570419d8afa05d40ce81cb03b224340db82d9033a087c72d41b784d606da0cec19d15060bbc67385fa83bf06746dd8a82837f0fec8c68afe836f0674541898d229e21fa0cfc32d233d06760ce91390d1106761558689033a15cc76c882f050a018420e419d812e1a220c4c001131905f626b8f6282db14dc29989f2826b286c8a0896881a30e3c41840cf92fa016624a897880a30344067805900a20644000817d03120aec1968e4902da455c299819d124a252c49c813503bd067624a894721fa287a0c4c001031105f606880cf00b200040be8189865a029a0bec1f3019e14ec193816b0ec505b64c78993092a2622068d04901a1036e171824081a3033c0f9805900a200044b480d108062012068c0010586067c43640cf80b20004067895b2176414c4c8919f00024212067c0012092034406780db12ae12544aa40db894612744c140cf930a036c067413f928a25f4114889481b7128c24c898a814f130c4c34059800201644c7854500a214bc0d780a70a92196430081b705860a5414c81bf00020bc44a640d1835e15da053c5771e390166000854500a201641da82c280b314b40008051036606dc0d781910a9219543198059052a0a640688577014e251c0c484d109a6252c26285110ade3812068c0011292029e0df863a80b315141614051835e0adc028821d0aee04fa028c2b7058206cc0d7819100022634493853701a205b444d805100b224ea028c001035e06dc0d982c1056e03440b6817d00a2249c0c880a7035e0b0415b817d000206dc0d980d102da32cc02840a7932a362c4bf8101127609642ea8405080e0fcc4ba405984b20a2402c8d6e80a3226c6a38051033a036c0538b32833b31ec6a38c751136076463640a7814e130c2bb8986814f))) (q (q (ReplayFast.packedGroup 6 0x11b44a2808d03ae1b644c08533029e25fc7e5864f0c9a19642f78d4f0bca180408d891f1fe636f426c80c105e20bbc6a491ab0226026c0af411b811a046c236814f12fe3f2c32c86010c9a353c4c0894503ae1b6436e87531bae136426d8e1105e1046e236814f12fe3f2c3268d4f0235055689e808c829f260409f897d0c221994315814f12a60cb46c78978829f19a42bf860b12c104fe2b4808d12c23ce482f413d8a6e134c23d408d930205344be8057128a04fc046897b027a0a5448f405780ae3bbc4bf414d80ae41244bf408d88a6015c4bf814f029a023486c8952829b14e42b4878b098a40e2046c14d128a02344bc897d0946225487783a312c1053e0a684df027e13444a2898100ae25fc72590a7123d023602b897f029e25f42b4808c829f015c4bf8577029a25144c08453112a1b7c114814f0aa2247c29a815509a23e220aac4530a721aa4109848a829f14e40d782bb0916247c26890a6829b015c384897e827b015c725897e823f152432786550b9e15fc01acd45006a13ea02bc05712f6260408f897d20ba3fac05b813f022a25e42028577030603ac690411f823e417208ac1150439047e02b819f12f22f3c4bd4057912a047c4bc8057123e01fc10e8531128a43340de897c824306f482e4057912a047c4bc85450f0a25f402b8945130214b4866411fa0c225844c0852d023e1aa4268832d12a6467c18a801112f9047e08f844d1302159c4be832d12c214b44a982d5062a3d9c2eb897b066214fc7be411f92c2113426389810a5a39e425d856709a225f41968953062a004208ec5490c9a353c4be897b023718444c041158a8a03de07b89610ae213142018d5f0ff903de4bf897d12c2015c4b68981082625ec4c083b512c2100c3fe8db90c9e18ac22985410a52099c7df84c90dbe0adc11f83d108ca09e436d405792fe11741da828301ee25ec2a089811b72193c3158e6504f60adc0d3800508be11240cc85c10c1a0ed46dc864f0c5625f422f844712c219542bf852d0dbe015c4a9831505aa1c042eb84d5066d03de4bc8bcf12fd03be4bf87b715a603bc3a78a3113be36b42ed90d113be1adc58d40ef95a625fc29382530ab20c7c1378a310bb638541fd8af107ee038c16581cb098103462ba80328183030407b80f101de034451840ef81de28bc000893301e226742508ba481df03c408a8a2b01de28c403f81bd179e28b2077c0f11caa03ba08ac32d018103de1968a2a81e3463c06380c10e56327a060c0c1146203c406c80f7133a0004146893281ef000449980c1146203c406c8a07076a03dc856857709a228540ba8115145e3f94008411581b2467c8c740f781b215dc395832b054e33aa060ce4b018103c60788a311c9603c451880c181b2030429d899d0e5619246be89fb0ab2424c83f832b0ec6208a078c3e3140d036651580d9146203c4068c0d101dd03c606c8a311456281c50a9045057628bc1df84a3213903660008a2b01b2281c2528545142a24cc5198db9213e2f3c32788bb145a18ac264846502ea09ec6b081bd145e15d41df83a3056e3442077ca2d000228cc499899d01de412451740ef8f56184206cc933140e26742528ba481a3117429c8eff0256055a060c001126502de269849b1e1102c623b8c08815f402c4ad407780ee22ba055c17504f5029e10b81d4814b00044ad40a399fe33ec1a88b80813f14cc7c4409d8ade15dc7728ee7013a132c2b7851123de14641de879d089a1d6c131851501a2369a04ec09d099647bc2b7857704c63b440f486a909c214241078440813b47bc6ae84e104763574284856f1a59024e0de827a811f131413f86a8811b45f48bb40778f62279203ac4530da1017e4b3803b1b55015e2a18385018e078201dc05716fe00ec37683e305ae0e1477f405793161bb4895918d017a2f3c4c28577065633aa01dc0571326370c32785ef225225cc01d87530436134420283f301c61aa40e582c91271015e4c9803b124a2f94263844d09a212f40e58366807744a44b9803b124a3534327864d0bde353c4c98dbd080a0fcc3af8938807726141da854d0c9e17bc4c983b5225225cc815851f12723f4418b82c6807302f408180cc805744b405340299bc63872012c0250311009e297816c804b4734680402384aa38e46d64005804631c40128cd300562dac7c98e530a86009c002876d1b0d00160118c71004a334c0158b6b1f26394c2a18027000a047405d8029020e10dc219876d07a63b3419a8e328053053403880cc804f008c638802b16d63e4c05d811d1d4600ec665802318e200ac5b58f93023a00946698039076200146668739198e07fc2198cd7083e009c5eb808f0052314c8c683591aca334201cc005004631c40128cd3004e2f5c0158b6b1f26047401d8ccb00ae394c2a1803880af0d1c04784ef076e0ecc0aa8f8f05da15c42af83110a021ce4119403b80562dac0118c711f2604740128cd3000a00ec1db850b0a1a053c6af81548077008c638802519a600ec21983f48077008c638802b16d63e4c7298543004a334c01cc76d016100ae0128d6719a5009601280278046017c6384025804e00947c98b6a804b008c63880250242335c08d8c53010e2f5c002803d068e0d8466783f31ee233441ba8606804b009c012802318e200ac1708ccc8057008c6388ded0549) (ReplayFast.packedGroup 6 0x254026821d0072424404a8f2f01b621b2026c095064e01ac06980c71ea60134436807b01b705fc11b40d3865a025489c906681a338bc0fe4095812a034c01c80d081a7025400b80d3007301ac2648d3500020c9c06381cd009a21b40e88cb700f613041cb8d73231a00e471840d38002033405e918d003a01fc06440d1812a000406680bd231a0cb40694095865a02540689067065a00040358049064e21b406380db083601ea068c017012a034484880d1003a0a5c092815102e204b61718c84824b01ac1968001009221b4063841b01b713340e88cb708b6076c281913a81a30cb4000806b0092133400e807f10da074465b84e301ae140c89d8a56812b005c03580d0802f0074035853b1b8a35f42ac8e45067a005c0bf816f03ea35cc65b401780d60c9c0008eef003a392400a853b1c8a0d843b181511b2a036a00ac017002a025206bc01f00f7132422d80d6809b132400b804d00f63cbc092811081af074408840af82de07ea00dc01b0199007600e826504ce1da4000801d0a4e099413384c90a8601ac25d84c1009a073c01084af063a0c9c09580331eba0f64066839d01ae2cf402d80ef1f36132429384bb0982072c05740ef881e0502057c175073a101426881870b56038c752855501de02bc1da8faf025a323c688842f155503be07783b507c63452077c0ef07fe04d20c3c505077d044625e8111098104b62a68faf0c9e17740c340d5847e3d24173409599ca008200ec5431eca007404a84c90486073204ac06b1e92078200ec0c70037007406a854307b204b472480bd231a02541eb836106be005400d82ff1c86099c000832d1ae207a40fb81311d9e11042ac855b03460a3c7988205046a02d40f587648347068c0f882ae83d3099c00a81e903460ad20fbc0d50a860f6405e812d231a00740008d71065a392404a83d706be006c17f8e4303ee08160c7876483ef150c00080152296392406a826700d60ebc11a84c9006610d40f8919704f6396c0fb84b5040907c62838ebf097d04b600e80d50a860f641b0801b05fe0f5c05e826706220004196818f232e01ac096831b1c960c9426480330aea38fc0f884f0864b150c06a8267232e04b415b914b0b56132425c87290b410c6e00e854301aa0f641b0831b056e2d0218dc54301aa0f5c2028e4b02e20ed42da883e862309ec7259074803b005400e882b054d0bfe19e83d885f714fc73542f9a00e2e9a17bc5d9207d0b867108dad113d0b561ff88e88597125424c82d6858f000410742c39c420302156c00100b10aae2508188854b387406042a38546087477789de85470164454845d0efe0a8c4ef807f0652415425089db037a2772151c2a320922772151c05908ba1dfc45489a904522d146e6429b84aa380c6d6408f8ad2023a14cc2d900650a5e00082c2851b0ed42a4427f9b460b6c81e42799bfe32620efc1df0aed098e262867484770cb40f6854e846741343d9421b8a621cba0d4c4570351085e2258f5e841f017c4c8412588a604920fbccf7110507b61968dc083d315cc37f41db898a0f6a0eacf2f0b490736229832482471314091406f80de1f3a0e0c56b083106de2e786a9039635120ccc2db1ce1058e0a78d1d02c5064e529822911bd060616d8e1c82db038c8c64165880220720b1c14f02c60b5c04e8c2c82c7053c39185770316060c2778749011105561da8db8829f28240b28ab3029e2ac4076852d076a1b920a7c163149a39240a79045136a05545514163829e15c477282d3151d053e0b189b5029e29340388955156605b455883b51b9e28220b6c163136a053c15c8a4c82c7053c526828301ca2ac42b68163080a05b40a78a4d02c61014038895507e62824071812882db19f47268aa282c7053c526807112aa2acc86f8a0882ab00048788954829f0b5c559814f02aa2ac43a984d302c62ab20aac155029f2824076814f02da0bb406589550cde3c8a0b6ce4901d9053e423814f155a14e42008d9f15450596000895482c72acc0aa8ab102bf1d4c0acc4d1237505568928b7a829f2acc16b86110cd600040f38954823b025c076408f811e15da02cc13f12fe0164046913d022a25e207bc059011a04fc4bf80f7043a056207bc97f09de0164046811d12f62cfc07b8978823b0ed4236852f023904fe0468c7700b1046e29f833f21b621b202cd05d011a01644bd811b011a1324067897d12c204fc4a982d5077e128c0a7898102aa13fc320863f0c5617bc6a7845f0f7a03020aac08d05b2087c71881cf0302348a0a7c0cf011a13246b08575011a04fc4a980cf12fa128c22e805912f61b7c29c814f1a42114c264852909d23efc1338371228e09e20a7c981019e25f44b082d5011a132402c897b123e14d43f684d121063aba09fc08d099201644bd84530dbe053c29c813f0726016c436801f03a23fdc260808b08360dca0a7c08d099235840678574827f023436f812185b2132443681d12131046e59f8978819f033c4bc819f20b9033e09f897f00b204844bd4059823601641da897f208a055406740599302046c4a280c1029e01620acd13d12f1016648f8ff30cce17a433285ef1a9214dc04681d71f1246ac7c3809b0326380489e8058829f03046ac8945123e260429b811b011a1b6436e84d309b2136c23985d503ae46ac2db85e9022617f45a982ee8237)) (q (ReplayFast.packedGroup 6 0x416021804102422efc0478125020a312a092c0430852319a047c07b022a15a4047412180f212c403d812d024a0454047c08f02410496092850f01d904b62b48115024a03b61f980ec824b10ac1d286ab0e7a0346020804501a104560218041008a04b203cc07b008601040228bb718ba045403c8c59024a316c213812d8e8a030435987ad05923ae40f141258d5201ec2b48423024101e6771838b098a0fcc03c412180860104022874501821acc3d182c90be6174c0f18fb30f5a1be40a641158086011462e8bb700f604842b48ee318b213440218045022a109c62d412189a22edc03d8043008a12b40848c47022a10a462d41158086010402287450f7603043598f1b059214cc2f9868b0ba639540f187ac821f011402182bb18a9042e15d8be081e7000436440ef87fe1cf2076c3f90f2d036e5da8bc708e62f1206cc56b0fad035634f80d38a6a4532068c1e322022e5a011ceef004602d605a86928047034489c802281a31af40118041008a1c9c3e58001012e1bc4865871681631a2c0208045016203445ea8bd9096e11c45ef40b18d160314020804517ce12dc05840d1808211cc23a8c03096e28a2062c04700822ffc5ed40c3880202fe1ff867a815f02bc3da40b980021bc2011c0231dde02ba05ac4030f1102be1ff878880473bbc3da401988ba151410e80730012008c22e80191152236429884a50a922f3c327864d0bde179477d80d880330ffc004821d015e008c46a88a511ca030c29885490c9e17bc32685e507ba14c446488b7018a46ac6fc8f05003233bc08780b90b8e37dc32e40af8a8a087422e8072804702bc03f80090092032c77f8023179e22ac8788898815f087403f800900923bfc04ccbcf119d025625082c6804700245e788fe801300248328009179e008c54c8023037a025404c80a387c2153204cc45d076a129410a40958002002432785dd012a0ed42508993207e27c204ac00100121dea011cbcf00122c540de8b19094247541564009979e008c10e82b701320c64065811502aa19346a783b50a5a1b5c1ff89650a8206f40d3805f000a10242298529057e0c545ce90bf0cc230bc2eb840b044608ac004402381460c6401180948147008c0008231004629640eb8e0502f638742ed85e30d6e19646ba82a28047028c1da80af03ae00042968f4f00b244fc151817b004604a47f48843204e00b410080431b6e0f9c1c482270c4502be06083ff20de2662051c0010a5a15243268d4f213e0164050c4250842375a04cc07f06320aa204ac0011c09022e3a08657049615c40458d1d186611643f1824b06ca071c0e48161031d022e32b824b0ae230cc6b3821881031004338405b85860162019cc250992031c0e6803323f63d42019cc250992031c0e6913d0ec600cc19780d707e6040c0904033996e13240e884c1072e00cc21a80d7072a3044085805b011645fc80c406b80d6005c0248073099e0cac04e844d010202fc83d840d06d23ea2040d1ef099e061404c802080e7012400b801d00e6360c7298e3307aa054c7c0407380e6012400b801d010238cc841809501423a9c06440a180fe053c1718cfb014633fc1a4877519f9025600b832f0642420c7198049003a01ac04a84c9006612ec2ba850505c60dba04ac14f00fe2aa4426813714a502060408017210502060408bc90092005c00e8c890142322c1ba80951c66321c1a48c8c8143005c0508e33190d028600b801d191a1dd45aa835101d902560a7807f15290206039804917da389400b801d065e0c741a6814f00fe3112039c01d052d012603d806b00e6005c00e80c7012a01242648033039a020405780a10616466405a817f03d61d2426040b580e601ac00e801700f6025402484c9018e073404080af166a0e0411b85c31a8e4052057c01d002e01cc03d80cb00d6025402484c9018e07340408b350a7e02bc74a800f046d0286050801d002e01cc03d806b012a012426480c7039a063405a801d002e01cc03d806b012a0f2c04040b581da2ca45c38ba68143007400b807300f6032c03580950092020489c821d016a0be400b801d014102d600e801700e601ec035809501022cd42288dfe815f00745bf80d704d1028629f8e9881030a5c1718cff17020a040708e5302590126035801700e6025406580c700f600748cf82b31e720a5c0358049099a0204076832f063e0c7425d8505069902566c1803d0142042a03dc01d0a76391418e80c71dde032c00b80390ad6325459b8e99042e08ea039c01d009645cc063810300e614ec1ec831d0072008459b8559015d01ce03980ff0206031c025801700d613240198081012a15d403d830903f207f406a81cf035e06ec1df80b508aa295c3d480f2812b031c0258081099201cc06580ff003a45cc63e809503a209a401081d521fe3ea204ac01d22e603fc63e80c70096020403584c90206005c71884c122fe1b9c20b80ee80f7031c0258081099200748b9801700f6130479086e680f701ac01980730aea03fc00e8de71f8501ce12180c7099a040c03580d10ed2032c266810300d6031c02580d1004207e45d5801d1df200cc2b4801718e60a5c04081cf202e12ec8fa80ed0356141488f807301e605cc1b7404d8e3a2c2a01cc06b002e3e7c2164017803a3bfc00e8017012a013410e8039227241d201cc017003a) (ReplayFast.packedGroup 6 0x30a05fc02309de002c02e80b1051a08742a484a709361a2c00080bf008201142bb8175167e0cb40b180d90d4d02fe06a86e08163002c29680b91d8e002c29687368073002c01180d1043a02c400080390dc21b1436386f7001615141078041008a02fc2f985f50ba619ac308868b167e15dc7ac869c81ab002c2a2820f094e0cb43674039800202c4068800b0046087402e800b0086011406a868b13da152424d87c700721cc206ac00b01aa14b46dc845301b602043e385f5094e19ac2b180e509a2436206dc0430082011459f857702ea3f4c37d86a101b309fc2e881e481ab010c02287d100721cda068c00100ba002c0aa86f71d8e1cda058c00b00ba02c40aa80010dee008c02180450e6e3f4c0ba8ec901aa05ec5d586c08163008c06c80d10d5a194c89e84cb0aee113432b81a5031a018434580b1018903660058023043a034402e814f0e1a14c406c849f098a46b434540d5801601740aa87d081a30174011800b01aa0ed40aa855701b603443e840db8016002415b87e30d81035602e80230016087406a870d053e358c3d140d98a92002a06ac571049e132c04e85771abe37cc89e86530d5a060c22686571cda06c40d280b081a7301425b8be681a315c40238041049e132c6af8df3180a2fd417e8002816b13142b8800b1abe09ea047c79107f61df202ec02300ba023c005821d016a44e43d183ff0ef902fe0218045059902d689e808e815f010402281e4811f023c34f864f0bde01146a486a0811f02bc000808e815f193c2e78045008207940ba85ef1f76002c10e85770e59023e005821d0c9e173c02080450dc23d642bb405d8016008c047805d00f3025c004405d8c9e008c04785ef00ba193c2f780af1f7644e403c40af8c9e18ac04780af22721b4a057c00b076a097c6d281751de2118434584431df9017622e8043008201143508fbb0d3a0ac46d287c117c231547b6810300b9023e3278d1d0bde0004040cfbd0dc1008e00580230102193c0aa8754810317bc040402381e609ac37e80230e8e09fc2f880b48073034c2bb402380161bf429880230e9a12842a4864f0bde02d2011c023013a1d1c00086c900721bf406c86a3004615bc0578f390ced00e600086c9004602743a3856f015e19dc00583b50eaa427c14c86a28047002c01c82db0e8e006400082db0e8e002c3c280228103000405a40398086011400086c91fa61c6a011c68b05ba02d2005c023001602bc05f400b8072002c04080010d3902060058039017e020420086b28103002c05f8039011e010c020813301fa16c46d18dad224a1a7a005c0d101aa000400580db0102016206dc0bf026603540478043008203f42d88da31b5a10043d690450e0d034606880be81b3010402290ca81a304cc06840d59c92023a061ce4f207902fe00580bf0016030c06c868f098a035206cc00b0082008c33b80390cda01140f185cd1c2a3eec33940d58072002c336808f007e0104022809d01b2395434386790d163ecc0bd8499088a18b42e840c38016030a05ac6c91f761c6a01cc03907fa02d420187728073002c06a8683011e15ac01c40d5816a002c20083f90cfd02d605a80d508061e3206ac0b500161a5a061c0c30d0502e600086f6816b02d420080b8817f000433840b9801602fc05ac00b004602d400580b901aa19ca05cc00b01721ddc0218045059217d433586110d16443c04740b98992023c01180b901b603a407680cf8002033a076c08f0016008c2bc40e9a34e1baa06dc08f0016008c8a785790d050356201872081a705d47e940b98ad215ac3d640b58cee02be201873c811f02d4005c08f0b9a38540058043008a0b24399408f801602bc35e808f00461d44020804503c61f7404e87cb1f6602e2057c023001601ac047c0af0017008c724800a803f08a414a400b803e002c1718043008e0104631810317ed002e021800b080a03a400f808f0e36389c37e408f8002007c074800b080a010c022808f0d8e034c362408f80f6002c20280e9003e023c06d80d501821bec09d907081ab010c022914d1fa614cc29a817502f61a2c2588fb90e19023e021804501aa1a8200fc07b00860004076801f0d421a74047878681db03bc3a2401f80f6007c8228114803f03b42fd9045003e1cc411482f481db010c02080450b9e17bc0f182c9208a1cc2074c07b01b6002c79087bb0eaa1b0439b80e90086010402282c90be6174c0f190450fc103a639b86c10eaa010c020804505c61c646fc8bbd0be612c42e981e30fc215a4084813b1891036e0058f210086011408782e318ad023e359813b0d4501e606083ff0e41007e0218045059217bc2fd8dba801701e40058041008a040c5f18041008a042c171400b80f23fec03d84b70962036c81d8115003e0404005401f803e023c03c40db803e01ec03c8061011f01047fd8bfc803f01ec03c808f003e33a429d911a803f12c403d84b70ad214441c591790166007c3a180e91955023e25884b72076023c03c807b022a3fec02080db084e2fea06dc04117f1023e081807980f212dc03c807b0086010425884b901b62f0c635808f00c231a481d846318be13d407640db80f212c403d8213008601040828125041602cc1288e550d16018406d4125824a09847714125800e01a4033804300822ed45e38bc51772048673d8473025d)))) (q (q (ReplayFast.packedGroup 6 0x18040a782d7076a000404780d312ba24fc89b85b5216a1344202888f196e03ac89840d38016003407280450c9e17740878e2101a5043e00e80e4811f002c006803101ca0ed400082d7011e043c42787f7103a03647f7875309ce2122087c0010806253c0a7810b876a0faa047c00b001a00c407280450cb2053c16b800101a6023c201810b03ce223a085c6ef129d023e3f386ef0fed00c6006800b01ca003401882451a5500c600583b5001a053c2ff8031003a053c0058bcf11b500c60a78031001100368f7808f0aee0cac67581831bfe0032052c6110189023e2bb818323de09e2006c0bd231a34aa005c0a5152a30ec047814f021e294c08582d70016237c0c9817b0019002e6bd884d152a0ffc554810f14a61dbc5078c11082208d400581cb0af9023e0478d7b00922132047c10f02160b5c0c9845d011e17ec2ee8dad02c5043e6228c190e4e0472085cc3f014a306408588df021e053c0bd8a0f02da16f2087d19f1889042e2668c4505b22a541ff8ed115510426591820f148244541e44039995200e45e68be8820b08442ae4103843a419a080c2d316620c4c35a878281fb00044a840db81b62e6a079c2a500b103167f98dbd0712095430085e30b020bbc178903d1b3a026c08980c481df36f4076cc8305e103a6160808a81b71a042ca40d989a61d4a051c09d10a101161da828d0a5e36e400e80450fb2243c000898f23aa07b45904045803a0ed4146851d0a3636e406c80451216117c31885e300020074137889c808b028c1da8db901b2036c0228001224e475436640db9d4e3ca484140d9876a36e419684eb008a03641fd8a9681b30ed41f1854c814700741da8db90146036406a40a3876a028a06cc0d9076a36e42758a6481b30ed42a6828d0a5e36e477440d5961e002448240d3916a0004507814f14220c644964089a3de13bc0eb8b7319d60c7c0444007800e10c2068c0070c450316003815a8187001c28b40bf800e167a036c00700d902e60038596816b001c30140b1800e1672057c0070335024e0038de0811f0bbc5294031811e0004018801d078d00c62628ed1011e024c0bd8785012e02c42b7827b000e14b414c80310d4a236c21888c681271e140008bcf12ad023e1da832901620ed400080af0126023a058c78502ea0ed4000808f076a0ca4057c001003a223a047d1d516bd02068ec818880d3232c09d88f080cf05ec7a3903c80cb25cc47b91d515ed017641084031425013e43084031585011e74890c68083257c20187fa807f299401f8b0700822a841968afb000225dc02289d7221e2c046d685e10c5e363c3d98b05075e23ea022c03f1c962c1a021c131073e196a01fc03f00822a84021832d15f5010e02188fb001247540208aa10942125c58282771601010e0208aa100860ed489e8afb094200641d78b048087010c0208aa10f3e0ca40ba827b01ae21b2021d13d15f501060218b07000201041c3854b0c9e18ac4bb90111ba605d428f85771ec22bea021ce4915962bca020c3e307be2c1c7248af2807f00044bb4039995232e40ee8cb080670c8c027835f1c66113c007857680470e3c14840138a6a3d02005c4c905b2067472d80e302fe1d241fb400384fa119c00580cd1b36450c19681bb08d214fc153829705fa062c009800322c9004e1968c99077e18d40b9885080170274196800b08ce11a4009400b84fa06ec7a2865f1762112c3e28297098e0bf40058240802709f406680bd08b2463414b8cbf02ee07bc0a3400b852e32fc18140078046004c00580330c9e001c146852f0d16114c28e81550aee05d48b180af16c21bda011c013001600cc327800702aa0ed43e891d50171004e00580330c9e001c0aa86c1003a001e00987370172011401187191a9217c46d1800b1b7e00cc32785310a92179c8d58065000e019c01c9025094240fc6c64039808a1c646a485f104fe1f42009c0330c9e002c0098db90072010c0228023001614b478d84d1006619946eb864f0bf6370c17782f1043e13cc21487130e0e131471a403980860114011800b0a5a3c6c019864f0bce001c0348067235636fc0908db8802700cc327800b1b72004c26384c50e5a128439840138066199437d8ff309a2002c00980c10032100439680390ce5004e01986650df63fcc268864f001636e401f80390e5a1284252873100261c7a01ccd5d0d520c7c7f68038807f00cc327800b00461bec6dc86651fe617ec03f872d013a0bbc2798730807300fc3b14033806617bc021804500023e42019c5ef1f76002c13585dd00721a84019903d0df60ed4194913d010100ce2f78fbb0e4200e4350800b04d61854023804102ea15dc13d808105b22f3c1bc868b07fe06f4060873107461c7c1938032807309ac2f785cf008201147d980af05b60202011c0b1004601740058043008a00e410e81550e6e3f4c05c4039811e00e402e802300161f446dc8dc30cae1a2c24f814f053e0f843d140b18046023c0ba80b4811f023c005805d004600e43e3821d02aa1f8201cc08f0072002c02e80b11b721f82058c0010dd6002c1da85770e2605d40c580c30d7100e601c80230016194c356913d0aee02c41da86571aca35ac030868b034a0312058c0230ca644f435680470082011403080d2811f002c011805d01620a3410e8039017e023a061c041008a) (q (ReplayFast.packedGroup 6 0x9ec0ba8c5100b901060008040818b1fd45dd40a39dde028c064407589a201d205fc4a70185028e027832d000a203c05184a7009e00042b08e86809f01fc02740a39dde028c05f8b0300fe2bda05fc0a3018a01fc05f8f3d15d502fe05f80c5014601fc4e78583047a195c002849f15e903162b880a3017e3bbc57c80c505a213341238a270afa072c81640c5818a3bbc47c817b0f36052c32b80050312289c24c83c8818b3bbc84640a381462b1a05fc0011dde25cc4ba807f017e25ba061c32d000902fe000809d211100a6141807f1de600a4141807f10f5024e000898880530a0c03f853101ca000401485490c9a19646a780c520b500b604d802c80530a0c03f800101ca00a426280e9043e03ac05f80930322033c26880c2819f1314141807f0a2215bc06980cf20ae21d2069cb09019f114c89a409384aa087c277853101a616242db84d101361444049856f0f4102fe141807f01ca000401480e9043e13bc3ff89830f7e15bc0678f191cae02fc00240eb840608042c482550d0903a6277828300fe14c47c58f8905de17f432885e91a9a03a41048289218e094c5bf898281d30e2426e86370c4e0f8c2544029850601fc000802905de17ec2ee8dad20b500b601684dc80530a0c03f80010a6200a407480b1045236b444b40e980520a0c03f800101ca14c42a287c3163a083c483845304aa088411380930322027c0008545041e030e0558bee80530004141807f00520a0c0eb807f0002039429880b109e638f433286670bde17a477d8dad126902fe2029042805b17dc31280bf018600b414340e58506039423685310a8a00040748f8905de13442fe86510bd236e424f8473000a431c870802a81d30004141807f01d2001424f827b02ea383c82d40e9843e000441a828300fe15145a788772126083a072c07f20cd034e12a85310b6e175486384290b02426a067c0cf161502c62ed85dd1a9e17ec2f585628123129c002849b012229e422980b10322434a058d0c70b12388c2f340918936024431c90c70b1217a42798dcc812339cc6df85f509e619ac71e40298a8a083c51b86630052241c26480908053278c2a2820f14f614b40148f890162011a014c54514f6083c51b89e30cc600a43e1852d0442089c04980b11c7a3fa433281d90c3d02c60c8854514f6083c51b89e300522c74229809f89a244d2049c5890b6e17541c484dd0226189405840298a5a1514033821f044e034c0728ea10052431a048c9e30f8629ec048809300cf027c177847300cd024e2968545043e034c0ff80e50b1216dc2ea83890136044c04940e5832211cc0dc81751fd1034e2a28e73228217c40ba85e9219206e2048c52d163a114c048857d039612f42688fe9032e1622048c52d1f12210c6df8f8b0712057415040678bfa17a486340319612002447f400d892a0aaa005c90b0942244a002c001000a3bbc00580910009002e0188a4f00ce0034002800b0ad600c4069852b0a7a26dc6d685db0bba353c2fd80ed0ac9034e0058d9f00090036002803100190246887800a80f7210c8558fe88017002c725800480170014048870918421d640028c2d01a6002c4228001212604fa005c0d30ec230b400280910a72002c000813f00f6395446c80c71c8a0c7416b802120b241fc0a740d3800a034c03d80d3185a04ec04882f10bf2353c7f984d10bf617bc2298643039635240b240d3985a04ec04882f10bf2353c7f984d10016114c65691d881230244018c03100cf1d647248004806300c4075800101ca2462018c0e901d600c4005800500ce412416b84d30c22004c332866b000217bc300888f01a60bc40c5903301f20b643fb4067829e019c1a182d681d7001482480e901d60b5a074c031116a280c6138d99000900c6074806705ae00c40b1817b1c1503a6000806705ae134c0188533000a246408782b9127d039600291251739019e82480048063019c072814f0002001407482d721f200c2074c001000a03a4820893e80cf03940a7800103ae001408a82d700ce3fcc88886650276177481f8e490299019e0338001000a03940a7811505ae15a4299800b09a211cc288821f05de17ec2fe85dd0bd240fc8d5892c80cf0014072814f022a0b5c2b482ed0506075c005806709a2144423682e3024634040d9859480cf03940a7844500ce00042998ff31f1206b433281d90bde35244964115892a04f2087c2291f110396002828308da153a069c005000200c6777893e80171324005400d92ae443c5ce400b80620034000888f12ba1314005800d000224fc00282d704520bbc2fc8d4f0c22443c4ab403180022e74006c00d098e053a006c4c9001a23840058a55006226f4262905905ad00c62ac80d2801b002c0068a470062003426480e511a903ae3d3861081cb05ec0df800d0ab2001432289b081a71914002400d801a00c626282d6801b00341ff8559000a1914018408f89a60fba018c4c909de001401888d90382235a018c22902f6210c7388996801b0ffc26484ef001600144638a4b02f6443c52782cb09a606b2005ceef000b002c006814f0062039400083b5011e00245ce832902ea00142ba827b053238a2002c75901ca0adc0a782d7000201143278b9d001217bc14180d9184e02440d38005032a39ca047c00b001a039404b800b001a00c407280450cb2) (ReplayFast.packedGroup 6 0x13c0179045000e39544e8844521d209ca017c03f00aa001c2b5804f005e443c22e8055007e274c2cd808f13a1010602a817b00822bbc0df8229139a210c078404180aa00fc0bd826b000e010407a80c101e6095c2ed8d4f0bca385482280631399019601a89ce80ab020402a405d87be001202ac04305da01a479188b88087392400340359c96001a017d125000f00fc01a80a300ba010401780070086075c21c8a67139e01546dc806d15ea127c002800112de01940338aeb043e2d3a036c04303ae0eec01a4065808200d402e80a3005e010c0eb8439000e299c83789ce808701040248007006a010421c88f2800f00d402e80a3005e131429680410032372c65a804311961abc45c8893000e0eec47a404380ca010401a805d014600bc2628019196a01b448e82591286372c27783bb12e240940218e1880db0194017805d014600d400c856f098a14b48ea817b20aa129403d800504ee29a2032c05d014600bc01a80410032131465a856f133627e4498804f809e40fa017c065010200d4051805d0082131401788cb0632002465a8942805f00d4262805d008201940de8081076a14b4051802f0d5e22e447a863b000e224c65a8068805f00d4262805d008201940de80450cb218043268d4f0caa18cc32785ef076a0a0c29684ef01ea0c640048cb5126225c431d82ef0ea6375c26c8e1902723a840898221005d0196032805d00aa0112032c035033e010202ac64f0bba00d427780a314ce0004510809112dd00be16282c90a3e097412d80e70b5a37dc31280af00da1374017847c808f089411684f5016a02e42c6861300aa0db41bc4035814601740008035008e29ac57b879512e6022447b8065001205ec1da841f13a600fc7388bef22c243cc110822702320e2406840898002011c4b980a314d6017404480450c9e28942ee809184ae010c13640898146011c53589d30992010401a8af700ba00fc06b8531000225cc3ca8799144a001c57e8075094a21b40024047814601740238089012200fc6e789f88123017404880470112475401f8db90c9a353c32c80bf02f2029404088a70d5e22e46dc86590c0219346a7864f0bde1e047f7863b1bae0bbc3a98117040e026c1c4839a8113011c02e803f1b721964300864f0bde022400080a30082250c04f82d9099202ac48e9033126102ae01f800100ba03640af8970813f028c000894300ba36e432c8601216a224a048c03f006a00044b7804700ba373c510404780ba00d400080a3076a128424d8a67139e25bc01f8af50a62114c04888f30452011c7c48191013d024602e83b5006a12844e7800112de028c01f825503ae02445104089806a0004051805d02ea02ac2508a67011200fa055c175015602fe02e80351c1e0ca44e780450c9e177470e8a20815705d401f8001006a25bc02e852d1e21022602e852d076a12844e7896f016240f201ac0010146017489e803514d6250c465857702ea02244d380bf1c1d00d62bb805d018a00d44e980450c9e1774000897302ea387451240358aee05d402e80c5006a00fc29680d30156047a069c05d227a229c1da8c51117100d689e8001123a224c02283b50c9e19542e7857f05b600d2062c03f00ba0004062897304fe17f417882db22c2037470f40c580ba14c489e8001018a066444990b51f1215dc2fd84d102ea06da062c05d227a0004114889304fe15dc33381751fe613cc70740a78222029c0e98f148147028c06280d315d6010406280a305a6309457b80e5012e273a072c0a3018a2884000896f00ba00fc67385e70cca20d4863821b1b7a3fcc6058af481a7028c062909480eb36e432785ef05ca01d46a440c580ba0104169821d056e03142b98d390b520b7c25540c580ba002406290f711e1033e02c80010619031602e80c3803a0872051c4c7008247bc05140ab817e0172051d07f1bfd017602e80818092010202ec00112ea289c12b8ac907fe017457c804101ea23e40bd803f04da176c6a785e51c2a018c04089d480c714d46de8df90ac6018c1454081800225d402e8af911f205ec5138257212209b42f0862f0f66062404b83bb01022c0a02ed13d01462c0c564805d0746030a02ec8f901462c0c02090910e4e29b4114803f21da08a426384fd00ba3fb405340a3813a4242040c97514da08a4421405d89a2134c040404f8bb617746a785fb01dd010e32c86010c9e17bc17882ef0f260b12020c00101460014020804304f605d4196804f12de124402240438e4a0104085807e808301740678041000201744a1804311960314064910f14d205ec6f7904914d5017602e80d3018a4494064405d81ca02ac09980c50192443c01f800121260172072c0ab0266032407280e881d741244e940e981460014062803f000225cc82283b7123a3bdc7fa40e581560314064856b21261914069c9bf0157010c06487eb0156412443240ab807e031488788630a66010441984d3021d010e0518005018a0324887803f00820ebc06980ab10ca21844198863092a14cc2698f8700863c0a055c001008203140518005075e443c01f80ab128625c44b98133143d034e2b584cf03163b72067c0a3000a01041968a66815701042c980c50ad6424c32289be8147028c0648725070e0f8c055901081473924062405d943e25c2020c0411dde032401f80a3076a))) (q (q (ReplayFast.packedGroup 6 0x19542ee857f1c4228d445e8a3b021a28da02dc32d0012011c1fd8a1700b6270c1da8dcf15b9016e004801315b9011e018800914b627f400480010062251c71083fb0bb6178c0038659008a29fc35b89aa806300c40238065008a193c2ee800100b5019601880470012000403280450c9e17741ff8b631c42258a032cd1d0061015e0048d1d20cd011e04b8031806e2cd4018832d0ae600b4023814905a60832023c00104f61d5c0664031806e0cb4004802d000200c406a808d0182010629680651d2d00c60048e47001201045b180090062418a020c0090002442a01ac00920c500c629883f900ca001a016c01d002e00da008c00916c5002e00585bb08061844403400b92ca18444b540098012030c22e854500e60026004821d002200040058097005a0e0c0a6402d8022002410e80450c9e025c26280010ae217741da8d5f04f621cc023401180160024008821d012e1e9200cc3f1000d00460088009043a0004022864f076a025c5e7801919ce03041d2802c8033002410e80450caa15fc1da84f909a2002c04b845d00320b540184019801246ec10e401180120874000800b008a19542bf83b5113a036444c801102b213e2008c001012e015c1d288908017002403c821c8013002c00c8009076a475400840098016010407a801900ea05ec37790550cc644bc13685db0bca385400489f115ce290c6a491ab051637e41fd85b90b7d00260058009003201d4377817b0cc609b42ed8e151a9e415422e803500f628f4794830e80f71e046eb80e3080a0f9c031407580320042031c3f3000d002e0058001111a22cc03180699e7e0112031c019001623442508001111a2e94450400b8032004400580450c9e018c67388c480c7006400580450c9e177471088c101b2057c45f400b8032117403184a10016230400988ac80c7018c00c80110a92193c2ee82e080c714b429888b0808f03041ff802c80330064020402d916e09c44974019805a00248c4802d00c60064022864d1a9e01a403d800100122274050814c805b01d400284c5196a006402283b500d218ac0168271008e01ec43381bd117d01ee2ee84ef012101d600c80450cb218040238ecf02620bc200cc45d003101a622e864f008a006601a806d0031011e023845d00d200d4036cc25020e3b3a034c3b523aa06f404c406380122332023c001005b06f4023802d179e2522023cbcf131d00b60168ecf204604c42028bcf20e2248c1da863a805b11740028035094a0f8c0228bcf2056193c3268937098a17bc6a787bc80230104000802d008a19542bf806300be00444a6889d09f62f3c26891bb131d0046031802d008a193c02f86550c1e18ac07a852d01b201a400283e3008e25044a4835d0021011e022864f0c563d6c32c86010c9a353c30a8dd705de1d4c31d90b50712044c34d889107f6011c232406980ce1b2c4a483850a822a2c2944067808a19643008753216a13448dd8898805b018c065805f00ce14b40168889219a245a016c52d00be00b444590cd125500b60318db90c9a1adc0164067927a253444e892904523dec5d440638a8a0252020c07f008a193c31583b504f605d4232402d800e0fec22e803501963bfc5e78040802714c412c806d00d217a48d5828b0c96018c03380131bf2148c10485f50bde19ac2fd8dd705de0e2401640638a6201a42f4865104b2370c83780e300ea001c765907101f2018a03ac5e905160f9c4d240698be2199c0348df91bae0f9c003406d80da001c03a85f10cce46546fc407580da001c12c85310ca217a42a491ab08de11cc29083e9002501b612c853100d219442f48dc30a9246ac145847301ba3e1a034c5f10cce37e418b8dd680c70964145822f04b217ec2fc85ef1a9e018a033c531002637e42f885ef0ca217ec2f5854880ab21e48848adb07f6015400340658252388407185db221a0fca02acb0d0196261c02a85db1c4228e202ac0cb130e38548c68a3901c61e02027c17b046501361968036808705ec6f74037809a010c0008035006e2ec40c580cd017a4634263844d014d00de01b8043009a05d40008e7e809b00d48f7832b0ec61ac401a40438aee00d2020c8e923aa259201ac0350a8a001414b82e307c633fa01fc029102500de1f18004806b00141f18035006e34cc10e8e62806f087401b9007007e1934831821d16c61adc728403f9b86161201bc035006e0874002857307c601c401f8411182205240808ddf0926038c4cf81290bc62a7c51d403f8bbe09ea01bd139020644e410e90630566001489c821d006e129c0264037a272087402680052272087401b89c3159a2d6c26484d315ae01d45b140379b7219542bf86e907fe276458484c900ea030201ac21d00e200d44c28037221603da01bc071006a08740028985094e26243488071043a416a01ac071043a00d42628d5720b500d602c874116b1007e5528a70800f001c021801f14b100be2698f0a800f3bbc003401f8002001c72480cf005e43c400f402f806a441400fc055007e001c0178035003e01944e680eb065a15ac0028e5913a20104269849d0c7e00dc6a7813123223f8200fc055007e001c027801f0ad6205a00fc00715da412400f8aee809f01540178007009e2bac82481df15dd013e88780068083001c07589d1093a0432017c041000e15ac02a817b007e) (ReplayFast.packedGroup 6 0x3e94315864100a22dd402690dd00b5014601690dd041d00ce62782b70d7610543c140298292008e7778012801b003400f85391b3e008c824802e804737d4011800d03e62a2c00f8023001a14e46cf81f3091e05ac6e28763064e0efa011c023003e003429c832703e6114c3e991be8047007c00685391b3e37141df401f80460034225832b03e61f14011800d167e0184196832b005207cc00f80b3015a014c010803300a1014e0c181b480a300a401bc2970035007e00f8023065a003422583c3071a0e4424440339e5a004a011c037000e00cc043801306be0c9c01483b906ca00340f9876303520684246805102920b4c2b9804b203a04140114051852e154a01bc007006601440434033806e007c0068075075a00ca028c00d06be0d9401481f3002621b489c81a102fe06a414b81c4807b01240094037801a37d40f98fa70fb640bc73a4029803e0efc00681f30236004a00fc013003e0034014831f202d00a60cf832e803f00340f9836506be004c43681a10352123428485050a02071c008cd5f052d003600f80a100520034028832d000e005c000805900ae05ec3d986310bc603ca006c01f005200f4008801f00520cb4003800d014a0ffc03c87410025004600f80a1006e0004028832d00a60ffc0f980810022004a029c00707fe01ec027807e807b00f40044051803e0024014803d805e467c00940378002007c8788054803f007c6b58283006d00be19683be803f007c7259049005221f200fc029003e00bc24a8e4b1e3d00de29d8e44805f007c014802f065a392c728402f89de00a41df401f89de00a41df80291ad60d94196802f092a2a7424a84ef1dde0a0c13a8ce905d207cc01b84f3003e00f46de866b0c02014402980e105e5014e67887051a4901465c8870516f100f62028fde806f12542778eef050609d467482e909da00dc0298d29172a038488840378a6a125401b80b11b5900de777801e805f13bc777828304ea33a4174802f0ee213bc67484ed050609d477782e904aa418c26985890322036a017c4ef09da0a0c1cf80010126260c06d802f00a2087c1d54029807a0edc19680370051014e0008948806f392405080070002026c01b904100d6027a01bc001000e026c050804f2272027a014c03d065a00a41db80011c9600ac003800d076e364c05082bd0a6600dc0948e2107f6038c2ed910d00c500a61db8e49000e0034014403d9c92002400d832b03e6131c83f8763000615da019c40300cd00260508009000d006e6b3800503e600cc5c480bf1a0e0e3418e8e5f1b0a006c5b283cd0176014c59b816b16d900ce6b3800503e6022c05c8b83071a0c7472f8d8500362d941e680bb00a600cc7df8019170a45cc0a2401b886610dc7268fbf00a500160028d67171a345406082cf01be3424219843718620e3418e8d851c9a345c05d8001003600cc07f8d0d00320fb463040059a2200145c6808d1a290016688803d0152345421d86c3000a0f34684400586920012060c351000902fe1a98004817b0d5400240b9869e001204bc3a7000902361ab800481170d6c002408789460012017c533005d01060438040809744e424940238096008a03ec0010115010603e843e80270104009808d012e3ca41224041811a0cb4195840d012d004e04680971e5e103c8d8817d1c9a15bc009832d0c8d004e0208007012e004c050808d06821714202839f0e060fca020c067080601d2009c0130806010205bc25704aa00d205ac07b02f601fa057c3a10009023e1f2808e80ab0ffc03d4007800e0152055c0070211029e0038b7c80ef001c03b40a5800e18a2051c00702e1009600380248143001c0c4409f800e0c0204dc007098502660039114812f001c0644095800e0f12048c0070f99023e0039090811b001c83a4089800e1bca040c007139101fe00388ec80f7001c4b44079800e298203ac00715c901a60038ad280cf001c4414065800e24ea02fc007124d016e003891080af001c481404d800e2452023c0070d7d01160038b2e8083001c574403f800e291201dc007143500de0038a40806b001c4d14031800e1cd2016c007132900a600389ee8027001c443400b800e226a004c4990009001e003827b00260024000802d001602740c7816704ca3d92004c0070062002c04e8029001200dc387826280270024009800720cd004e02680450c9e17740ba800700021f92005c007006200240058037065a00fa005c0450c9e177401680070002002413d8175002639942a0800b1c3a2092009c0450c9e1774003800100263a1c0c08ed68027001c009800108f1002e00980450c9a353c0038001001600ea009c057000f001c01b80490a8617b401a832f1f4e1da407d8012806b001c68e8036802700240188007006e011432a857f076a00140098041006a27f445e8d4b146d010601b80450caa15fc1da800500620004004805f112e352c4a34035800e01a401b4013800e00dc022864f0bba000400489631c42285a003c017000d004619d886c800f0cb40038011065a001c0098035065a002400380408027002407e400780da0024000832d008e001c49a805f012600240008897045202dc03380131241001e19680310012011c2a2805b000e3cbc608886d064e031c22d83c100ca0a5c171899f19fe0dec615406580120ed402284e90c9e)) (q (ReplayFast.packedGroup 5 0x42000c00f007a0014001800b0002177a002c001001e002c009800d000a008c04a40058006003c039801d001e0a5c001800d0026001c0058015000a00d200ac09700ba026465e400d802a1d040064015803a003c14b80030002004c1cf800700160b8c65d8015009201dc00b856f105e11046f48d830501005e05a80af00b20bdc02b40138026003c005801d002e1ebc1df90e50036003403791510f92006200dc013002e002c87287af003a0ba400782971a01005e009800f001600740118036802b000c0058d688027003c001800700160074688829700e2008c69d8d6900ba012401a40118006002c19740038016003c00e85770022467c04e800300fa05440518c8f191a007c05e80128023003406380cb001e15dc005801d065611a400a8017005e006c65f8010802f005c688829705fa2f44675401783e633aa00ac00f001600741cf8095050a0a5c1718005017a33fa009c29702a2028c645400b865a0054005400d801e004a005c00f002600ac3a080c7064e003c00380a1088a005c0008029004200ac00e829705c634040068cfd005a00c4005824d1bf60ddc5f8400b85c60284013800b02c200941b081c6801700040dc8cbb039206440b480771c8200e414d800a805b01b4015c017001e0cb400380150142000401580ab068600b200ac01d1dfd003e007853b003a00547198e44802b412400b8001001e14ec777801d1afa39147248eff0ab2156c19c833d0c4200541b08033018e21b40b7816b038635cc7a140339dde0074000853b1c8a0d8400780170c423bfc72490491b2a471c0a88033010a3c04120403382a2070c1498240801f003c196853b003a121a007c53b1dde00740ab8e5908960bec2ac855b0ad611ac0418015001d0076725801d018e004a00ec01d23de12ba00ec0011c960072014c1f3008e41e4044401d8026031c00e8033064e00a440d40338a8604ac019403580ae2dd402c4033803a150c71985df07b2050c14e8b6c806301ec01d8069183a01e200cc08f003100a600381f3006202445b380888047008c014901c805b010c01640299dde0004014840500820adc0098d8b1bbe012c0718033005a017c7138064806700cc09485db007e3f6c01a404180523bbc35d8012806702dc13740299dde00a402082390492004c0258b99024e00cc1754029805234f2020c04503660c1c35a804104923bbc2b9843d024e012c0094041847215cc3c18041091a0e6431e4045808a08e4124824b0ae6013419684c71aba0c148f28440809b3bd427684c70e15011677780a1047e092c10f800100a200ae00380a1014e013c0154043809a010c0224051800e) (ReplayFast.packedGroup 0 0x1800b001e0004004801d05f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25417 : (runProg 6 (evenMask 217) (s25417,get4 s25417 0) p25417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h64 h76 h84 h93 h102 h106 h107 h108 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u98 := (R (R (R (R u106 (R Z2183 u105 105) 106) u108 108) u110 110) u122 122)
  have u74 := (R (R (R (R u106 (R Z2185 u105 105) 106) u108 108) u110 110) u122 122)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z440 74)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s25417 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4947,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),(R Z5519 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7020 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3619⟩,⟨⟨(R u71 Z328 71),(R Z5050 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1336 u122 122),Z5644,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2655,(R Z7442 u116 116),Z2655,Z2655⟩,Z4092⟩,⟨⟨Z680,Z5295,Z680,Z680⟩,⟨Z1641,(R Z5831 u127 127),Z1641,Z1641⟩,⟨Z2907,(R (R (R Z7739 u28 28) u31 31) u116 116),Z2907,Z2907⟩,Z4340⟩,⟨⟨(R u84 Z892 84),(R Z5402 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1987 7),(R (R Z6839 u28 28) u31 31),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3339,(R Z4534 u102 102)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4971 u93 93),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1184,(R Z5560 u93 93),Z1184,Z1184⟩,⟨(R u46 Z2455 46),Z7232,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3753⟩,⟨⟨(R u71 Z361 71),Z5209,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z5686 u127 127),Z1385,Z1385⟩,⟨Z2677,(R (R Z7484 u108 108) u116 116),Z2677,Z2677⟩,(R Z4199 u93 93)⟩,⟨⟨(R u71 Z740 71),Z5321,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5856 u127 127),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7788 u31 31),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R u84 Z947 84),(R Z5428 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2041,(R Z6874 u108 108),Z2041,Z2041⟩,Z3422,Z4649⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4991 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1220 84),(R Z5584 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7283 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3827⟩,⟨⟨(R u65 Z424 65),(R Z5232 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1438 84),(R Z5725 u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7534 u31 31),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4251 u127 127)⟩,⟨⟨Z788,(R Z5341 u102 102),Z788,Z788⟩,⟨(R u107 Z1802 107),(R Z6754 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z3059 121),(R (R Z7851 u108 108) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4440⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5457 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2078 u102 102),(R Z6928 u108 108),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3506,Z4676⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u102 102),Z5030,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨(R u121 Z1270 121),(R Z5606 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7360 u28 28) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u12 Z564 12),(R Z5257 u127 127),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1600 u93 93),(R Z5745 u102 102),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u117 Z2854 117),(R Z7604 u31 31),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4291⟩,⟨⟨(R u65 Z840 65),(R Z5366 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1848 98),Z6795,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z3232 u61 61) u64 64),Z4488⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5493 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u12 Z2261 12),(R Z6972 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3568,(R Z4727 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4952 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1148 7),(R Z5526 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2409,(R Z7036 u116 116),Z2409,Z2409⟩,Z3645⟩,⟨⟨(R u71 Z332 71),Z5193,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5652 u127 127),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2660 u116 116),(R Z7447 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4100⟩,⟨⟨Z692,Z5301,Z692,Z692⟩,⟨Z1650,Z5838,Z1650,Z1650⟩,⟨Z2914,(R (R Z7752 u28 28) u116 116),Z2914,Z2914⟩,Z4344⟩,⟨⟨(R u84 Z901 84),(R Z5407 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357,(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4976 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1197,(R (R Z5565 u93 93) u127 127),Z1197,Z1197⟩,⟨Z2461,(R Z7246 u116 116),Z2461,Z2461⟩,Z3775⟩,⟨⟨(R u71 Z365 71),Z5215,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1390,Z5691,Z1390,Z1390⟩,⟨(R Z2689 u20 20),(R Z7502 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4210 u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z5326 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1741 98),Z5866,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z7793 u31 31) u108 108),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,(R Z4395 u93 93)⟩,⟨⟨Z958,Z5436,Z958,Z958⟩,⟨Z2052,(R Z6880 u108 108),Z2052,Z2052⟩,Z3443,Z4656⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4997,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1225 84),Z5590,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2516 57),(R Z7298 u31 31),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3837⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z5236 u102 102),(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5730 u102 102),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7577,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,Z4263⟩,⟨⟨Z800,Z5347,Z800,Z800⟩,⟨Z1823,Z6759,Z1823,Z1823⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4450⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z5462 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2082 u102 102),(R Z6936 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3524,Z4686⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5035 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1282 u93 93),Z5627,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u98 Z2605 98),Z7389,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3884⟩,⟨⟨Z629,(R Z5263 u102 102),Z629,Z629⟩,⟨(R Z1604 u127 127),(R (R Z5752 u102 102) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u117 Z2863 117),(R Z7641 u116 116),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4302⟩,⟨⟨(R u65 Z849 65),(R Z5371 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6804 u116 116),Z1871,Z1871⟩,(R u126 Z3301 126),Z4502⟩,⟨⟨Z1107,Z5500,Z1107,Z1107⟩,⟨(R u46 Z2302 46),(R Z6982 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3575,(R Z4926 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4959,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1165 71),(R (R Z5531 u93 93) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2429,Z7204,Z2429,Z2429⟩,Z3658⟩,⟨⟨(R u7 Z336 7),(R Z5197 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5658 u102 102),Z1369,Z1369⟩,⟨(R Z2664 u116 116),(R Z7456 u31 31),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4112⟩,⟨⟨(R u7 Z710 7),Z5310,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,Z5844,Z1654,Z1654⟩,⟨(R Z2926 u116 116),(R (R Z7761 u28 28) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4358⟩,⟨⟨Z917,Z5415,Z917,Z917⟩,⟨(R u71 Z2013 71),(R Z6853 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375,Z4627⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4980 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u20 20),(R Z5570 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2488,(R (R Z7255 u28 28) u116 116),Z2488,Z2488⟩,Z3783⟩,⟨⟨(R u71 Z369 71),(R Z5221 u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1421,Z5696,Z1421,Z1421⟩,⟨(R u117 Z2755 117),(R Z7512 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4224⟩,⟨⟨Z758,(R Z5332 u93 93),Z758,Z758⟩,⟨Z1765,Z6717,Z1765,Z1765⟩,⟨(R u57 Z3022 57),(R Z7827 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u84 Z999 84),(R Z5443 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2061,Z6906,Z2061,Z2061⟩,Z3454,Z4665⟩⟩,⟨⟨⟨Z247,(R Z5004 u102 102),Z247,Z247⟩,⟨Z1232,Z5595,Z1232,Z1232⟩,⟨(R u121 Z2542 121),Z7309,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3860⟩,⟨⟨(R u12 Z499 12),Z5244,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 Z1541 126),(R Z5735 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2825,(R Z7591 u28 28),Z2825,Z2825⟩,(R Z4270 u102 102)⟩,⟨⟨(R Z807 u76 76),Z5355,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1827,(R Z6769 u28 28),Z1827,Z1827⟩,(R (R Z3119 u116 116) u122 122),Z4463⟩,⟨⟨(R u117 Z1056 117),Z5483,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z2235 107),Z6953,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3530,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5040,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5633,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2619,(R Z7413 u28 28),Z2619,Z2619⟩,Z4059⟩,⟨⟨(R Z649 u93 93),Z5285,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5821,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2884,(R (R Z7701 u31 31) u108 108),Z2884,Z2884⟩,Z4307⟩,⟨⟨(R u65 Z856 65),Z5392,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 Z1914 117),(R Z6820 u31 31),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3305 126),(R Z4510 u127 127)⟩,⟨⟨Z1114,(R Z5507 u127 127),Z1114,Z1114⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z6992 u28 28) u31 31),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3593,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4965 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1172 71),(R (R Z5539 u93 93) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2438 107),Z7220,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3690⟩,⟨⟨(R u7 Z341 7),Z5203,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,Z5680,Z1375,Z1375⟩,⟨Z2669,(R Z7470 u108 108),Z2669,Z2669⟩,(R Z4120 u127 127)⟩,⟨⟨(R u7 Z723 7),Z5315,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1658,(R Z5851 u127 127),Z1658,Z1658⟩,⟨(R Z2930 u116 116),(R (R Z7778 u31 31) u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R Z4367 u127 127)⟩,⟨⟨(R Z941 u20 20),(R (R Z5420 u93 93) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u71 Z2021 71),(R Z6865 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385,Z4640⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4986,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1213 84),(R Z5575 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7264 u31 31),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3823⟩,⟨⟨(R u1 Z398 1),(R Z5227 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1427,(R Z5701 u127 127),Z1427,Z1427⟩,⟨(R u117 Z2764 117),(R Z7520 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4243⟩,⟨⟨(R u12 Z775 12),(R Z5337 u93 93),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u107 Z1793 107),Z6750,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z3046 121),(R Z7839 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4422⟩,⟨⟨(R u84 Z1007 84),Z5451,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2074,Z6921,Z2074,Z2074⟩,Z3500,(R Z4670 u127 127)⟩⟩,⟨⟨⟨Z270,(R Z5009 u102 102),Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5601 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7338,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3864⟩,⟨⟨(R Z540 u76 76),Z5251,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R Z5740 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2842,(R (R Z7595 u28 28) u116 116),Z2842,Z2842⟩,Z4285⟩,⟨⟨Z811,Z5360,Z811,Z811⟩,⟨Z1837,Z6786,Z1837,Z1837⟩,(R u126 Z3201 126),(R Z4472 u102 102)⟩,⟨⟨Z1077,Z5488,Z1077,Z1077⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z6964,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3550,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5045,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u74 Z1322 74),Z5638,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2634,(R Z7432 u116 116),Z2634,Z2634⟩,Z4075⟩,⟨⟨(R u46 Z656 46),Z5290,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1637,Z5826,Z1637,Z1637⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7728 u108 108) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4314 u93 93)⟩,⟨⟨Z873,Z5397,Z873,Z873⟩,⟨(R (R Z1947 u34 34) u54 54),(R Z6830 u31 31),(R (R Z1947 u34 34) u54 54),(R (R Z1947 u34 34) u54 54)⟩,Z3326,(R Z4528 u102 102)⟩,⟨⟨Z1126,(R Z5513 u93 93),Z1126,Z1126⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7004 u31 31),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3614,(R Z4941 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4949,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),(R (R Z5521 u93 93) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7021,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3620⟩,⟨⟨(R u71 Z329 71),Z5054,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,Z5645,Z1341,Z1341⟩,⟨Z2656,Z7443,Z2656,Z2656⟩,Z4095⟩,⟨⟨(R u74 Z683 74),Z5296,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1644,Z5835,Z1644,Z1644⟩,⟨Z2908,(R (R Z7740 u28 28) u31 31),Z2908,Z2908⟩,Z4341⟩,⟨⟨(R u84 Z894 84),Z5403,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1990 7),(R Z6841 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4972 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1186,(R Z5561 u93 93),Z1186,Z1186⟩,⟨(R u46 Z2456 46),(R Z7236 u116 116),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3754⟩,⟨⟨(R u71 Z362 71),Z5210,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,⟨Z2678,(R Z7486 u116 116),Z2678,Z2678⟩,Z4203⟩,⟨⟨(R u71 Z742 71),Z5322,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5860,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2955 121),(R (R Z7789 u31 31) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4380 u93 93) u102 102)⟩,⟨⟨(R u84 Z948 84),(R Z5429 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2042,(R Z6876 u116 116),Z2042,Z2042⟩,Z3424,Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4994,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1221 84),(R (R Z5585 u93 93) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2507,(R (R Z7288 u108 108) u116 116),Z2507,Z2507⟩,Z3828⟩,⟨⟨(R u65 Z427 65),(R Z5233 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1443 u76 76),(R Z5726 u102 102),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7537 u31 31) u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4254⟩,⟨⟨Z794,Z5344,Z794,Z794⟩,⟨(R u107 Z1805 107),(R Z6755 u31 31),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 (R u107 Z3060 107) 121),Z4442⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5458 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z2079 u102 102),Z6929,(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3517,Z4681⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z5031,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u121 Z1271 121),(R (R Z5607 u102 102) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7364 u31 31),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3881⟩,⟨⟨Z599,(R Z5260 u102 102),Z599,Z599⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5746 u102 102) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u117 Z2855 117),(R (R Z7628 u108 108) u116 116),(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4292⟩,⟨⟨(R u65 Z843 65),(R Z5367 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z6800,Z1851,Z1851⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),Z4490⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5496,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u12 Z2262 12),(R Z6973 u31 31),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3570,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4954,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1158 71),(R Z5527 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2411,(R Z7192 u28 28),Z2411,Z2411⟩,Z3649⟩,⟨⟨(R u71 Z333 71),(R Z5194 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5655 u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2661 u116 116),(R Z7448 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4103⟩,⟨⟨(R Z702 u110 110),(R Z5302 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1651,Z5840,Z1651,Z1651⟩,⟨Z2920,(R Z7753 u28 28),Z2920,Z2920⟩,Z4346⟩,⟨⟨(R u84 Z903 84),Z5409,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2007 71),(R Z6845 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359,(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4977 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1198,(R Z5566 u93 93),Z1198,Z1198⟩,⟨Z2463,(R (R Z7248 u28 28) u31 31),Z2463,Z2463⟩,Z3776⟩,⟨⟨(R u71 Z366 71),Z5217,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1391,(R Z5692 u127 127),Z1391,Z1391⟩,⟨(R u117 Z2746 117),(R Z7503 u31 31),(R u117 Z2746 117),(R u117 Z2746 117)⟩,(R Z4211 u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z5327 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R Z5867 u127 127),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨Z3018,(R (R Z7796 u31 31) u116 116),Z3018,Z3018⟩,(R Z4396 u93 93)⟩,⟨⟨Z969,Z5437,Z969,Z969⟩,⟨Z2053,(R Z6881 u116 116),Z2053,Z2053⟩,Z3446,Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4999,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1226 84),Z5591,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2535 121),Z7302,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3854⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z5239,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5731 u102 102) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2809 126),(R Z7578 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4264⟩,⟨⟨Z804,Z5349,Z804,Z804⟩,⟨Z1824,(R Z6760 u108 108),Z1824,Z1824⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4458⟩,⟨⟨Z1023,(R (R Z5463 u102 102) u127 127),Z1023,Z1023⟩,⟨(R u107 Z2232 107),(R Z6937 u31 31),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3525,Z4687⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5036,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1288,Z5629,Z1288,Z1288⟩,⟨(R (R Z2608 u116 116) u122 122),Z7396,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3886⟩,⟨⟨Z632,(R Z5265 u102 102),Z632,Z632⟩,⟨(R (R Z1605 u93 93) u127 127),Z5817,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u117 Z2864 117),(R Z7655 u31 31),(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4303⟩,⟨⟨(R u65 Z851 65),(R (R Z5372 u102 102) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,(R Z6808 u28 28),Z1893,Z1893⟩,(R u126 Z3302 126),Z4504⟩,⟨⟨Z1108,Z5501,Z1108,Z1108⟩,⟨(R u46 Z2304 46),(R Z6983 u31 31),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3579,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4960,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R (R Z5534 u93 93) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2431,(R Z7213 u116 116),Z2431,Z2431⟩,Z3663⟩,⟨⟨(R u7 Z337 7),Z5200,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1370,(R Z5660 u102 102),Z1370,Z1370⟩,⟨Z2665,(R (R Z7457 u31 31) u108 108),Z2665,Z2665⟩,Z4115⟩,⟨⟨(R u7 Z714 7),(R Z5311 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1655,Z5845,Z1655,Z1655⟩,⟨(R Z2927 u116 116),(R (R Z7763 u28 28) u108 108),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4359⟩,⟨⟨Z932,(R Z5416 u127 127),Z932,Z932⟩,⟨(R u71 Z2016 71),(R (R Z6854 u31 31) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380,Z4628⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4983,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1207 u20 20),(R (R Z5571 u93 93) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2489,(R Z7258 u31 31),Z2489,Z2489⟩,Z3789⟩,⟨⟨(R u71 Z370 71),(R Z5222 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1422 84),(R Z5697 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u117 Z2757 117),(R Z7513 u31 31),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4227⟩,⟨⟨(R u12 Z770 12),(R Z5333 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1787 u43 43),Z6719,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z3029 57),(R (R Z7828 u108 108) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u84 Z1001 84),Z5447,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2062,Z6918,Z2062,Z2062⟩,Z3469,Z4666⟩⟩,⟨⟨⟨Z267,(R Z5005 u102 102),Z267,Z267⟩,⟨Z1235,Z5596,Z1235,Z1235⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7322 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3861⟩,⟨⟨(R Z519 u43 43),Z5245,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u126 Z1542 126),(R Z5736 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2830,(R Z7592 u28 28),Z2830,Z2830⟩,(R Z4271 u102 102)⟩,⟨⟨Z808,Z5356,Z808,Z808⟩,⟨Z1828,Z6774,Z1828,Z1828⟩,(R (R Z3120 u108 108) u122 122),(R Z4466 u127 127)⟩,⟨⟨(R u117 Z1062 117),Z5485,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z6957 u116 116),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3531,Z4698⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z5041 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5635,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2620,(R Z7419 u108 108),Z2620,Z2620⟩,(R Z4067 u93 93)⟩,⟨⟨(R Z651 u93 93),Z5286,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5822 u127 127),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2885,(R (R Z7703 u31 31) u116 116),Z2885,Z2885⟩,Z4308⟩,⟨⟨Z859,Z5394,Z859,Z859⟩,⟨(R Z1919 u102 102),Z6823,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u126 Z3306 126),(R Z4523 u102 102)⟩,⟨⟨Z1123,(R Z5508 u127 127),Z1123,Z1123⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R Z6997 u28 28) u108 108),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3594,(R Z4938 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4966 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1174 71),(R (R Z5540 u93 93) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2440 107),(R Z7223 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3691⟩,⟨⟨(R u7 Z342 7),Z5206,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,Z5681,Z1379,Z1379⟩,⟨Z2671,(R Z7472 u116 116),Z2671,Z2671⟩,Z4189⟩,⟨⟨(R u71 Z733 71),(R Z5316 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5852 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),(R (R Z7780 u31 31) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4371 u93 93)⟩,⟨⟨Z943,(R Z5423 u93 93),Z943,Z943⟩,⟨(R u71 Z2022 71),Z6866,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386,Z4644⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4988,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1215 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7274 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3824⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5228 u93 93),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1429 84),Z5705,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7522 u28 28) u31 31),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4246⟩,⟨⟨(R u12 Z777 12),(R Z5338 u93 93),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1794,Z6751,Z1794,Z1794⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7844 u108 108) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4426 u102 102)⟩,⟨⟨(R u84 Z1010 84),Z5452,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2075,(R Z6922 u28 28),Z2075,Z2075⟩,Z3501,(R Z4671 u127 127)⟩⟩,⟨⟨⟨Z287,(R Z5010 u102 102),Z287,Z287⟩,⟨(R u57 Z1253 57),(R Z5602 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7339 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3866⟩,⟨⟨(R u12 Z551 12),Z5253,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1547 u93 93),(R Z5741 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2843,(R Z7596 u28 28),Z2843,Z2843⟩,Z4286⟩,⟨⟨(R u1 Z814 1),Z5361,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1838,(R Z6789 u108 108),Z1838,Z1838⟩,(R u126 Z3203 126),Z4484⟩,⟨⟨Z1079,Z5489,Z1079,Z1079⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6965,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3563,Z4722⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5046 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u74 Z1326 74),Z5640,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2635,(R Z7435 u31 31),Z2635,Z2635⟩,(R Z4079 u102 102)⟩,⟨⟨(R u46 Z667 46),(R Z5291 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1638,(R Z5827 u127 127),Z1638,Z1638⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7734 u28 28) u31 31),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R Z4315 u93 93)⟩,⟨⟨Z882,Z5398,Z882,Z882⟩,⟨(R u7 Z1981 7),Z6832,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328,(R Z4530 u102 102)⟩,⟨⟨Z1127,(R Z5514 u93 93),Z1127,Z1127⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z7005 u31 31) u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3615,Z4944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4950,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),(R Z5524 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2401,(R Z7025 u116 116),Z2401,Z2401⟩,Z3642⟩,⟨⟨(R u71 Z330 71),(R Z5055 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1355,(R Z5646 u127 127),Z1355,Z1355⟩,⟨Z2658,(R (R Z7444 u28 28) u31 31),Z2658,Z2658⟩,Z4096⟩,⟨⟨(R u74 Z689 74),(R Z5297 u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1646,(R Z5836 u127 127),Z1646,Z1646⟩,⟨Z2912,(R Z7749 u28 28),Z2912,Z2912⟩,Z4342⟩,⟨⟨Z897,Z5405,Z897,Z897⟩,⟨(R u7 Z1992 7),(R Z6842 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351,(R Z4544 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4973 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1191,(R Z5563 u93 93),Z1191,Z1191⟩,⟨(R u46 Z2458 46),Z7242,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3756⟩,⟨⟨(R u71 Z363 71),(R Z5211 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1388,Z5688,Z1388,Z1388⟩,⟨Z2680,(R Z7488 u116 116),Z2680,Z2680⟩,Z4205⟩,⟨⟨(R u71 Z745 71),Z5324,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5861 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2957 121),(R (R Z7791 u31 31) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u84 Z950 84),Z5431,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2044,(R Z6878 u108 108),Z2044,Z2044⟩,Z3427,Z4652⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4995,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,(R (R Z5586 u93 93) u127 127),Z1222,Z1222⟩,⟨(R u57 Z2509 57),(R Z7292 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3829⟩,⟨⟨(R u74 Z472 74),(R (R Z5234 u93 93) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5727 u102 102),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7562 u108 108) u116 116),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,Z4255⟩,⟨⟨Z798,Z5345,Z798,Z798⟩,⟨Z1814,Z6757,Z1814,Z1814⟩,Z3071,Z4443⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z5459 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2080 u102 102),(R Z6930 u116 116),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3519,Z4682⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5033,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),Z5625,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R Z7366 u31 31) u108 108),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3882⟩,⟨⟨Z609,(R Z5261 u102 102),Z609,Z609⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5750 u102 102),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2857,(R Z7633 u28 28),Z2857,Z2857⟩,Z4294⟩,⟨⟨(R u65 Z845 65),(R Z5368 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1857 98),Z6801,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64),Z4492⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5497,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,Z3572,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4955 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1161 71),(R Z5529 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2423 u43 43),(R Z7193 u31 31),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3651⟩,⟨⟨Z334,Z5195,Z334,Z334⟩,⟨(R Z1365 u28 28),(R Z5656 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2662 u116 116),(R (R Z7449 u28 28) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4104⟩,⟨⟨Z705,Z5305,Z705,Z705⟩,⟨Z1652,Z5841,Z1652,Z1652⟩,⟨Z2924,(R (R Z7757 u28 28) u116 116),Z2924,Z2924⟩,Z4347⟩,⟨⟨(R u84 Z905 84),Z5410,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2010 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372,(R (R Z4551 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4978 u93 93) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,(R Z5567 u93 93),Z1202,Z1202⟩,⟨(R u46 Z2467 46),(R Z7252 u28 28),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3778⟩,⟨⟨(R u71 Z367 71),Z5219,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1392,Z5693,Z1392,Z1392⟩,⟨(R u117 Z2748 117),Z7506,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4212 u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z5328 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z5868 u127 127),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u57 Z3019 57),(R Z7823 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4399 u93 93)⟩,⟨⟨(R u84 Z997 84),Z5438,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z2054,Z6903,Z2054,Z2054⟩,Z3447,Z4663⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5000,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1227 84),Z5592,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7303 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3858⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u76 76),Z5240,(R (R u74 (R Z487 u66 66) 74) u76 76),(R (R u74 (R Z487 u66 66) 74) u76 76)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5732 u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u126 Z2813 126),(R (R Z7588 u28 28) u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4266⟩,⟨⟨(R Z805 u76 76),(R Z5351 u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1825,(R Z6762 u116 116),Z1825,Z1825⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z4459⟩,⟨⟨(R Z1046 u53 53),Z5481,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z2233 107),(R Z6949 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3527,Z4688⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5037,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5630,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2613,(R Z7402 u31 31),Z2613,Z2613⟩,Z4055⟩,⟨⟨(R Z646 u93 93),(R Z5266 u102 102),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1606,Z5818,Z1606,Z1606⟩,⟨(R Z2876 u127 127),(R (R Z7658 u31 31) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4304⟩,⟨⟨(R u65 Z853 65),Z5390,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1897 u53 53),(R Z6814 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u126 Z3303 126),Z4506⟩,⟨⟨Z1109,(R Z5502 u127 127),Z1109,Z1109⟩,⟨Z2310,Z6987,Z2310,Z2310⟩,Z3589,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4963,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R (R Z5535 u93 93) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2432 107),(R Z7217 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3672⟩,⟨⟨(R u7 Z339 7),Z5201,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1372,(R Z5661 u102 102),Z1372,Z1372⟩,⟨Z2667,(R Z7458 u31 31),Z2667,Z2667⟩,Z4116⟩,⟨⟨(R u7 Z716 7),(R Z5312 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1656,(R Z5846 u127 127),Z1656,Z1656⟩,⟨Z2928,(R (R (R Z7764 u28 28) u108 108) u116 116),Z2928,Z2928⟩,Z4362⟩,⟨⟨(R Z938 u20 20),(R Z5417 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6855 u31 31),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382,Z4637⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4984,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1209 84),(R Z5572 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2490,(R (R Z7261 u31 31) u108 108),Z2490,Z2490⟩,Z3795⟩,⟨⟨Z386,(R Z5223 u93 93),Z386,Z386⟩,⟨Z1424,Z5699,Z1424,Z1424⟩,⟨(R u117 Z2758 117),Z7516,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4228⟩,⟨⟨(R u12 Z771 12),(R Z5334 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1788,Z6720,Z1788,Z1788⟩,⟨(R u57 Z3031 57),(R Z7830 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4416 u93 93)⟩,⟨⟨(R u84 Z1002 84),Z5448,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2064,Z6919,Z2064,Z2064⟩,Z3489,Z4667⟩⟩,⟨⟨⟨Z268,(R Z5006 u102 102),Z268,Z268⟩,⟨(R u57 Z1239 57),(R Z5597 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2547 121),(R Z7333 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩,⟨⟨(R u107 Z535 107),(R Z5247 u102 102),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u126 Z1544 126),(R (R Z5737 u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2833,(R (R Z7593 u28 28) u108 108),Z2833,Z2833⟩,(R Z4272 u102 102)⟩,⟨⟨(R Z809 u76 76),Z5357,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1835,(R Z6783 u28 28),Z1835,Z1835⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z4467 u127 127)⟩,⟨⟨(R Z1070 u93 93),Z5486,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),Z6959,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3545,Z4702⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5042,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u74 Z1317 74),Z5636,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2623,(R Z7425 u31 31),Z2623,Z2623⟩,(R Z4068 u93 93)⟩,⟨⟨Z652,Z5287,Z652,Z652⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5823,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2888,Z7718,Z2888,Z2888⟩,(R Z4310 u127 127)⟩,⟨⟨Z864,Z5395,Z864,Z864⟩,⟨Z1928,(R Z6825 u108 108),Z1928,Z1928⟩,(R Z3315 u127 127),(R Z4524 u102 102)⟩,⟨⟨Z1124,(R Z5509 u93 93),Z1124,Z1124⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3596,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4967 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1175 71),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2451 u127 127),(R Z7225 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3696⟩,⟨⟨(R u7 Z343 7),(R Z5207 u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,Z5684,Z1381,Z1381⟩,⟨Z2672,(R Z7481 u116 116),Z2672,Z2672⟩,Z4191⟩,⟨⟨(R u71 Z736 71),Z5319,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5854,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u57 Z2941 57),(R Z7781 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4374 u93 93)⟩,⟨⟨(R u84 Z944 84),(R Z5424 u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2023 71),(R Z6867 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4989,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1217,(R Z5578 u93 93),Z1217,Z1217⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7276 u116 116),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3825⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5229 u93 93),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1431 84),(R Z5706 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7527 u28 28) u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4247⟩,⟨⟨Z782,(R (R Z5339 u93 93) u127 127),Z782,Z782⟩,⟨(R u107 Z1796 107),Z6752,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z3048 121),(R Z7846 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4427 u102 102)⟩,⟨⟨(R u84 Z1013 84),(R Z5453 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2076,(R Z6923 u31 31),Z2076,Z2076⟩,Z3503,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z5011 u102 102) u127 127),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u57 Z1254 57),(R Z5603 u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2560,Z7340,Z2560,Z2560⟩,Z3868⟩,⟨⟨(R u12 Z553 12),Z5255,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1584,(R (R Z5742 u102 102) u127 127),Z1584,Z1584⟩,⟨(R Z2848 u53 53),(R Z7598 u31 31),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4287⟩,⟨⟨(R u1 Z817 1),(R Z5362 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u34 34),(R Z6791 u116 116),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u126 Z3208 126),Z4485⟩,⟨⟨Z1082,Z5491,Z1082,Z1082⟩,⟨Z2259,(R Z6969 u116 116),Z2259,Z2259⟩,Z3564,Z4723⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5048,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u74 Z1328 74),Z5641,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2637,Z7438,Z2637,Z2637⟩,(R Z4080 u102 102)⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z5292,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1639,Z5829,Z1639,Z1639⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7736 u28 28) u31 31),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4319⟩,⟨⟨(R Z885 u20 20),Z5400,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6835 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3333,(R Z4531 u102 102)⟩,⟨⟨Z1128,(R Z5515 u93 93),Z1128,Z1128⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7006 u31 31),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3616,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4951 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1145 7),(R Z5525 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2404,(R (R Z7032 u108 108) u116 116),Z2404,Z2404⟩,Z3644⟩,⟨⟨(R u71 Z331 71),(R Z5056 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5650,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2659,(R Z7446 u28 28),Z2659,Z2659⟩,Z4099⟩,⟨⟨(R u74 Z690 74),Z5300,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1649,(R Z5837 u127 127),Z1649,Z1649⟩,⟨Z2913,(R (R Z7750 u28 28) u108 108),Z2913,Z2913⟩,Z4343⟩,⟨⟨Z899,Z5406,Z899,Z899⟩,⟨(R u7 Z1996 7),(R Z6843 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353,(R Z4546 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4974 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R Z5564 u93 93),Z1196,Z1196⟩,⟨Z2459,(R Z7244 u108 108),Z2459,Z2459⟩,Z3763⟩,⟨⟨(R u71 Z364 71),Z5214,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,Z5690,Z1389,Z1389⟩,⟨Z2683,(R Z7491 u28 28),Z2683,Z2683⟩,Z4207⟩,⟨⟨(R u71 Z746 71),Z5325,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z5862 u127 127),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R u121 Z2962 121),(R (R (R Z7792 u31 31) u108 108) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4393 u93 93)⟩,⟨⟨(R u84 Z952 84),Z5435,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2047,(R (R Z6879 u108 108) u116 116),Z2047,Z2047⟩,Z3441,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4996,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z5587 u102 102),Z1223,Z1223⟩,⟨(R u57 Z2515 57),Z7295,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3830⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z5235,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5729 u102 102),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7568 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4259 u93 93)⟩,⟨⟨Z799,Z5346,Z799,Z799⟩,⟨Z1818,Z6758,Z1818,Z1818⟩,(R (R Z3092 u58 58) u64 64),Z4447⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5461 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2081,Z6931,Z2081,Z2081⟩,Z3522,Z4683⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5034,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u98 Z2596 98),(R Z7388 u108 108),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3883⟩,⟨⟨Z621,(R Z5262 u102 102),Z621,Z621⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5751 u102 102) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2858,(R Z7634 u31 31),Z2858,Z2858⟩,Z4295⟩,⟨⟨(R u65 Z847 65),(R Z5370 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6802 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64),Z4494⟩,⟨⟨Z1103,(R Z5498 u127 127),Z1103,Z1103⟩,⟨(R u46 Z2299 46),(R Z6980 u116 116),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3574,Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4958,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1163 71),(R Z5530 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2428 107),Z7203,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3656⟩,⟨⟨(R u7 Z335 7),Z5196,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5657 u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2663 u116 116),(R (R Z7451 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4111⟩,⟨⟨(R u7 Z707 7),(R Z5306 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1653,(R Z5842 u127 127),Z1653,Z1653⟩,⟨(R Z2925 u116 116),(R (R Z7759 u28 28) u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4348⟩,⟨⟨(R Z915 u66 66),(R Z5411 u127 127),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u71 Z2012 71),(R (R Z6852 u31 31) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373,Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5569 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2472,(R (R Z7253 u28 28) u108 108),Z2472,Z2472⟩,Z3780⟩,⟨⟨(R u71 Z368 71),Z5220,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1393,Z5695,Z1393,Z1393⟩,⟨(R u117 Z2751 117),(R Z7510 u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4221⟩,⟨⟨Z754,(R (R Z5329 u93 93) u102 102),Z754,Z754⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),(R Z5872 u127 127),(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,⟨(R u57 Z3020 57),(R Z7825 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u84 Z998 84),Z5441,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2055,Z6905,Z2055,Z2055⟩,Z3449,Z4664⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5001 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1228,Z5593,Z1228,Z1228⟩,⟨(R u121 Z2541 121),Z7308,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3859⟩,⟨⟨Z493,Z5242,Z493,Z493⟩,⟨(R u126 Z1539 126),(R Z5733 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2816 126),(R Z7590 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4267⟩,⟨⟨(R Z806 u76 76),(R Z5352 u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1826,Z6768,Z1826,Z1826⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),Z4462⟩,⟨⟨(R u117 Z1053 117),Z5482,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z2234 107),(R Z6950 u31 31),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3528,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z5039,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5632,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2617,(R Z7409 u116 116),Z2617,Z2617⟩,Z4057⟩,⟨⟨Z647,(R (R Z5267 u102 102) u127 127),Z647,Z647⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5820,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2878,(R Z7700 u31 31),Z2878,Z2878⟩,Z4306⟩,⟨⟨(R u65 Z854 65),Z5391,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1911 117),Z6818,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3304 126),Z4508⟩,⟨⟨Z1113,Z5506,Z1113,Z1113⟩,⟨Z2336,(R Z6990 u116 116),Z2336,Z2336⟩,Z3591,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4964,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R (R Z5536 u93 93) u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2434 107),(R Z7218 u31 31),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3689⟩,⟨⟨(R u7 Z340 7),Z5202,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1373,(R (R Z5662 u102 102) u127 127),Z1373,Z1373⟩,⟨Z2668,(R (R Z7459 u31 31) u116 116),Z2668,Z2668⟩,(R Z4119 u127 127)⟩,⟨⟨(R u7 Z720 7),Z5314,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1657,Z5850,Z1657,Z1657⟩,⟨(R Z2929 u116 116),(R (R Z7766 u28 28) u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4363⟩,⟨⟨(R Z940 u20 20),(R Z5419 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2019 71),Z6864,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384,Z4639⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4985,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1210,(R Z5574 u93 93),Z1210,Z1210⟩,⟨Z2500,(R (R Z7263 u31 31) u116 116),Z2500,Z2500⟩,Z3821⟩,⟨⟨Z387,(R (R Z5224 u93 93) u102 102),Z387,Z387⟩,⟨(R u84 Z1425 84),Z5700,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u117 Z2761 117),Z7517,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4234⟩,⟨⟨Z774,(R Z5335 u93 93),Z774,Z774⟩,⟨(R Z1791 u43 43),(R Z6727 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z3033 57),(R Z7833 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u84 Z1004 84),Z5449,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2073,Z6920,Z2073,Z2073⟩,Z3498,Z4668⟩⟩,⟨⟨⟨Z269,(R Z5007 u102 102),Z269,Z269⟩,⟨(R u57 Z1242 57),(R Z5600 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2548 121),(R Z7334 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3863⟩,⟨⟨(R u107 Z538 107),Z5250,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1545 126),(R Z5738 u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2834,(R Z7594 u28 28),Z2834,Z2834⟩,Z4284⟩,⟨⟨(R Z810 u76 76),Z5358,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1836,(R Z6784 u31 31),Z1836,Z1836⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z4470 u102 102)⟩,⟨⟨Z1076,(R Z5487 u127 127),Z1076,Z1076⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6961 u28 28),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3546,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5044,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u74 Z1320 74),(R Z5637 u127 127),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2632,Z7428,Z2632,Z2632⟩,Z4071⟩,⟨⟨Z654,Z5289,Z654,Z654⟩,⟨Z1633,Z5825,Z1633,Z1633⟩,⟨Z2897,(R Z7719 u108 108),Z2897,Z2897⟩,(R Z4311 u127 127)⟩,⟨⟨Z869,(R Z5396 u127 127),Z869,Z869⟩,⟨(R u46 Z1939 46),(R Z6827 u116 116),(R u46 Z1939 46),(R u46 Z1939 46)⟩,Z3318,(R Z4527 u102 102)⟩,⟨⟨Z1125,(R (R Z5510 u93 93) u102 102),Z1125,Z1125⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7003 u31 31),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3613,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4968 u93 93) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,(R Z5559 u93 93),Z1182,Z1182⟩,⟨Z2454,Z7227,Z2454,Z2454⟩,Z3752⟩,⟨⟨(R u7 Z344 7),(R Z5208 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z5685,Z1384,Z1384⟩,⟨Z2674,Z7482,Z2674,Z2674⟩,Z4195⟩,⟨⟨(R u71 Z739 71),Z5320,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5855,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u57 Z2946 57),(R (R Z7787 u31 31) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4375 u93 93)⟩,⟨⟨(R u84 Z945 84),(R Z5425 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2030,(R Z6870 u108 108),Z2030,Z2030⟩,Z3390,(R Z4648 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4990 u127 127),Z194,Z194⟩,⟨(R u84 Z1219 84),(R Z5579 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2504 u110 110),Z7277,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3826⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5230 u93 93),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1435 84),(R Z5707 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7533 u31 31),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4248⟩,⟨⟨Z787,Z5340,Z787,Z787⟩,⟨(R u107 Z1799 107),Z6753,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7849 u108 108) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4428 u102 102)⟩,⟨⟨(R u84 Z1017 84),(R Z5456 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2077 u102 102),Z6927,(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3505,Z4674⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),Z5029,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u121 Z1265 121),(R Z5605 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z7350,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u12 Z555 12),Z5256,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1585,(R Z5744 u102 102),Z1585,Z1585⟩,⟨(R u117 Z2852 117),(R (R Z7603 u31 31) u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4288⟩,⟨⟨(R u1 Z823 1),(R Z5365 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1845 98),Z6794,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z4486⟩,⟨⟨Z1088,Z5492,Z1088,Z1088⟩,⟨(R u12 Z2260 12),Z6970,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3566,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5049,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u74 Z1331 74),(R Z5642 u127 127),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2651,Z7439,Z2651,Z2651⟩,Z4091⟩,⟨⟨(R u74 Z679 74),Z5293,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1640,Z5830,Z1640,Z1640⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R (R Z7737 u28 28) u31 31) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4322⟩,⟨⟨(R u84 Z891 84),Z5401,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1986 7),(R Z6837 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3335,(R Z4532 u102 102)⟩,⟨⟨(R u7 Z1132 7),(R Z5516 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7016,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3617,Z4946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25417 ok25417)
