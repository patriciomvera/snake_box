import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s28484 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117656804573208) (lf 7969714100451206758426) (lf 90117)) (node (lf 12282355879) (lf 98961684070424) (lf 12282355879) (lf 12282355879)) (node (lf 110514274869385) (lf 8855337975369133785142) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177901) (lf 134702523777060) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269899) (lf 98965106671668) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 810733700471226396) (lf 7449468971) (lf 7449468971)) (node (lf 5704933443) (lf 1117019159478976570) (lf 5704933443) (lf 5704933443)) (node (lf 16577781975) (lf 12349145096) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801187861) (lf 126452897726522) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396180759832092710) (lf 9150395803058917769260) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 6107521051) (lf 9150593976835685220424) (lf 6107521051) (lf 6107521051)) (node (lf 3522841) (lf 6051198665889813790732) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293657) (lf 1035945568885194763) (lf 53330676293657) (lf 53330676293657)) (node (lf 7121298999747529801888) (lf 7379562419573154644020) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15772442787) (lf 9150621008329054142554) (lf 15772442787) (lf 15772442787)) (node (lf 3277151) (lf 828750302298767380) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204363) (lf 774704900767711243) (lf 7453250307880231714852) (lf 1204363)) (node (lf 96768164659336) (lf 131948912001048) (lf 96768164659336) (lf 96768164659336)) (node (lf 15772246211) (lf 8634058111277509328950) (lf 15772246211) (lf 15772246211)) (node (lf 16040943823) (lf 1103500667370799146) (lf 16040943823) (lf 16040943823))) (node (node (lf 385041) (lf 1008905281906409524) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 85767544586268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12544182333624451366932) (lf 1035933474257272896) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 140753864851644) (lf 7231844327605877866504) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1269787) (lf 1008911878976176192) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 8265042159511796252716) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 1117010363385823316) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 7231817308207136849932) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 1117012563684425818) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 981883680853753908) (lf 13624729795) (lf 13624729795)) (node (lf 7449927719) (lf 8855491123045232099428) (lf 7449927719) (lf 7449927719)) (node (lf 3441003) (lf 7969885233938512265236) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 981870489734168604) (lf 972878685991010346) (lf 4630814725)) (node (lf 1417261) (lf 119852807913496) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 105558753935418) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 1103500669249847366) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 100064886734902) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 9150485866255372320796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951430) (lf 8486529200181396406336) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018081) (lf 7453232278088559411208) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946329101) (lf 1026930675532202056) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 14967070935) (lf 1053968763756265556) (lf 14967070935) (lf 14967070935)) (node (lf 3391803) (lf 7969759128750899150860) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 1117018061242564708) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 8412724202890844700724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6913040457) (lf 1103492968507588616) (lf 6913040457) (lf 6913040457)) (node (lf 3424633) (lf 118758262374436) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122439) (lf 94561892663307) (lf 1122439) (lf 1122439)) (node (lf 103915728511117) (lf 1035951066443415576) (lf 103915728511117) (lf 103915728511117)) (node (lf 16174932169) (lf 136347495596090) (lf 16174932169) (lf 16174932169)) (node (lf 2007269) (lf 81372987424776) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 1080963973643681803) (lf 11879587985) (lf 11879587985)) (node (lf 1387137825643986964) (lf 8412724189696705167388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48933972287513) (lf 8043744296414825070664) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211529) (lf 972878683709308936) (lf 3211529) (lf 3211529))) (node (node (lf 6375612447) (lf 125351037141003) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 9150638997438796218412) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345441441) (lf 8855464093750886432854) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260743) (lf 118757188632596) (lf 3260743) (lf 3260743))) (node (node (lf 15369412773) (lf 900805692213133336) (lf 15369412773) (lf 15369412773)) (node (lf 8486466154191170060422) (lf 100061195747382) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630363545428901930) (lf 1103490770289606676) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 85771235328024) (lf 14497022040) (lf 85771235328024) (lf 85771235328024))))) (node (node (node (node (lf 548875) (lf 125353386082328) (lf 6494019610548032061466) (lf 548875)) (node (lf 11879637157) (lf 1053941275965161496) (lf 11879637157) (lf 11879637157)) (node (lf 14564270277) (lf 1026920777310175286) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 1103492970386636836) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 864790093830291508) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8486313007608072929308) (lf 11879702695) (lf 11879702695)) (node (lf 6107586579) (lf 7896107289032050409536) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161176) (lf 111059801817096) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 810733704834072708) (lf 131950455947322) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925158) (lf 8264961094718503436332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122060489244874) (lf 9150611991234194735176) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277089) (lf 7453151215494289850380) (lf 3277089) (lf 3277089))) (node (node (lf 123705863954589) (lf 1117010364661170262) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933327044768) (lf 8412580087702768582708) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6778560549) (lf 8634103170363527299168) (lf 6778560549) (lf 6778560549)) (node (lf 3440993) (lf 7453205263087864905748) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597587) (lf 810733704162213916) (lf 7969786163542802956324) (lf 1597587)) (node (lf 1400875) (lf 981890277923356696) (lf 1400875) (lf 1400875)) (node (lf 1663173) (lf 8486511180285328752694) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 1103492971191943216) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81605370723245044590002182) (lf 1035926879402246196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 8043645193033766928412) (lf 12953460911) (lf 12953460911)) (node (lf 65427317907527) (lf 8043744292016778559552) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577847487) (lf 6272631650169745866760) (lf 16577847487) (lf 16577847487))) (node (node (lf 120407060603027) (lf 1035933476740448320) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 9150485875051465343020) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1053962166686400596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309873) (lf 7010483400919983849484) (lf 3309873) (lf 3309873))) (node (node (lf 6644097059) (lf 1053965467167572064) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1053941275965423668) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 9150639029324633423974) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 90170691190816) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 1026906486276390940) (lf 8781541985277836836906) (lf 13221568645)) (node (lf 26941055082509) (lf 131948912214040) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695943) (lf 963880277192015930) (lf 1695943) (lf 1695943)) (node (lf 2023669) (lf 5460866824533992112136) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 100064618512438) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 1026906483659014172) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 8855473088855513284672) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248821441) (lf 828755799051681800) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186381) (lf 1117002667811340360) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575607) (lf 8855419034664868462636) (lf 12953575607) (lf 12953575607)) (node (lf 14967038159) (lf 1117021358502264916) (lf 14967038159) (lf 14967038159)) (node (lf 3277119) (lf 7453376395475658784780) (lf 3277119) (lf 3277119))) (node (node (lf 10773348923200854310916) (lf 1080990363735162982) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 9150593965840568942644) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121098341) (lf 1103475376589717516) (lf 8121098341) (lf 8121098341)) (node (lf 3539321) (lf 96768432144426) (lf 3539321) (lf 3539321)))) (node (node (node (lf 9739988966106397196292) (lf 94567060373548) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6936768500368374268044) (lf 1080989262411497496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1646737) (lf 1026940568519524410) (lf 1646737) (lf 1646737)) (node (lf 8121147479) (lf 6493920521460625080328) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 105557411708939) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 9150593952646429409308) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769369) (lf 8634040106774604464200) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 7305793433487435923464) (lf 3326217) (lf 3326217))) (node (node (lf 12819112095) (lf 128649974677515) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 8043600170231632674868) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 9150639020528540401750) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 6272586620770541846548) (lf 3195211) (lf 3195211))) (node (node (lf 125906229436549) (lf 1035913683047514136) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964805) (lf 7379562420672666271798) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 2007224) (lf 131407411765419) (lf 131407411765419)) (node (lf 98965375057944) (lf 108864805060676) (lf 98965375057944) (lf 98965375057944))))) (node (node (node (node (lf 1138821) (lf 128649974185995) (lf 828755800662294560) (lf 1138821)) (node (lf 11879637129) (lf 100061195714584) (lf 11879637129) (lf 11879637129)) (node (lf 972888033719779464) (lf 1116992771199762486) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194347) (lf 1103489671985922086) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293082253) (lf 98965106884660) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 819740899725983772) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 8486403099391829803072) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 5903651732698609958920) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 810733704834072708) (lf 136348770959418) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107989974220161190) (lf 1008900880973905964) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 999919527894007962) (lf 8855491107652069310536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 93467883945996) (lf 3211559) (lf 3211559))) (node (node (lf 123708011454621) (lf 1026940568519524363) (lf 123708011454621) (lf 123708011454621)) (node (lf 5033730115) (lf 7896107282434980642868) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820260036) (lf 8855473106447699329120) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424613) (lf 6494019607249497178132) (lf 3424613) (lf 3424613)))) (node (node (node (lf 872488965) (lf 85771235573788) (lf 891813892429758502) (lf 872488965)) (node (lf 129204361732267) (lf 963880277192015896) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624713357) (lf 8486529194683838267446) (lf 13624713357) (lf 13624713357)) (node (lf 16175194349) (lf 134703731900490) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433745) (lf 1053941278180196404) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 900805693018800156) (lf 11879686289) (lf 11879686289)) (node (lf 122610110881991) (lf 8486484164185122619456) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753998954686) (lf 8191093033839028895752) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 981870491076804746) (lf 109960223162440) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1414162721943142426) (lf 1026915279752036396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101321435) (lf 1035951066443415636) (lf 15101321435) (lf 15101321435)) (node (lf 3473717) (lf 7969714092754625363980) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 1117015862219309152) (lf 12013838499) (lf 12013838499)) (node (lf 11953940559313576148996) (lf 8634040095779488186420) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846534) (lf 1103463281693196296) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3482023) (lf 12349341728) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 1080949681804935196) (lf 891817192172601406) (lf 11074183301)) (node (lf 1351106279510409228) (lf 1035945568885194776) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 1035937872303685690) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 6051162634893771505672) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 981884783385329718) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 1116978477548601372) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 963880277192114248) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260675) (lf 8191120055436793167880) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 117657073008724) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292319) (lf 8634085127377715462188) (lf 12819292319) (lf 12819292319)) (node (lf 6510338081) (lf 8486484176279750525014) (lf 6510338081) (lf 6510338081)) (node (lf 3440961) (lf 91269397528596) (lf 3440961) (lf 3440961))) (node (node (lf 15369281699) (lf 1080992562758418538) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821735768159698950) (lf 9150611980239078457396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621357445350457416) (lf 1103492968776024076) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3383707) (lf 122057199960106) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490069641) (lf 1035922481624170540) (lf 13490069641) (lf 13490069641)) (node (lf 8707709974640019669132) (lf 1117021358502264856) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16175079625) (lf 1026943867054456890) (lf 16175079625) (lf 16175079625)) (node (lf 7986667575) (lf 7969660047360073564168) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 5637619723) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 8855473069064303984668) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043081) (lf 8412697192288196706376) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162383) (lf 7969885227341442498568) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 136348502523988) (lf 14966841503) (lf 14966841503)) (node (lf 141300197744801) (lf 8855256909476329340980) (lf 141300197744801) (lf 141300197744801)) (node (lf 15504023779) (lf 8634085152666482901082) (lf 15504023779) (lf 15504023779)) (node (lf 3539285) (lf 7231817312605183361044) (lf 3539285) (lf 3539285))) (node (node (lf 56628540203047) (lf 94563637493784) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 9150449851752004452406) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062978719843958954) (lf 16443326538) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 9328607256) (lf 118760812511306) (lf 9328607256) (lf 9328607256))))) (node (node (node (node (lf 1138823) (lf 131950724382744) (lf 7969885240535582031904) (lf 1138823)) (node (lf 12416491657) (lf 1116992771199516696) (lf 12416491657) (lf 12416491657)) (node (lf 13893198019) (lf 9150548930943806783542) (lf 13893198019) (lf 13893198019)) (node (lf 16175194319) (lf 1103478677137915946) (lf 16175194319) (lf 16175194319))) (node (node (lf 11610988677) (lf 981883680853491723) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 8486322014807327686684) (lf 16040583343) (lf 16040583343)) (node (lf 5973385285) (lf 963875879145603136) (lf 5973385285) (lf 5973385285)) (node (lf 2105533) (lf 6493947543058389352456) (lf 2105533) (lf 2105533))) (node (node (lf 48930482233353) (lf 105558753935371) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953526455) (lf 8412580083304722071596) (lf 12953526455) (lf 12953526455)) (node (lf 794709) (lf 1008923970718318676) (lf 794709) (lf 794709)) (node (lf 3195179) (lf 6051225687487578062860) (lf 3195179) (lf 3195179))) (node (node (lf 1008911880453079196) (lf 1053962168901124186) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13356277955) (lf 8486403092794760036404) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 9150666047623862812768) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309929) (lf 999900282278887444) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409392645) (lf 85767544340491) (lf 7969786166841337839658) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 1035937872303685656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1941645) (lf 9150620988537844842550) (lf 1941645) (lf 1941645)) (node (lf 17248952497) (lf 1103490773510832196) (lf 17248952497) (lf 17248952497))) (node (node (lf 1695883) (lf 1116991672695062580) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 8412616103305648078876) (lf 12953460881) (lf 12953460881)) (node (lf 999917878962176198) (lf 8486511185782886891584) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2105585) (lf 828753600028393480) (lf 2105585) (lf 2105585))) (node (node (lf 18143888236557) (lf 981894678989979720) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 1116987273641623596) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162911) (lf 1035953265466703956) (lf 123710025162911) (lf 123710025162911)) (node (lf 3424567) (lf 7453232280287582666764) (lf 3424567) (lf 3424567))) (node (node (lf 15235080355) (lf 1080989263955099748) (lf 15235080355) (lf 15235080355)) (node (lf 15369576645) (lf 8486484157588052852788) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365720617126) (lf 1103478674856214536) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539315) (lf 93469494558756) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1105927) (lf 810742494416699403) (lf 1071965575314260038) (lf 1105927)) (node (lf 103915460059301) (lf 1053962166686400536) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695945) (lf 123151745450042) (lf 1695945) (lf 1695945)) (node (lf 1859763) (lf 7305541231908302716936) (lf 1859763) (lf 1859763))) (node (node (lf 1187981) (lf 1035927978913873974) (lf 1187981) (lf 1187981)) (node (lf 1482805) (lf 8412697168098940895260) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 1035937872303784008) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 8781442887394336833544) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413179532) (lf 123154362794068) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926223028272) (lf 8855464070661142249516) (lf 175926223028272) (lf 175926223028272)) (node (lf 17248821471) (lf 8486511197877514797142) (lf 17248821471) (lf 17248821471)) (node (lf 3195205) (lf 104463537258516) (lf 3195205) (lf 3195205))) (node (node (lf 12148121765) (lf 1117024658312331376) (lf 12148121765) (lf 12148121765)) (node (lf 127008023060679) (lf 8855491096656953032756) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 1103472078591655956) (lf 1925227) (lf 1925227)) (node (lf 126452897726475) (lf 12752191550) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 221195) (lf 1116987273641295883) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 8264916049926136627228) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069697294480) (lf 1035953265466703930) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16712130743) (lf 90169080578056) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 123154631229498) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396149973036711974) (lf 810742496564248620) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 136354476007638) (lf 8412724213885960978504) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293455) (lf 8191327221019652587528) (lf 3293455) (lf 3293455))) (node (node (lf 35736342732825) (lf 981902375839809622) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 1008905279020417076) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772475619) (lf 8634103167064992415834) (lf 15772475619) (lf 15772475619)) (node (lf 3473755) (lf 6051252713483388846100) (lf 3473755) (lf 3473755))) (node (node (lf 10847144912193109417990) (lf 1026915279751708696) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899512329) (lf 8265042165009354391606) (lf 4899512329) (lf 4899512329)) (node (lf 1941739) (lf 1103489671583268896) (lf 1941739) (lf 1941739)) (node (lf 109960491499544) (lf 6493974574551758274586) (lf 109960491499544) (lf 109960491499544)))))) (node (node (node (node (node (lf 286725) (lf 119856096296984) (lf 6272631660065350516762) (lf 286725)) (node (lf 15503581351) (lf 1008905279020367896) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 9150485880549023481910) (lf 14564270279) (lf 14564270279)) (node (lf 1941733) (lf 1103486373316771876) (lf 1941733) (lf 1941733))) (node (node (lf 1400971) (lf 98965375107124) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 8043591149838238384156) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 1117021358502264890) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 104462731952136) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801122309) (lf 126450682773515) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015777091763) (lf 7379517379178834346028) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232909840411) (lf 8486529204579442917448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 6272559594774731063308) (lf 3162395) (lf 3162395))) (node (node (lf 87046200935750735069642768) (lf 1080981567373705302) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9445602264933595545776) (lf 864790090139303988) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8634112179769926238370) (lf 9150639022727563657306) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3318163) (lf 7010483405318030360596) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 774704907143184412) (lf 7969759141945038684196) (lf 1335435)) (node (lf 101166211170440) (lf 900825483422728216) (lf 101166211170440) (lf 101166211170440)) (node (lf 15772377291) (lf 8855419040162426601526) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 134702523875376) (lf 16040943791) (lf 16040943791))) (node (node (lf 647185) (lf 1026919680147488820) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 981870486714007580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1761367) (lf 1053947873035190336) (lf 1761367) (lf 1761367)) (node (lf 17248936159) (lf 7305631303900850290696) (lf 17248936159) (lf 17248936159))) (node (node (lf 50031738724379) (lf 1026926277217255488) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 8412616112101741101100) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 1008926169741606996) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522861) (lf 7305604284502109274124) (lf 3522861) (lf 3522861))) (node (node (lf 2885984291) (lf 1026943869403299936) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1008905279020630068) (lf 14161600707) (lf 14161600707)) (node (lf 6912794663) (lf 9150639028225121796196) (lf 6912794663) (lf 6912794663)) (node (lf 3457387) (lf 8191246162823429537812) (lf 3457387) (lf 3457387)))) (node (node (node (lf 9463472261) (lf 981870486713761803) (lf 7305766430581369323562) (lf 9463472261)) (node (lf 26941055131685) (lf 123151745450008) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 1008911876090232890) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 1103512763877933126) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 864791193073483830) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 963856087936303132) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 8634103152771341254720) (lf 1777753) (lf 1777753)) (node (lf 17249018049) (lf 8191102041038283653128) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223397525) (lf 1035937874518523976) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244535) (lf 8412697176895033917484) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245099679) (lf 1080990361923141716) (lf 122610245099679) (lf 122610245099679)) (node (lf 3440955) (lf 8781415867995595816972) (lf 3440955) (lf 3440955))) (node (node (lf 55528894275619) (lf 1053968763756265483) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 8486511179185817124916) (lf 1630279) (lf 1630279)) (node (lf 8121098343) (lf 1103500665089097736) (lf 8121098343) (lf 8121098343)) (node (lf 3449251) (lf 12349390886) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 1080987063388209176) (lf 130304007577741) (lf 130304007577741)) (node (lf 16175079631) (lf 981902372551442490) (lf 16175079631) (lf 16175079631)) (node (lf 2007221) (lf 5682263782215928414216) (lf 2007221) (lf 2007221))) (node (node (lf 1319057) (lf 1116992772206690358) (lf 1319057) (lf 1319057)) (node (lf 169328347742228) (lf 8486511165991677591580) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426865689) (lf 8265105225299742343240) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 999900281473581064) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 125353654517844) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421873) (lf 9150666019036560490540) (lf 106115691421873) (lf 106115691421873)) (node (lf 17248821409) (lf 9150611998930776129622) (lf 17248821409) (lf 17248821409)) (node (lf 3293511) (lf 122055723565076) (lf 3293511) (lf 3293511))) (node (node (lf 15369281669) (lf 85767544340504) (lf 15369281669) (lf 15369281669)) (node (lf 8486466157489772093574) (lf 981884780365168694) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630361895557480490) (lf 16442982432) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 94560952975371) (lf 14899675230) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 548899) (lf 125351036649483) (lf 855785094605422618) (lf 548899)) (node (lf 12416508069) (lf 1080962874132037656) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 1035927976699134006) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929895) (lf 1103500666968145956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9887580933094851559428) (lf 900818890580885556) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819243183) (lf 8855247889082935050268) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 8043681241621995257920) (lf 14698602707) (lf 14698602707)) (node (lf 141303956054201) (lf 118756383326216) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85771907383428) (lf 131948912001035) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989974287311026) (lf 9150404810258172526636) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 122060489244826) (lf 8634112164368642523208) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195173) (lf 7969660049559096819724) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454623) (lf 1008926172358901850) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602263833815416992) (lf 8633941016587685855284) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1603336999258325028) (lf 8855464099248444571744) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490145) (lf 7969714097152671875092) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597603) (lf 819740903148535836) (lf 828755801064947750) (lf 1597603)) (node (lf 58827831877675) (lf 1026926274868150296) (lf 58827831877675) (lf 58827831877675)) (node (lf 1941707) (lf 8634085132875273601078) (lf 1941707) (lf 1941707)) (node (lf 1974385) (lf 1103500667773452336) (lf 1974385) (lf 1974385))) (node (node (lf 1187979) (lf 1035926879670681652) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 8265006121918684200988) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856315822162) (lf 8265105220901695832128) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16040845503) (lf 6493992579054663139336) (lf 16040845503) (lf 16040845503))) (node (node (lf 120407194820755) (lf 1080969472745799744) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814629418) (lf 963864884029325356) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12913148743045081579550) (lf 1080983764853276756) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375413) (lf 7231844329804901122060) (lf 3375413) (lf 3375413))) (node (node (lf 6644129827) (lf 1053965467436007520) (lf 6644129827) (lf 6644129827)) (node (lf 8338874188302428700867) (lf 1080962874132299828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 9150666050922397696102) (lf 127008828350631) (lf 127008828350631)) (node (lf 3309935) (lf 91270202834976) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 1035913685262712860) (lf 8781559999676346351658) (lf 10000375941)) (node (lf 1351106279510458404) (lf 136347495596056) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1827023) (lf 981894675969933370) (lf 1827023) (lf 1827023)) (node (lf 2007267) (lf 76974940848136) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 100061195714571) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 1035913683047972892) (lf 3691405347) (lf 3691405347)) (node (lf 48934106603545) (lf 9150620994035402981440) (lf 48934106603545) (lf 48934106603545)) (node (lf 3187075) (lf 7010528434717234380808) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 1117002668079775816) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 9150566939844758159404) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 1117024657037197396) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 84672327663636) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 1117019160485757030) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 8486529193584326639668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584129097) (lf 1103478675124649996) (lf 7584129097) (lf 7584129097)) (node (lf 3187075) (lf 12349423658) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760533807327459983364) (lf 94563637493771) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 1117018059967332376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1974497) (lf 1053962166686400570) (lf 1974497) (lf 1974497)) (node (lf 8121147447) (lf 828743704423596040) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 109960223064122) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 8486529180390187106332) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426767385) (lf 8855401035659521736776) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 7969876220142187741192) (lf 3178765) (lf 3178765))) (node (node (lf 14966595743) (lf 128652189450324) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744825) (lf 8264961099116549947444) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 9150666042126304673878) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 6493947549655459119124) (lf 3260747) (lf 3260747))) (node (node (lf 8412526040113556504708) (lf 1080949679992307736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 864791189650931766) (lf 4899528773) (lf 4899528773)) (node (lf 1071986469458690250) (lf 16443228222) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 100064618266648) (lf 122058944790596) (lf 100064618266648) (lf 100064618266648))))) (node (node (node (node (lf 1204357) (lf 128652189450264) (lf 7305676353091263610912) (lf 1204357)) (node (lf 12416508041) (lf 981884780365135896) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 8043744286519220420662) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 1103490771497566246) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10537279629) (lf 98961684070411) (lf 10537279629) (lf 10537279629)) (node (lf 16040452267) (lf 8043600157037493141532) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 8633977051981774651456) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410180837560) (lf 6051225685288554807304) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 98966516703364) (lf 900825487650652224) (lf 98966516703364) (lf 98966516703364)) (node (lf 106115288719541) (lf 7379562415175108132908) (lf 106115288719541) (lf 106115288719541)) (node (lf 794715) (lf 9150639012831959007304) (lf 794715) (lf 794715)) (node (lf 3227943) (lf 96766418878476) (lf 3227943) (lf 3227943))) (node (node (lf 123708011454609) (lf 1026940571136852058) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 8043681235024925491252) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 9150621011627589025888) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457381) (lf 882806691967041556) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1409359877) (lf 900805696441352220) (lf 1071957877524906022) (lf 1409359877)) (node (lf 129204227498147) (lf 981894675969933336) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906463885) (lf 8855464076158700388406) (lf 15906463885) (lf 15906463885)) (node (lf 17248952559) (lf 134704671424600) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695889) (lf 1080962875676033076) (lf 1695889) (lf 1695889)) (node (lf 16174686381) (lf 7896107269240841109532) (lf 16174686381) (lf 16174686381)) (node (lf 135804653084887) (lf 8855419045659984740416) (lf 135804653084887) (lf 135804653084887)) (node (lf 140753462083774) (lf 8781388844198808289288) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 981871590588432522) (lf 109960491597896) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 1035922479140995116) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195679) (lf 1053965465221333076) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522869) (lf 7010501415318493364236) (lf 3522869) (lf 3522869))) (node (node (lf 15235063971) (lf 1035953267681312868) (lf 15235063971) (lf 15235063971)) (node (lf 13490495683) (lf 8855401024664405458996) (lf 13490495683) (lf 13490495683)) (node (lf 1108016365720846502) (lf 16442785800) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359091) (lf 107762877497376) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 1116978478555529244) (lf 891820490707484740) (lf 13221666949)) (node (lf 97318390292645) (lf 1080981565829988376) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1080973869248479290) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 6124949611188743929864) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 1008906381149601846) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 8043744272225569259548) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882121) (lf 981894675970031688) (lf 66526426882121) (lf 66526426882121)) (node (lf 3318163) (lf 8781415865796572561416) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228692) (lf 119855827861588) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864796144030826654) (lf 8855446056262632734764) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 8855419057754612645974) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3473729) (lf 93468420816916) (lf 3473729) (lf 3473729))) (node (node (lf 99517413499043) (lf 1117021358502264843) (lf 99517413499043) (lf 99517413499043)) (node (lf 113812943986883) (lf 8634112153373526245428) (lf 113812943986883) (lf 113812943986883)) (node (lf 1621361843396968520) (lf 1103500665357533196) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 9060384779) (lf 104465416306736) (lf 9060384779) (lf 9060384779)))) (node (node (node (lf 900799099506311300) (lf 1080958476085461003) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 1117024657037197336) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101141137) (lf 1035951066443415610) (lf 15101141137) (lf 15101141137)) (node (lf 2040055) (lf 8191020976244990836744) (lf 2040055) (lf 2040055))) (node (node (lf 945853788618653843) (lf 9328820282) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 9002857885867424645268) (lf 9150620974244193681436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930377) (lf 8486484168583169130568) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211535) (lf 8191246156226359771144) (lf 3211535) (lf 3211535))) (node (node (lf 999903581619609754) (lf 136347495596043) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115557171377) (lf 9150404814656219037748) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772459235) (lf 8855446081551400173658) (lf 15772459235) (lf 15772459235)) (node (lf 3359063) (lf 7305604288900155785236) (lf 3359063) (lf 3359063))) (node (node (lf 10846928735012479320070) (lf 963864884028997656) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899528713) (lf 900819986669961270) (lf 4899528713) (lf 4899528713)) (node (lf 1071985919098699946) (lf 16443441240) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 105562176487448) (lf 122060286967896) (lf 105562176487448) (lf 105562176487448))))) (node (node (node (node (lf 1204359) (lf 136348502523928) (lf 6494019616045590200356) (lf 1204359)) (node (lf 12416589961) (lf 5637619736) (lf 12416589961) (lf 12416589961)) (node (lf 14698537163) (lf 8265123229802647207990) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 134702523826218) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611119757) (lf 981883684142137396) (lf 11611119757) (lf 11611119757)) (node (lf 1450033) (lf 8855256896282189807644) (lf 1450033) (lf 1450033)) (node (lf 5973385237) (lf 981890277923520576) (lf 5973385237) (lf 5973385237)) (node (lf 2007277) (lf 828747002958528520) (lf 2007277) (lf 2007277))) (node (node (lf 1261056276323049492) (lf 105562445086784) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 136902151184567) (lf 900814489111822380) (lf 136902151184567) (lf 136902151184567)) (node (lf 794653) (lf 1026938369496236116) (lf 794653) (lf 794653)) (node (lf 3244331) (lf 6272586616372495335436) (lf 3244331) (lf 3244331))) (node (node (lf 8265006124671624773776) (lf 1080983766396960858) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13624713411) (lf 8633977045384704884788) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8634112179761805312100) (lf 1892455) (lf 1892455)) (node (lf 3342697) (lf 7305793440084505690132) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483134469) (lf 85771235786780) (lf 8781442906086034505770) (lf 2483134469)) (node (lf 1053937981860438154) (lf 1080973869248479256) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906414733) (lf 9150639002936354357302) (lf 15906414733) (lf 15906414733)) (node (lf 1153054011731837104) (lf 1103492972534120516) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302663) (lf 1116991671687872523) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 8486403079600620503068) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568621101266) (lf 8634085138372831739968) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105569) (lf 7010510420318724866056) (lf 2105569) (lf 2105569))) (node (node (lf 2214830107) (lf 981894679258415176) (lf 2214830107) (lf 2214830107)) (node (lf 12685058205) (lf 8043744281021662281772) (lf 12685058205) (lf 12685058205)) (node (lf 15101321423) (lf 1053967664244621396) (lf 15101321423) (lf 15101321423)) (node (lf 3506487) (lf 828755799320117260) (lf 3506487) (lf 3506487))) (node (node (lf 12013887651) (lf 1080989262411497483) (lf 12013887651) (lf 12013887651)) (node (lf 13490495621) (lf 8634058110177997701172) (lf 13490495621) (lf 13490495621)) (node (lf 9076870067985174806694) (lf 134702523547656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 96768029491236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 810742500255236140) (lf 972888582535184458) (lf 73735)) (node (lf 95119232770189) (lf 1080983764853276696) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843407) (lf 125351037141050) (lf 1843407) (lf 1843407)) (node (lf 1728691) (lf 7453115184498247565320) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 1035927979182309430) (lf 10805715081) (lf 10805715081)) (node (lf 29140480991253) (lf 8486484144393913319452) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 1053952271081701448) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 882806691161735176) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 123154631229524) (lf 1302559) (lf 1302559)) (node (lf 175926223028256) (lf 9150611975841031946284) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321377) (lf 8855446079352376918102) (lf 15101321377) (lf 15101321377)) (node (lf 3162439) (lf 107762072190996) (lf 3162439) (lf 3162439))) (node (node (lf 11611185285) (lf 819740897712504856) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044291) (lf 9150639001836842729524) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030076604459) (lf 1103478675661520916) (lf 61030076604459) (lf 61030076604459)) (node (lf 136348502523915) (lf 13154844740) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 352267) (lf 1116987274916986924) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 8486276978811053899804) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1080989262411497530) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 91268592222216) (lf 2023655) (lf 2023655))) (node (node (lf 46731190542357) (lf 125353386082362) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578662) (lf 8043591158634331406380) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006221000) (lf 8486511190180933402696) (lf 136354006221000) (lf 136354006221000)) (node (lf 3408153) (lf 81373255860236) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777241) (lf 1008923973335646294) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695665) (lf 1026919677798334516) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 8855464095949909688410) (lf 15504007363) (lf 15504007363)) (node (lf 3539291) (lf 6125039689778361270292) (lf 3539291) (lf 3539291))) (node (node (lf 11745419427) (lf 1080958476085461016) (lf 11745419427) (lf 11745419427)) (node (lf 5973286921) (lf 8412616117599299239990) (lf 5973286921) (lf 5973286921)) (node (lf 15906726061) (lf 1103500666699710496) (lf 15906726061) (lf 15906726061)) (node (lf 9060384792) (lf 828750302701420570) (lf 9060384792) (lf 9060384792)))))) (node (node (node (node (node (lf 548869) (lf 123154362794008) (lf 6493992588950267789338) (lf 548869)) (node (lf 15503646887) (lf 1026919677798285336) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 981884780365381686) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 1103489671851704356) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 864790093561856052) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 8264952078723155656732) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 1117024657037197370) (lf 5839151171) (lf 5839151171)) (node (lf 16577650871) (lf 107761266884616) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339626131) (lf 126453166161978) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 819749695819005996) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 8634103157169387765832) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244315) (lf 7010429357724455305228) (lf 3244315) (lf 3244315))) (node (node (lf 87046201075363972919820304) (lf 1080981567642140758) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9445602264933595545760) (lf 8043645206227906461748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876069) (lf 9150666044325327929434) (lf 1876069) (lf 1876069)) (node (lf 3375457) (lf 7231844334202947633172) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597579) (lf 810733703893778460) (lf 7010555471708161441828) (lf 1597579)) (node (lf 101166882275464) (lf 105558753935384) (lf 101166882275464) (lf 101166882275464)) (node (lf 129207314768067) (lf 9150566945342316298294) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911055) (lf 1103489672657010736) (lf 16040911055) (lf 16040911055))) (node (node (lf 385035) (lf 1026919677798285323) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 1008892084880883740) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 1080969471202066496) (lf 52232775721031) (lf 52232775721031)) (node (lf 17248936127) (lf 7969714090555602108424) (lf 17248936127) (lf 17248936127))) (node (node (lf 85232590831888008332066826) (lf 1026926274868150283) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 8486403088396713525292) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1026940568519524436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211569) (lf 7969687071156861091852) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1026919677798547508) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 9150666049822886068324) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539307) (lf 90170288537626) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 981870490002604060) (lf 7453340383171314171946) (lf 10000343173)) (node (lf 26941055131661) (lf 125351037141016) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1026926274868150330) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 1103500669518282826) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 864791188308672523) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 981870486714220572) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 8855464081656258527296) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248952545) (lf 8781397851398063046664) (lf 17248952545) (lf 17248952545))) (node (node (lf 103914654638235) (lf 1080973870792310856) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356211759) (lf 8486484153190006341676) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070927) (lf 1117019159478976596) (lf 14967070927) (lf 14967070927)) (node (lf 3473723) (lf 7010555458514021908492) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 1053968765970890854) (lf 55528894341157) (lf 55528894341157)) (node (lf 47834058006599) (lf 8634085131775761973300) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584145481) (lf 1103512759717183496) (lf 7584145481) (lf 7584145481)) (node (lf 3473785) (lf 104464745218086) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 864785695783780396) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1117015860944044056) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843401) (lf 1026938369496236090) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 5903624711100845686792) (lf 2023543) (lf 2023543))) (node (node (lf 1450129) (lf 1116992771199516683) (lf 1450129) (lf 1450129)) (node (lf 99517816152213) (lf 8634085118581622439964) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769417) (lf 8412679177889687191624) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260681) (lf 1071957875511640072) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 126452897726548) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 7379517383576880857140) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564909216) (lf 8855473100950141190230) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3342663) (lf 5903651739295679725588) (lf 3342663) (lf 3342663))) (node (node (lf 99517413499013) (lf 981870486713761816) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 1008906378532044854) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407546245323) (lf 16443015204) (lf 131407546245323) (lf 131407546245323)) (node (lf 94567328481304) (lf 108864402407486) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517784) (lf 7969732118148251156512) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 1116991671687872536) (lf 11208532105) (lf 11208532105)) (node (lf 119310502109321) (lf 1053942375477051446) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 1103503965503078436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887652990688889487364) (lf 900818886352863243) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16040468655) (lf 9150395794262824747036) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8265042170506912530496) (lf 14430134467) (lf 14430134467)) (node (lf 1153058410315284696) (lf 122054918258696) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 98966516703378) (lf 131950724382778) (lf 98966516703378) (lf 98966516703378)) (node (lf 1107986675685277862) (lf 900814488306401324) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 122060489179290) (lf 8855473093253559795784) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227941) (lf 84671790792716) (lf 3227941) (lf 3227941))) (node (node (lf 106113677893777) (lf 1008926172627337306) (lf 106113677893777) (lf 106113677893777)) (node (lf 1597507) (lf 8855301945472603127860) (lf 1597507) (lf 1597507)) (node (lf 130307497681093) (lf 9150612004428334268512) (lf 130307497681093) (lf 130307497681093)) (node (lf 3514795) (lf 6272631656766815633428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 819740903416971292) (lf 8781415882289246978086) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1080969471201902616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663117) (lf 8855446061760190873654) (lf 1663117) (lf 1663117)) (node (lf 7584210993) (lf 134703329247300) (lf 7584210993) (lf 7584210993))) (node (node (lf 1187975) (lf 1053941275965161479) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 8412580074508629049372) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104419557713788998) (lf 8265123235300205346880) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 140753999085790) (lf 7305649318299359805448) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 711654513434574986) (lf 1116998269764829248) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629402) (lf 981879282807242796) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 1117012562409111636) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391797) (lf 7305631306099873546252) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 1080987064931844192) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 1116991671688134708) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 9150666053121420951658) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408241) (lf 93469226123296) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074117765) (lf 1035913685531148316) (lf 8781623050071129653290) (lf 11074117765)) (node (lf 1351106279510458380) (lf 1008923970718318616) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1958095) (lf 1008916274136809530) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 5682227753418909384712) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 100064886947894) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 1053928081825890332) (lf 12282405043) (lf 12282405043)) (node (lf 53332287348809) (lf 9150639008433912496192) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195139) (lf 7305676339897124077576) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638229) (lf 117656804573268) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953575583) (lf 8412724198492798189612) (lf 12953575583) (lf 12953575583)) (node (lf 8265145767599913156766) (lf 8265123247394833252438) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375425) (lf 87970862596116) (lf 3375425) (lf 3375425))) (node (node (lf 11611185315) (lf 1117019159478976523) (lf 11611185315) (lf 11611185315)) (node (lf 98531217785703672605851654) (lf 8634103146174271488052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 134702523580428) (lf 8121000009) (lf 8121000009)) (node (lf 3219847) (lf 111062083518506) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205138888510980100) (lf 94567328809004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707655931444491223180) (lf 1080990361923141656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843345) (lf 1080983764853276730) (lf 1843345) (lf 1843345)) (node (lf 7986798679) (lf 7231790284410349322248) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 109960491499578) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8855464061865049227292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 9150548940839411433544) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 8191237149027105013768) (lf 3195149) (lf 3195149))) (node (node (lf 12819095707) (lf 131950455947348) (lf 12819095707) (lf 12819095707)) (node (lf 106115691323553) (lf 8486322028001467220020) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 8412724223781565628506) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 828747003763834900) (lf 3391829) (lf 3391829))) (node (node (lf 1368103) (lf 1116978477548142616) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8043645207327418089526) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458690218) (lf 16443277380) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 9060171800) (lf 118760544075846) (lf 9060171800) (lf 9060171800))))) (node (node (node (node (lf 1335429) (lf 131950455947288) (lf 7305793446681575456800) (lf 1335429)) (node (lf 12416589989) (lf 1035927976698888216) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 8486466144289054965814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090799) (lf 1103500667102363686) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11611021453) (lf 98965375320116) (lf 11611021453) (lf 11611021453)) (node (lf 12819226791) (lf 8264961085922410414108) (lf 12819226791) (lf 12819226791)) (node (lf 981902380672499858) (lf 8855337980866691924032) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2105589) (lf 6125012661583527231496) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 900825487919087680) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 864785692092792876) (lf 12416639157) (lf 12416639157)) (node (lf 745557) (lf 9150666034429723279432) (lf 745557) (lf 745557)) (node (lf 3309863) (lf 108861046964236) (lf 3309863) (lf 3309863))) (node (node (lf 864779649745649808) (lf 1035947770123173978) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5570617411) (lf 8265042163909842763828) (lf 5570617411) (lf 5570617411)) (node (lf 1099004218327990436) (lf 8855491120846208843872) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539301) (lf 891813891221798932) (lf 3539301) (lf 3539301)))) (node (node (node (lf 2483101701) (lf 900805696709787676) (lf 828759099868315690) (lf 2483101701)) (node (lf 129204361715875) (lf 1008916274136809496) (lf 129204361715875) (lf 129204361715875)) (node (lf 1941701) (lf 9150611981338590085174) (lf 1941701) (lf 1941701)) (node (lf 141303419363505) (lf 134706147819630) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1302667) (lf 1080962874132037643) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 8043681221830785957916) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 9150566950839874437184) (lf 135804250415303) (lf 135804250415303)) (node (lf 135255903944894) (lf 6272640657369000624136) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1286173) (lf 963880280480464968) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 1053936877918912556) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 1080987063388209236) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359031) (lf 7453223273088327909388) (lf 3359031) (lf 3359031))) (node (node (lf 11476983971) (lf 1035953267949748324) (lf 11476983971) (lf 11476983971)) (node (lf 125907571876035) (lf 8265123228703135580212) (lf 125907571876035) (lf 125907571876035)) (node (lf 1071983720075411622) (lf 1103472077786349576) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391859) (lf 108862389141536) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 1116978477548142603) (lf 972885284000301124) (lf 13221798021)) (node (lf 103915728511147) (lf 1117010363385823256) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 1117002666804314170) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 6272523563778688778248) (lf 2023603) (lf 2023603))) (node (node (lf 9731940489) (lf 1026920779659116598) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 8265105201110486532124) (lf 12282388627) (lf 12282388627)) (node (lf 48934106505241) (lf 1008916274136907848) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 7305703361494888349704) (lf 3449251) (lf 3449251))) (node (node (lf 846764701413228684) (lf 119852807913483) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 9150566962934502342742) (lf 15101321433) (lf 15101321433)) (node (lf 3522881) (lf 96766955749396) (lf 3522881) (lf 3522881))) (node (node (lf 125905692565667) (lf 1117021359777448042) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007083520195) (lf 8855473082258443518004) (lf 127007083520195) (lf 127007083520195)) (node (lf 1621361844068073544) (lf 1103512759985618956) (lf 1621361844068073544) (lf 1621361844068073544)) (node (lf 117656804573195) (lf 108863462883376) (lf 117656804573195) (lf 117656804573195)))) (node (node (node (lf 1138699) (lf 1080958477897957420) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 774704903452196892) (lf 3288719403) (lf 3288719403)) (node (lf 16174882961) (lf 1080987063388209210) (lf 16174882961) (lf 16174882961)) (node (lf 16712130791) (lf 84671522357256) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 119852807700491) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 9150666010240467468316) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 8855419050058031251528) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244303) (lf 8781541966586139164680) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 136348770959444) (lf 1318945) (lf 1318945)) (node (lf 106115557171361) (lf 98961684119604) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789635) (lf 9150593986731289870426) (lf 15369789635) (lf 15369789635)) (node (lf 3408215) (lf 7453178241490100633620) (lf 3408215) (lf 3408215))) (node (node (lf 10847144907794593103878) (lf 981879282806915096) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286981) (lf 7896107283534492270646) (lf 5973286981) (lf 5973286981)) (node (lf 16175177963) (lf 134702523695130) (lf 16175177963) (lf 16175177963)) (node (lf 105557411430411) (lf 6051252716781923729434) (lf 105557411430411) (lf 105557411430411))))) (node (node (node (node (lf 1335431) (lf 136347495104523) (lf 828755800930730020) (lf 1335431)) (node (lf 828759099600830600) (lf 119852807700504) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15772278987) (lf 8412697182392592056374) (lf 15772278987) (lf 15772278987)) (node (lf 16040943847) (lf 1103489672254357546) (lf 16040943847) (lf 16040943847))) (node (node (lf 6346382602072256233604) (lf 1008905281637974068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 9150404801462079504412) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1008911876090396736) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007229) (lf 7305604282303086018568) (lf 2007229) (lf 2007229))) (node (node (lf 1261056275853246472) (lf 981890280943468608) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 16711622839) (lf 7896107278036934131756) (lf 16711622839) (lf 16711622839)) (node (lf 696349) (lf 1035945568885194836) (lf 696349) (lf 696349)) (node (lf 3375405) (lf 6493947545257412608012) (lf 3375405) (lf 3375405))) (node (node (lf 1008911880453079184) (lf 1080983766665396314) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161584323) (lf 8855337974269622157364) (lf 14161584323) (lf 14161584323)) (node (lf 6913024071) (lf 8855473108646722584676) (lf 6913024071) (lf 6913024071)) (node (lf 3359083) (lf 7453367392674450538516) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 963856091224653852) (lf 855785095679164458) (lf 4630618117)) (node (lf 1053936882281627786) (lf 1117002666804314136) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 129755929673868) (lf 9150666024534118629430) (lf 129755929673868) (lf 129755929673868)) (node (lf 974947) (lf 1103500669115629636) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 1116991672963498036) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 8633977032190565351452) (lf 16174686353) (lf 16174686353)) (node (lf 1108004270019068102) (lf 8855446067257749012544) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105537) (lf 7231871349203642138632) (lf 2105537) (lf 2105537))) (node (node (lf 15944730714125) (lf 1008916276754251848) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 8412679162496524402732) (lf 12684992669) (lf 12684992669)) (node (lf 15101321375) (lf 1080989262411497556) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 7010528436916257636364) (lf 3522871) (lf 3522871))) (node (node (lf 15235113123) (lf 1117018060974129252) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 8855419039062914973748) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584145509) (lf 1103489669972656136) (lf 7584145509) (lf 7584145509)) (node (lf 3375481) (lf 12349374500) (lf 3375481) (lf 3375481)))) (node (node (node (lf 319495) (lf 819749699509993516) (lf 7969885260326791331908) (lf 319495)) (node (lf 103915728511141) (lf 1117012562409111576) (lf 103915728511141) (lf 103915728511141)) (node (lf 1974479) (lf 126450682986554) (lf 1974479) (lf 1974479)) (node (lf 1108019663920054450) (lf 8190984947447971807240) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 11879456905) (lf 1053942377691824182) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 8855419025868775440412) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332287332377) (lf 1080973869248577608) (lf 53332287332377) (lf 53332287332377)) (node (lf 3383707) (lf 891813890416492552) (lf 3383707) (lf 3383707))) (node (node (lf 2214846491) (lf 125351037140999) (lf 2214846491) (lf 2214846491)) (node (lf 1441187619047604256) (lf 8855473077860397006892) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17248821465) (lf 9150593984532266614870) (lf 17248821465) (lf 17248821465)) (node (lf 3211591) (lf 108861583835156) (lf 3211591) (lf 3211591))) (node (node (lf 15369347237) (lf 85765799510040) (lf 15369347237) (lf 15369347237)) (node (lf 7896134315035445444742) (lf 9150666023434607001652) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1630363545429098570) (lf 134702523645972) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85770966892568) (lf 13289062470) (lf 85770966892568) (lf 85770966892568)))) (node (node (node (lf 614411) (lf 819754097288069172) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 9150359765465805717532) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1117018059967332410) (lf 5839167571) (lf 5839167571)) (node (lf 2023639) (lf 93467615510536) (lf 2023639) (lf 2023639))) (node (node (lf 29138736029701) (lf 125351036928011) (lf 29138736029701) (lf 29138736029701)) (node (lf 1396180759832092722) (lf 8264952087519248678956) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 136354476007624) (lf 8634085142770878251080) (lf 136354476007624) (lf 136354476007624)) (node (lf 3424537) (lf 5682263784414951669772) (lf 3424537) (lf 3424537))) (node (node (lf 53330676293661) (lf 1026938371845161046) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197695649) (lf 1053941275965210676) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504007331) (lf 9150612001129799385178) (lf 15504007331) (lf 15504007331)) (node (lf 3162463) (lf 6272613642368306118676) (lf 3162463) (lf 3162463))) (node (node (lf 12282290339) (lf 1116987273641295896) (lf 12282290339) (lf 12282290339)) (node (lf 13490512069) (lf 8486403093894271664182) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 1103475378200330276) (lf 16175177957) (lf 16175177957)) (node (lf 5637341195) (lf 7231844337501482516506) (lf 5637341195) (lf 5637341195)))))) (node (node (node (node (node (lf 286731) (lf 123154631229464) (lf 828752501724708890) (lf 286731)) (node (lf 8486322024707295297670) (lf 1035926877187244056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 1008906378532257846) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941677) (lf 1103490771363348516) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 864790088797028363) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 8412526031313100505116) (lf 11879702699) (lf 11879702699)) (node (lf 5839151123) (lf 900825484228100160) (lf 5839151123) (lf 5839151123)) (node (lf 2039929) (lf 108860778528776) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 128651921014842) (lf 99516339626117) (lf 99516339626117)) (node (lf 855785096552530086) (lf 8043600165833586163756) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610245001371) (lf 8855464086054305038408) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 7305577262904345001996) (lf 3277083) (lf 3277083))) (node (node (lf 106113677910173) (lf 1117010364392734806) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 8265006135112823734324) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806309) (lf 8486529217773582450784) (lf 6778806309) (lf 6778806309)) (node (lf 3408225) (lf 7305631310497920057364) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335443) (lf 810733698323546123) (lf 7453277329477995986980) (lf 1335443)) (node (lf 101166882259080) (lf 963875879145439256) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634058124478159274122) (lf 8412724203990356328502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 1103490772168654896) (lf 16040911023) (lf 16040911023))) (node (node (lf 647215) (lf 1026919680415924276) (lf 647215) (lf 647215)) (node (lf 106114751783085) (lf 864776895999770652) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641470535) (lf 1116998268757901376) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577847519) (lf 6125057697579801018376) (lf 16577847519) (lf 16577847519))) (node (node (lf 120407194837147) (lf 1035933476472012864) (lf 120407194837147) (lf 120407194837147)) (node (lf 1116998273120780468) (lf 8855337969871575646252) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12913153249393756520478) (lf 1035947767908483156) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3244337) (lf 6272613637970259607564) (lf 3244337) (lf 3244337))) (node (node (lf 3422871587) (lf 1035951066443415563) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 1035926877187506228) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8855491124144743727206) (lf 131407143526599) (lf 131407143526599)) (node (lf 3244399) (lf 93468823470106) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 1008892087766876188) (lf 8781532978078582079530) (lf 11074084997)) (node (lf 24741897609229) (lf 126450682986520) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 109956800512058) (lf 1695947) (lf 1695947)) (node (lf 1666396739890462770) (lf 1103512765085892696) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7600842271574581133446) (lf 900819990092513334) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 1008892084881096732) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 9150611986836148224064) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952513) (lf 6494019600652427411464) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186389) (lf 1080973871060746312) (lf 103914386186389) (lf 103914386186389)) (node (lf 11732417495893935505438) (lf 8634058105779951190060) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14967070879) (lf 1080992560946430036) (lf 14967070879) (lf 14967070879)) (node (lf 3522875) (lf 7969786150348663422988) (lf 3522875) (lf 3522875))) (node (node (lf 55528894275589) (lf 1080990363466727526) (lf 55528894275589) (lf 55528894275589)) (node (lf 56630687899719) (lf 8855446060660679245876) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016393) (lf 1103472078054785036) (lf 8121016393) (lf 8121016393)) (node (lf 3506553) (lf 118758396592166) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122313) (lf 900814492534374444) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 1035953265466703896) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974473) (lf 1008926169741606970) (lf 1974473) (lf 1974473)) (node (lf 8121147495) (lf 6124985639985762959368) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 1116992772475125814) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447573) (lf 8855446047466539712540) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287234073) (lf 8486466154184659615816) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 7305766411889671651336) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 126450682986507) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 819754093865517108) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 9150621006130030886998) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 6051225691885624573972) (lf 3162443) (lf 3162443))) (node (node (lf 125906229502117) (lf 1026906483658555416) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1116992771199549494) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 16443031590) (lf 131407411962059) (lf 131407411962059)) (node (lf 98965106622488) (lf 118760007204926) (lf 98965106622488) (lf 98965106622488))))) (node (node (node (node (lf 1106053) (lf 126452897726488) (lf 7969741125347505913888) (lf 1106053)) (node (lf 12416589991) (lf 900819985864507416) (lf 12416589991) (lf 12416589991)) (node (lf 14564270217) (lf 1080963973643927606) (lf 14564270217) (lf 14564270217)) (node (lf 132507192090855) (lf 1103512761596231716) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9887652997285959254020) (lf 900818890849321012) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745452199) (lf 7379517370382741323804) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 8412616123096857378880) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 130851011411976) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 98966046916740) (lf 136347495383051) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107989974287311014) (lf 94563637608492) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410617757850) (lf 9150620998433449492552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162407) (lf 90169349013516) (lf 3162407) (lf 3162407))) (node (node (lf 123705863938193) (lf 1026940570868416602) (lf 123705863938193) (lf 123705863938193)) (node (lf 4765294659) (lf 900818887158333492) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 8634112177562782056544) (lf 125909316706469) (lf 125909316706469)) (node (lf 3539297) (lf 6493992585651732906004) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1089541) (lf 85765799510027) (lf 855785095410728998) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 109956800512024) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463941) (lf 9150593966940080570422) (lf 15906463941) (lf 15906463941)) (node (lf 202317723713584) (lf 134703463465030) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302673) (lf 1053941277911760948) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 8486367050803601473564) (lf 12953460909) (lf 12953460909)) (node (lf 122610110882003) (lf 8412697187890150195264) (lf 122610110882003) (lf 122610110882003)) (node (lf 140753999085758) (lf 7969732104954111623176) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 981871590655615114) (lf 1116998270033264704) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1414164371814563866) (lf 1008900880974118956) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195727) (lf 1026943867054456916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424565) (lf 7453205258689818394636) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 8043744285419708792884) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 1103458883646619656) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457393) (lf 96767761055776) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 1053928084040663068) (lf 855785096081817648) (lf 13221601413)) (node (lf 1351104630041640972) (lf 1026938369496236056) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 1026930672914726970) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 5903588682303826657288) (lf 2007219) (lf 2007219))) (node (node (lf 2214731785) (lf 963870384875814966) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 1080949679992766492) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 9150666030031676768320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 7453250292487068925960) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 117653516222475) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 8486511174787770613804) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 8412697199984778100822) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 90169885884436) (lf 3408193) (lf 3408193))) (node (node (lf 12148056227) (lf 1117019160754192486) (lf 12148056227) (lf 12148056227)) (node (lf 98531217821735768226848774) (lf 8855464075059188760628) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121098313) (lf 1103490769752735756) (lf 8121098313) (lf 8121098313)) (node (lf 3416479) (lf 118758665027626) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490004101) (lf 1008900883859898412) (lf 13490004101) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 1117019159478976536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1974417) (lf 1117012562409111610) (lf 1974417) (lf 1974417)) (node (lf 7986798647) (lf 7305577260705321746440) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 9060384826) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 9150611967044938924060) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930391) (lf 8265123239698251857992) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244301) (lf 7453376393276635529224) (lf 3244301) (lf 3244301))) (node (node (lf 14966579355) (lf 131950724382804) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 8633895980591412068404) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181459523) (lf 8486511200076538052698) (lf 7181459523) (lf 7181459523)) (node (lf 3473749) (lf 7010456383720266088468) (lf 3473749) (lf 3473749))) (node (node (lf 56628540137507) (lf 900814488306286616) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973286983) (lf 8265006136212335362102) (lf 5973286983) (lf 5973286983)) (node (lf 1071986469458493610) (lf 16443293766) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3892510731) (lf 122059079008326) (lf 3892510731) (lf 3892510731))))) (node (node (node (node (lf 1597573) (lf 131948911722507) (lf 7969876233336327274528) (lf 1597573)) (node (lf 11879620745) (lf 1080963973643681816) (lf 11879620745) (lf 11879620745)) (node (lf 12175328513094792527882) (lf 8855401025763917086774) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194343) (lf 1103512761730449446) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 963869285364187188) (lf 10537246853) (lf 10537246853)) (node (lf 16040452263) (lf 8412535038512355262492) (lf 16040452263) (lf 16040452263)) (node (lf 5704933397) (lf 9150485886046581620800) (lf 5704933397) (lf 5704933397)) (node (lf 2105581) (lf 6272586614173472079880) (lf 2105581) (lf 2105581))) (node (node (lf 48929945329673) (lf 105562176651328) (lf 48929945329673) (lf 48929945329673)) (node (lf 136901614297269) (lf 8265006130714777223212) (lf 136901614297269) (lf 136901614297269)) (node (lf 745501) (lf 981902372551442516) (lf 745501) (lf 745501)) (node (lf 3326247) (lf 118756651761676) (lf 3326247) (lf 3326247))) (node (node (lf 1008894837821505680) (lf 1035947767908483083) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6644359235) (lf 8412616116499787612212) (lf 6644359235) (lf 6644359235)) (node (lf 9003074083391570215076) (lf 9150639026026098540640) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178857) (lf 972878684514615316) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4630585349) (lf 85770967351324) (lf 7010555475006696325162) (lf 4630585349)) (node (lf 783720904639398026) (lf 1026930672914726936) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1613965) (lf 8855473083357955145782) (lf 1613965) (lf 1613965)) (node (lf 16175194289) (lf 1103500668712976446) (lf 16175194289) (lf 16175194289))) (node (node (lf 1433739) (lf 1080962875944468532) (lf 1433739) (lf 1433739)) (node (lf 132504104607917) (lf 8265042150715703230492) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571270) (lf 8412724209487914467392) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105593) (lf 6494001586253917896712) (lf 2105593) (lf 2105593))) (node (node (lf 18143888236565) (lf 963880280748900424) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559197) (lf 1080958476085788716) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 1117015860944044116) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 7969732107153134878732) (lf 3408183) (lf 3408183))) (node (node (lf 12013854883) (lf 1053967666190827620) (lf 12013854883) (lf 12013854883)) (node (lf 15369543875) (lf 8412697181293080428596) (lf 15369543875) (lf 15369543875)) (node (lf 1108012517094375590) (lf 1103475376321282056) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424627) (lf 118757993938976) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7231862348606289805445) (lf 1116978478823964700) (lf 972886383511928902) (lf 7231862348606289805445)) (node (lf 97318390292621) (lf 1026940568519524376) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 119852807913530) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 6493884492663606050824) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 1026920777309929483) (lf 11879456909) (lf 11879456909)) (node (lf 819754100241744018) (lf 8265123215508996046876) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 66526426882073) (lf 1026930672914825288) (lf 66526426882073) (lf 66526426882073)) (node (lf 3482023) (lf 8191147077034557440008) (lf 3482023) (lf 3482023))) (node (node (lf 846763051944411276) (lf 119856096297044) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356162593) (lf 8486529189186280128556) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025179297) (lf 8412724221582542372950) (lf 123710025179297) (lf 123710025179297)) (node (lf 3547567) (lf 12349243412) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436579) (lf 1117024658043895920) (lf 125906229436579) (lf 125906229436579)) (node (lf 127007486189767) (lf 9150620987438333214772) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068057160) (lf 16442884116) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 123154362793995) (lf 118759067680816) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 106507) (lf 1116987274648551468) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 8043555121041219354652) (lf 3288719399) (lf 3288719399)) (node (lf 16175079569) (lf 1117015860944044090) (lf 16175079569) (lf 16175079569)) (node (lf 16712130775) (lf 87970057289736) (lf 16712130775) (lf 16712130775))) (node (node (lf 29138736029715) (lf 123154362794042) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638307680295) (lf 7379508371979579588652) (lf 34638307680295) (lf 34638307680295)) (node (lf 123159866687688) (lf 9150566955237920948296) (lf 123159866687688) (lf 123159866687688)) (node (lf 3260687) (lf 8191264170624869285896) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749209) (lf 981902375571374166) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557105825) (lf 981883680853540916) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789603) (lf 8486529214475047567450) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 7969687075554907602964) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912192639614982) (lf 1008900880973791256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 8043681236124437119030) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726117) (lf 1103489671180615706) (lf 15906726117) (lf 15906726117)) (node (lf 109960223064088) (lf 6272613645666841002010) (lf 109960223064088) (lf 109960223064088))))) (node (node (node (node (lf 1597575) (lf 136348770959384) (lf 7010528450110397169700) (lf 1597575)) (node (lf 101166882275492) (lf 125351036928024) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698504387) (lf 8486484158687564480566) (lf 14698504387) (lf 14698504387)) (node (lf 131407411994831) (lf 1103490771766001706) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 139275) (lf 1008905279020367883) (lf 139275) (lf 139275)) (node (lf 62126769446929) (lf 900805692213379100) (lf 62126769446929) (lf 62126769446929)) (node (lf 5704818709) (lf 1026926274868314176) (lf 5704818709) (lf 5704818709)) (node (lf 1941693) (lf 7453178234893030866952) (lf 1941693) (lf 1941693))) (node (node (lf 1261056276323049480) (lf 1008911878707740736) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12953526453) (lf 8043681230626878980140) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1080981565829988436) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 828747003226963980) (lf 3440941) (lf 3440941))) (node (node (lf 1008911880453062800) (lf 1117012562409111563) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235326147) (lf 9150485879449511854132) (lf 15235326147) (lf 15235326147)) (node (lf 7449927751) (lf 9150621013826612281444) (lf 7449927751) (lf 7449927751)) (node (lf 3391851) (lf 8191237155624174780436) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 963856091493089308) (lf 891813892698193962) (lf 2483200005)) (node (lf 1053937981793255562) (lf 117653516222488) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 900825483422728250) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 1103512763743715396) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 100064618299446) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 8855337961075482624028) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568621101254) (lf 9150593972437638709312) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 17249018097) (lf 7305658325498614562824) (lf 17249018097) (lf 17249018097))) (node (node (lf 18143888187405) (lf 1026930675263766600) (lf 18143888187405) (lf 18143888187405)) (node (lf 864795044384964764) (lf 9150548925446248644652) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 122610245099727) (lf 1117018059967332436) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359035) (lf 7305676342096147333132) (lf 3359035) (lf 3359035))) (node (node (lf 8338730055520019054755) (lf 1117018059967332363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 9150566944242804670516) (lf 15369543813) (lf 15369543813)) (node (lf 8121016421) (lf 1103490769484300296) (lf 8121016421) (lf 8121016421)) (node (lf 3408249) (lf 108862657576996) (lf 3408249) (lf 3408249)))) (node (node (node (lf 581639) (lf 94567060160556) (lf 8781650087062056714310) (lf 581639)) (node (lf 97318390243469) (lf 1026943867054456856) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190345) (lf 131948912214074) (lf 15101190345) (lf 15101190345)) (node (lf 2040053) (lf 8781280757807751200776) (lf 2040053) (lf 2040053))) (node (node (lf 1187977) (lf 1080963975187660854) (lf 1187977) (lf 1187977)) (node (lf 169328347856916) (lf 9150566931048665137180) (lf 169328347856916) (lf 169328347856916)) (node (lf 66526426865737) (lf 1117002666804412488) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 909828288926007304) (lf 3178761) (lf 3178761))) (node (node (lf 4228128799) (lf 125353386082388) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 9150620983040286703660) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101272225) (lf 8634103164865969160278) (lf 15101272225) (lf 15101272225)) (node (lf 3227975) (lf 111060607123476) (lf 3227975) (lf 3227975))) (node (node (lf 12148056197) (lf 864776894657298456) (lf 12148056197) (lf 12148056197)) (node (lf 8486430125394151096454) (lf 900819985864540214) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1630363545429098538) (lf 1103489670777962516) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 85763786211339) (lf 13557497930) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1155211) (lf 819754091852234763) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 7379508363183486566428) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1080990361923141690) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 96766150443016) (lf 2023607) (lf 2023607))) (node (node (lf 46732801155093) (lf 125353654517818) (lf 46732801155093) (lf 46732801155093)) (node (lf 1396180759362289702) (lf 8412526040109193527340) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1794139) (lf 8855446071655795523656) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 5903624713299868942348) (lf 3490073) (lf 3490073))) (node (node (lf 35736342700049) (lf 1035945571099918422) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197630113) (lf 1080962874132086836) (lf 141300197630113) (lf 141300197630113)) (node (lf 15772442819) (lf 8855473103149164445786) (lf 15772442819) (lf 15772442819)) (node (lf 3244383) (lf 6493974571253223391252) (lf 3244383) (lf 3244383))) (node (node (lf 15503515811) (lf 900818886352863256) (lf 15503515811) (lf 15503515811)) (node (lf 119310502125765) (lf 8633977046484216512566) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974509) (lf 1103478676735262756) (lf 1974509) (lf 1974509)) (node (lf 9328820248) (lf 7305631313796454940698) (lf 9328820248) (lf 9328820248)))))))
set_option maxRecDepth 524288 in
private def p28484 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd4a3ddc6db0c8d1ee687e806c8f6f0e7c1ce865c8f670d4c14c871b8d7619f429b86ac8e1b1c3438d4725819a00ec12487248f630ba43d5c051021d0c3e1f384f6860f0c1c32a830e8e4b01dc39246d380ee1b4a37cc05d0df11b3e02e8a7a80bf09dc367400580be001225cc4b909751ea6032910c8f4709f486947918cbe422a036c05b00d901a602d806880d7016c03541f380ba07ca046c0770119023e03b808e845f01ec117412580f204921e6c05f0799022603b8088882f01f420b43cb80be0f2a1e8c05f07a10f3e02f83ce83ef01740fb41f980ba07e220ac07d0829022e03b808a8d1b197c346478d8f861eda39cc7c30e711bf63e186fc8ecf1f0c3c8470d8f761c323abc7cb0ecd1d563ab87548e8f1d5c3a347338eae1cca391c7570e451c063ab87008f171e343c547778f1a1dda3cec7b10f451e4e3d887928da31f44368479b8fa21e723a5c74b0f351e0e3c187aa8f331e0c3cc47818f521e02384c7a90e111b363e686cc8eb31f343ac470b8f9a1c2a323c7b90c8d1b463d98646801b1b4400646cd8d9a003284fc083213d428604190a0a13b197c84e46938cbe1a4a12cc08304b11df632f877ca10f038c84345938cc2164a177c66305dd0bc633182f0840f018c103423f810608fa11bc083046d08e604182388477020c11d5073810641ca11ec08304790f7e03283de80e70184039409d80fe02722c8c6610b21166633085988b2b19842ca45978cc2165a176c66305d90bce33182f285d7198c175468f8cbe1a3a348c65f0d2104b6040812c8263020409843e180ca0f821f1c06507c50f7603283dca1230e84848506380c6418a88dc6bb0d41446630186a0a22f15fc0164f89849e3cbe39887218f621c821bec37d0d42180c18f81ea8d1b13c433b868c9e133cbc09c81371e113cbe797813d1f110a8613c80d306ae0a82838c6c9066a41c288ac55f0331444e0b58557032d0f9603283e48713038c0ce438187121a641c047038f961c0a888c399078141d6041907488170124205510f983e308c2de8c1c83eb01740fa46f780c2443a054c6f70151443e27680728e1f032c387510d81ca1124063510b81ca442622580c68da71b4c04651078552031a882c2ab018d440e2ab84bca2031d6c36f4a7b94f602a23b4c75d0f9a1da2378c05b01521bc43e586df00da000c37c4427810a109a87fc0630512031a87ec6e30e351b3e06884430b461b3a3e7c0a90de21f2c36f806c8d9f0fcc02d86ce8df31be40fa47b58f9e1ed432347278dc61c9a53dca7b03f11d263d487488ecb1d2c3b246d38da602a287dd0f706bd43e637186ee8e831f3c3a050f78ea21f063e187c08edb1f3c3b650f5858e0b7a39fc3590dbb1b7439f50f384120c22878d0c105b943be0c88386a1db0b1c16e50e9889a031a38cc2c721d11bce11780a90de61c62875c171018d1c4e3dd87128dc71eec37150e985ba439e0dc832ca1cb1f4439f50e381c6157c0ce50e180ee092404650df88ca067286cc04521251bb63e686eca1a701ec02e81a521b208bc38887cd0e3129ee86987128ebf06441c5471580ba4362387c15d027202a404586d38de21f2c37546cb94f62a240e28aea800b1c3c38a86cb0da61b7c3b180048deb1bd405446cf81521bc437a86cb0d9e1b7c3af8005800a01b286ec7bb0ebd436e38a87830ec543660d281f48e4b022415086ed0f9a1c9286bc08521ab111c06350d38f761bd2394c6d30e51001600283cc8f5f01a405487af0dbd1c1e3d48706a19b433438750d18f961c3a3adc7cb0eb51bce3e686f2a19f1c1c3d4876a825f020409750cd8f961b7a837c2c720de1ef43e887b2a193020c86450cb8da61c523cfc7cf0f3d1be638a80a90da61be2864c29104751ebe3e586f08daf1b5c3d750c78a2a2c6a858cb390a2a2d2a856c1e1213504ce04081328e7b1ae430b86ae8db71b6c39e41b9a1621cfa0dbc1b7037219725a6d0ad169942ae855873ea18b0b1c861c68905be43063df872d8f9e1cb285ec66321791b563e086d50ea20d6285fc33b0d4142f616682eca177197c35f868e8dbb1b743a650b983020d6a85bc35b216b0bf4859c74d0e6b1f4439a472f8e5e0d6c36a8750a1631f4439550af858a0b7a856c51916611ede3db86468dff19cc35746d98db21bfa855c7d10f7942a632f868c8ee71f443b942bf8f861cba156c2bf055a031a853c0270052160a852c67109a212aa851c64b20ed42861488236853f0a7c0bf835ea13f0a3c11c509d8d6e1a3a12cc1af04b208da84dc663063e0ccc17546938d821a4a84cc6bd212f0cd435050958166030c0cb509380c2036c03941b3817202fc01641b1836206cc32e44b98d0212e4032844f07bd4246032844f07b9423e22b80c6a11b03b424a477d8d861a4a0cfc7cb0ef906660cf80af0331422e2798692a113197c3398690a10f156c842c44b08f112fe25f86530971158e2b186a0a107198c0f08598a103112403283fd07320f7a205c06101be102c03941d783d2075c016507f8cd613a4344507d8c0e193483dc33d0d4141e63269077866e1a8283ac293047541ce0da8236a0e3181c350506f8ad6191a239c45f08e6031a836c66909ae1a22835d06b1a6a13246ad506b899e136c68f50698cd61a22833c6890c7e0b72832c2c906860caa831c1b5051e081a830c29d0495) (ReplayFast.packedGroup 6 0x25aa401c123004200440848f0304560904042807f0106008c9058803225203e40f58993038a3de409c8f009ed70914123813f1ff208547fa4f6780fe020477e8245048e3dac10a8f669e8b091c1218f449efb021404180810a1e143432b85f30d7a1aac1c34f1d80fe020412382431e393cce799824520493da61158f029e4f021404085310a193c0e0418f691e0604e409e8f7c9e073da403f80831e0604dc793520ba416213a90ec19102a9486e07a8156a3af475c7a583691eb1225690d88950fd204043ff489581f603e444a521b8fc220a407f883a9e973d2c77d81391e99475e7a983291e95401633882fca007400c42b851d12e9400e19b807f00420044040831f23ad3c6603f808301023c64801824520094866134887aa42f0abc13452158d7a1ac27c1c3391f05484e3038ffb866a01fc0418ffaa4231804137520f84560cc42ef8ff78f3a1d127b4c07f0106020478d8ff7027e3da2906c03122e310fc8b8520b8246266289dc085010644ea7fdc2af04dd3e0e0ec82709e5319ac9054f059e0a3e0c09e8f289edb1d0439b4f1f80fe02047fd8f1f027e3db2905c2fd0d121b6c3e451998cc64662904c0850102480285fc663217d42de33582c9068642da903c07f01020552902c6770d21480e29b85649e0b04dc09c8f049e6304f479852018916150428851ff837606f432e51fda362109a8fdc0e123f305a406351f781c205ac06351f588aa0f8a129c28704a647ce0d78236a3e305a4145836d06a547be1ad90678e9e1d4439687c120cd47b60238072a3bf477c6a451eb8b9a172468651e98b86171c2df8d06a3cf360428a8d44a3cb14546c24cf18a2a33c23d9c1690f6606728f1c56b0b15478602a912aa3bf14546c150f7a1ee41a2117c677045d477603284be8603115435642f985f218fc18043a589620e9435685a707bd476e2818414a3b316bc10351d7821e055a117c4ef045d022687c8088a3ab180c2c851d381060a4406351d18bf217b28e7c28b06a5473636686e0a3973a3c2ed8e88a393015401651c78d761ab2117c6c12151068e13a81a3048608ba8e2c4450b3e0f328d5c44f2355470e7b08f6309623d728e0c2cd06760bb28dfc16d05220d4a8dec2bf0ea146ee04d8158a37344cc1c551b7864a1df28dac1d905d546ce36186a0a363122c285411381d204b2086c113002604328d7c65f0d7e423a12cc29304b146b62fa86a0a3570e841ef51a98d7e1a828d3c2e10c86162a8d2d0a90ca2164a8d1c73305b9468632c8596a33f1a14260519d8d8e0aec31d519b8666078417946c58d8a1a828ccc3330d41465e19982eca32b108c28751938e860afc87a51898ae617aa8c0c1910709269e2118508932f15dc01649678d8e0aec1c547d98f7e1a223bdc66122311de636386a08a0b141416f45e18aee15d401645058c7e1a22197c32f0d7646044d3432fa302269c2f089970a621f641979181134e17844cb85310a0a1dec3a3807900f61de48c486b28fb346044d385e1132e14c43ec807512cd45de32985088ef314143bc879d22ed1416282918108d6269a8c8c61b0c32463e23b80c6a317186c06350f7a1ee0d6a4e1c18f0312031a282d181134e14143ec8075065e17844b3899693030a741264967884614348c5850892071c843a2450580f201f428f85310a6e265c4c084830a090cbe481832f0ca614244cb85e18a2a259a197c9c300f201f403d86b10d5a0d0430485e10f4a1d1c19749039386240c35886ad08a2273614c86289207199433e8673130227344b384c90d121efc3a0879f12054636391824ea317194c358816d0d5a0a64310917b88da031a481c07d00f6178c321917b120546261a0832f865e240a8c3c2c7066146160d78238a30701f403d9178a30314644b3517f8f821e828bec2af070545ee03c807b066145de03e807b0c1218448bb51798ad6178a8bbc5e1138545d622886288deb01743b190dd21961bd400381f4a2e70e641ff83dca2e30e4c1f9916f879a4406880806ca21305ac0719108a2db04fc044516b806e03441fc806ca2d315e42f5408d819a0232035c03707da0f34880806aa2cf0a3431b9165889a18a229fc53f22c7122c28451618c0e10f28afc0ef02594576245852d0a11023601e808ca25317dc89440f1825a04bc0788508a2b7026c0aa51178b02445a1d1c3a5074619728acc43506ed455e19d82eaa19b43340fa5155a23e0caa1bbc37f06ee1a828a9c44907bd4546225840f08f1453e30c86aca29b194434743cf879e07da8a5c2cd05d5156e2ad819c86e70dcc35051498cfa1aec29b86b0a28f191c36d82fca28b17fc31a86a0a28717e42f85141a1660d6289fc5730b2144f62fa913b8c2217ba89cc6bd0d5d44de0b88352a26b1ae43505133851605c4885508f8bfe1a82386c171211d07260d1822f0e1a0722898c10b022603ac175512f871e0f2a896c613018d44ae3db83c0a11f0a6484751298ae617c21e7d0db079d449e163832aa24b43b40dc832a9e93168c7a4512388920f72890c2dd0e5a099e3a7835884cb099c13286a086d70dac350511f8e8e191a88ec02703d5443608281cf005929ee53d8352a1fb036404e50d38cc6197c193508b86a619f453dc2990d591f4622483e484db19f4356426984da1a7c13447cd8bf21a823e5c3b90c06428c2c847c38532)) (q (ReplayFast.packedGroup 6 0x19cc7b388850d1a154c3c2c0610036003c087921501fe3982346c673017602b47b3819d0aa6018473b4553a13a0c743398f670646130c03180610d1a1e1440287f30fd6154c3f347858986427419186731ece0c74346878723861e14278893d118e1e24445478f8e5a0b7a3c3c06300c222444ac88c9122e154e2a982c50f0e1e3c396875505ba0d7c0e08f5f853608823c2c01b001e043c05d80ad033a1e147adc0ff1e991e1644b889d10fa11f42a9878521491a368e1801b001e4274191810f017602b43398f67033a1adc05f8065019e485490d868d2442487408a8f5d1ec610242a68f5b006e45c40368f5f0dc2141c21686ed1df63d2c0455221a43a019403181151ea2487e2d18f5ca43724f43fb81811225470e00d800f213a0c8c08780bb015a19cc7b3819d09860f9c27b921b242a470c90ec5191009470e08a83f32385486e03283f31f691e2616280ff0aa60b7c15f8788a42f019403186170b711f767e687dc8f171e2c2a947ed91de220407f87eca42b1fec4ac8181122d484e0328fdca3434684175520b80c60b341865205900a475e28c87faa34f146446451a380ca018c8a7c5710b6d4276339909c8f0b1dcc3c2513b80c60d24183511984ee1be2002c00503e942ce859835a81ab010c06a8072a1df06cc1ef50cd88aa0f7a860c5790be5409635c914ea013187c2bc85b0a007039c09e81249ff319fc3574fd187521972144c28904ae06d411c453f883614fa6b2c4ed23ba11ca60bc15502b203a40994985930a1c6c8a486670cd6305c4c286651e4e122c29b91b10e364574228914902da0a64260806522f5305e14c8c170a2a303c4b7896d1fa2350a60bc299184635fc4cd899d1fa1261635d86670cd219ac3328c17130626146b28ff91aa614c435886ad069e3f427fcc6690a2a347a7fac79b0e553f463128fcf86a245ea543ca871f9e279c07f8ac89f9f03e40808a44950f281454380fb17491f763ee87fb02021f9a7e6cfcd104a03fc41b4fcd81f603e44484fa78c2e3e9633d86ac91831a1432e47d18d92425a3b7c7d10821162e1d7876f09421904322858b11820b7a3b7c76f0ee21e4c39991a69efb19fc1a492149ef3122c28491ab09813dae34f869721dd3d9e192884484b315cc89482590bd53cee211843c9e3f15c42c84f1d8d0a12da4abc60b0ada177247fc33d0c0e026c13743bd876a0ef401648f98cea211244dc69111360adc486833506fa01fc04182af03ba09bc47f86970b9216f4488898d12091e568d1879491e71cb4170489b8d2201fc041921690db0afc16e484f90061a420f3c07f010618140f38270900701fc04182af03b209a23f2c1d905e51a4634887e511f220fc4014823a19a01b23f2c51911e51a4644d883f0fca1a44411851d10d91a461be86c9107e255c348884f0456020c7e54691810a00940088083225219cc424869109e620ec41a83c1075e3f6a4abc37d0d9220fc4ab812321120084008810b0abe3c7a4abcf270a3a255a3f2c89b0fca3c7479389a09e3b20fc28b885691371f9444d8f1b936214644ba473d8cf61cf278cc3410d5d3c3619982ea9e0b092479d4f01810a020428649ab8ce61a3a4c6c6750d1d226e1be8673108b1b0c347481389de48123f2c7e510260df444d88450a3a256c28b8f2712ad2116423883b0a2a3c9c42248dd8bea44ea44dc83f12b6201c27183370d0e01fc01080110102055c0878663113626ac2fc882c9137256c041822b208213e49048515131921be35e91189027204c04280810a32144c3ff895720fe4824286850f0f7a254428f847b0ee6429242dc1e10b251f9643687e50a3a208a3f2c83f0a3221ba1bec32520060df444d921310ba0c7c42d87e5059219ac43688cd89c603fc86148c18f261cc244dc37d064a400c03f808310c60adc48685c9055e23fc441c1dd04d10ade19a807f01060adc90847f180fe02040ab437d864a400c1be87f1118120fe19b807f01024872416c6bd0d411fc618f87f1100720c428e88f28fe3220c16287f100fe020419b9207032223e483f87bf0e5a486c16f437d864a400c1be880290271464466437d863e0cdc903837906d20644409807f01060df4788882984923f221bec31f066e481c1bc83690322204c0418fb90482004401181eb0cc20cdc1be920690270904042807f0022020c011822b10520ca47a288131e6520a61158241010a004404180231e3a3c64409c1eb225223744588813135643b4860907e90070c7c192900310060de41b4882900420044084807f0106020444a91d6905301fc0418081105a20a4164883f11360cc478d90090e8609244b5c2bf21d9226e12080850022020c011822b1e3a213c78c912903d520fe3f080b50156065c0428083229220fc26b896b04560ca44279129113525ae0558085010602047e78fcd222614347e885031089226e414824100fe0044041802303d621240e28f33203d200e18f8325200602140418803105a20a433582c9113625ac1158329109e44a442481c521da1cac39a82fc92d700840088109010622547a9489b810a020c040889b2252213c1158fa6913720a41208011004602040f58849038a3e92401c02100220c7c084807f01023c0c4018f671ed63c32401c31f004200440848f03045601fc19481231e0a0d9c1b0896b1006226a4b5cf7d0a3a) (ReplayFast.packedGroup 6 0x39fc0698277223212a425380a90d9e0b2c0d486470e121b6c0c2835705f93bbe21a92249ddb157c32f84fc9dd3193432484c09dab142c2134ebf8e2207d22aec55d0d4139b603c807700f602f405d8061003600747368e4d1caa08dc19e812c9cdb01e403e8061029210b474f4639827e04dc79243d18c723ffc1e8463987ce39b477c87790c7139b631c83d100ca0f9c736877909653af614e835e8ef302fc05690530abe1de423c4e6f842a164a736c3e700ca3be436946398c7248ea407c0bd01760d4a0a4c0bb0036052409646d387f238e231cc63907a2007c08a80cf0066019403486e10dda053478a463987a2019421b83f91fd10f4603280611d0d053609f814c85cf01ec0d286cc829b032c045409d8bfe164a00fc3e7017e02b40328061003e3cb404e847920be48fc9128e6f00c201943bc8ea300c63afc0a692430c663bd42d0806500c616d431d89a5101e1b1c91b414d8c72490a069c5a304ee034c37a83d10012002c88c409d9e5a007c0a6806500c20274173855f1d450b9e03083eb0abe3a8204ecf2d003e0194030809d1f423b7204ecebd1e5a007c0a682e700ca018491f8e6d1dd239bc03280610aba1b4c72c84390d423bb404e46d38aba0584065803d242a02f4032806100b2007430385f9085608e47778ecd088209f43698245048e3b5410a8eac9cdb007c7968061248a0fac73652459d7a007c0a682e70a3e0f9c00d800f021e0ba42d1832309f63bac2ca92452483019403186810b6d48fe030801b001e198c0878db0a44b018490dc3eb1d093af6796801f00ca018c0308ebf07d63af2796c3f91e59414e2af905e9e5b019400f83f31fd10dee2fe8f1e803f0fdc0a682e70a3e0f9c00f801b001e3cb41bd4edb80c2058473b4e678eda12821bdce671db50dce1bd83729e5b492c1e0923f021e1a2c17484fb1dd6164a778c22b20c93bae03286570ca2130276dc14d07ce3b6c2ae923f00ca3d7276dc3e707ee05340328f5d09fa1a2c91f43f787ee484a738c7710e660b8a1fbc3f324350fc632d865509810fa61f48edd07ee414a1f4c3f107d23b6a2acc6690d1105360a683f31ffe053603280611e5a0b9c28f91dd07ce053491280611d150536173806500c215647788dc30a3e39c40a683eb24823baa2acc2e70a3e39c40a683e70ab23be4920c4352235053634c814d0ac939c603280611ce10dd636486a106ea1592738ce6f07de39c282ec06107de3a2a796cedd07de3b82259c3f907f64172173c4b307e60b9a776c01b001e0ce49204e73834a1be2173ceed00ca0b9c7f6471584fa1c52173c3fb0965053600d800f05ce053408444b39dda019403084b31ce63bce7968ef0813b02b4007809c9ce712cc2acc06500c20fbc1fa8ee8896712cc7398eed1de6156421a9242a4830cf40844fa3866a09ca77cc01f001e19841e04ef380ca018477c83ef1de53bb62598e7307ce0194030801f001e49042aa855d1de60fac7d18eeca49b006c0078663021d485690a86a0a48312cc2aa9240a497007c00786030781490603283f31fdd48fe00f800f1f470f0430192429f430fac76d4f2d87d63baa259c4b307ce154c4d792410b8e2692757c7bf0e5a42ba739c4b31cce01840328e6f1f460f9c05f80ad07f63e842aa8553135e11e42e38e911349399e1f980611cc1069e0d481a70da11e2636887bc89670f9c030854f247e154c7968eaf1ce213d40308e7100c6399c73980651cde0f9c00f800f09660fac2d18e6d0782468c3c45245a496272a757cf2d0a9e154c91f83e700ca018475784fd1de148de0c089269e5b153c7964eaf8aa648dc91f9245249a0f9c2a984fd00c2006c3d88eaea49b154c91f83e700c213f47705245838248fc1f380bf015a018c0308479248a18dc11052498ae2164a922c3e720be02fc05684790382018c03092450c72088c1f3855309fa4922925c5c70b9a26ca924c06124921a841f78dc2a493018c03285b500c20b9c159924909ca3a2a924c1c100ca272c43b83c70b26261c923c6570ca212f2922c0630382018411052438036003c08790bf0215490605f80ad1d2211e291fc3f307ce154c27e8fff87f601947f647799ffe46ec3bc45b98e5a0b8a2dac5b90ca216d27ffc0bb015a0672796c553246d02760a7809c9e473c8c7ff813d1e593c8e09f81371e4548f6283843102a148ee0328fb4a473108c2f5523789ca13644b8521783424462748c67b242d39963b484149cc70e4c20a4e4f8176006c099487790ee22e40e289bc9c93393c7328e490272398a727d2371c9e04f47485237827e04dc7265235817602b40ce921ca4671cbc87a516f863a4272001c00b000645ba918c5fd0b2148be1d887590dc126b64b68519135948b63618325135548ae33c831b108948a630286a0a2430b14890406b871e01aa393c7270545489e0318fc6a44b4894913897b09ce24d2913c4d109aa24f2912c8050fee133440052218ce64882911c5f90c51154e339855324431adc854521da386486e0308e80a42b006c007810b0676043a8e1cfb1022a3d5a8ddc0bb015a067419b8196a0bf02fc05685ff08f13d8e191810e8fe7168c2d0905e8f1314644b2478792f614644a645538aa648123c2c00f003a180c30381ea8d1b0cf48dd45538d1a154c84e86731ece0c8c3c381810f0a22723c3d09d0646))) (q (q (ReplayFast.packedGroup 6 0x300a970c2c50cd60bea96fcc9d09ca321a96ecc0709be2fe296dc5190a2a32b296cca65147a136452552d5815602e423c4ba397462ed42898ba08fef007c3fb51d9a3b22242963c5131a55417e96a905f258e292c0658d20a5ab4b6c96c92d4a5b7346469b84d319a94b6626484df19c52e8e5da8ba2a5af144c4a952d59a02131c6ae4a5d94ba1454525493d927a146486752d38ada182c2ef52d1870a08541c352cf82d2054a966c5cf17314b2e5ec85cf17354b265ca85cf178d4b1e27484cf09ca28c2903c0ab016a06749035267a4ce10f2962c6970d5d44d633085fd22694b0e105868ea58306341c352bf8d0608142b885b2a57b16dc2d992bb88aa0f7290dc60324350b8e171871e95cb1d3c1af4acd95ca146428d8acc95cb34cc28e8ae4a56f4adc95cc5190a2634a295bd29f1a651dd63968774a4ff1adc93f4da19b4217242e78d049b4336842e68d10a56b0a740e29120a567182431d52b1858a430a957c57703a2164a956c1ff0afa06fa955c5171741348e6028513180d2b1e69185130a2e2b1a691cd230a362b12940c29b2501494e9298c9aa55334b42898d36a54f34942898d2ea54b145465a52a388fe4a8623e8d5495af147456b47838f061d8a94fc5150a3235c256bc5150a322b5a94ec05507814a6e16287b50fb135d628c85151ae92ed628a851917694a66324864b0b612a5628c8a94a52f0b1433786d0a52b146c69b49978b32164c1df8996a5270aec1c152918a362e8a947c68306194a362b8868324e94a2e28c8cbea51314646cb528781fe2782574c51915d14a160e290f1a1e241a2555c51915552a1628c8a84a5071afc33c528182ea0d7a882c2bd220919e633c831d0d1d49fe33986aca4fb2ce493dc1c51fa30b1416e43a7874e3f4293cc4c909b6355a93bc609233949d610285b68b070ea42c152739b1a13146b152718d0216c2937c47f08fa353a49ec01f127943c616290f0a4db19f432e526b82fa05e452f519b866a466a2dcc5b90d1149a62e485cd1739499e223842682f705ec55652658b92172c689526386320c1a930c3352365497e1a190f6a4bb1adc839525b803e2522489c01f1225178e2b685e2a4b31d040909186a4af00a400b810ea4ab04840aa52538a263272928c469018d493e1028308a497197c36086a0a48b12340165243a1f61a2291fc6bb1f4948ee35e86aca44b11441499224a46f19ec2dd4e858c123a12912c23f0056109a727c6671c9e255a911c4db09be33f290dc3b91e3d485e0718478a21b0abc88642e3857e0b8a82ec4dd20b916e62dc87bea42b123c32e5203891e467a8ded1bd06bd47ee28a8d6ca353197c8d451eb8c921a828f4c2b504e546ce32f91b2a3b3146444e51bba30e06e4876511f8ada447a2f1c78d0f42178a8cdc2af04e53abe7579068a31b1e343d0518982ce031a8bfc5c71b0d45b600f888aa27307742cc511983ba164a886c1dd04e505ee0bd8a2aa1c3007c41950cf803e24c20dac1b5051e08fa84fc4030b6941ce33986b0a0bf136426d84c519d9417626c84c51461414e2678a3e8803100411044b5856209ca1d2c4b507493d160ef910c9e673d1479946cf8cd21b3a01dc03b21c10b9e02e82e689670fcc25942598d3e0962801c5bf23d5400614591fa9fff1aec9014fa7852e47627d0c31f23351e4636087909db71af476d4f6b8bee46220f3c33903cd204e36088129e631ae47d346ff8d6e1bfa796c28f20e5013602681ea9e4b01e403d91869df3115c14980c68963114c25891729deb0d047b548a58d1e42a42d985b108a612c48b9820b0b29227e8c181c5231a1e92446c89f111a17fc45a86030b96229244fc465113e14644494eef913214544494edb86923fe2742c3411ff139e633e91389cdb004c01483c09c9f45fc3444d038cb216da51cc5730bee164a425c0d100051ece32d830c8ef30da43d942a184860a82002c451052617a431440038006001225bc67d0916150425b470f8a8246c2381c6bb0d611b6e2e485c318f11b3e264847d095918e631c8f31200118ce520851713c510562e585c50b9e367a1fbca3d0b8628e21e8c5bd0b96172468742cb9a1247a4681411382de044a0d4c57d005906161cc9122829b06d484f41498bf215fc21085ea81a706b410340cb8996134426b8d36815302a44ac84cf129902a626d84c912f500e605f80bd0bfe488a00fc3d1003e0fcc82e401f80c20f441f3801f07e636cc3bc8e76803f0f441f9801f00c2032c725813f02ea00e405483d101ea0f9c05f80ad02b2417c23c806100c639ec6d980650d4218cc2da85a31095032e1e88061086e486a01cc3d107d602a48dd806107a2007c05e806300b200741f98e7b1cee39b474284370852392c7448039087e0e4c0a686eb0eae105420b84ff0bb2393c73a870f04fa08fc73e40a987a20fcc2aa855f00c20f4400f8db31cee3a3476d8eef0aba032c73680a91c95032e2218061086e0524742842d1cea0e3c74480e7026e140c20a90cf024902a60308db307a23bbc2ae855f0aaa3a3476d8e770a9e007c05d801b0072032c09f83eb1d0a02a4120833d22da04b43758e750e0610a480185031d1102a603080631cf60f442d184431b660fdc05e80ad015239e40d092170df239fc1428373058218dc74740a980c2018c73d83d10b46110c1fb8059042a) (ReplayFast.packedGroup 6 0x43c07f85530a3e1f5c05d80ad00ca018c0308e611eba0fcc2d18443134a19d49c585b727c623e44d185670af23bac304891f033a48d44d4897b1e9a0c74253816102fe234c378933104fa1e8499253e98d723fe29f3c2c906860bea9f2d2dd0cb20c429c5c57100ca018c9c553e380ca018c2da53e1894602a44b884c5135d4f7e8ff823ea21b0cd48865307813645824b3c33312cd2b5e19d9306958f2b5c56352258bd2489201dc0cd00753cee2fc8f3aa0e71adc83941d58c0a0752452c675114946f68de90f4856b0ad415380c6a7bb15ec1ee50738ce61ab414c9072a7b7011403951b5867246d29ecc67b0c4e1aba9ebc6bb0ac94f568b386b2a7a717f49e8d3430e794f3e2c892af07794f3619c86a08fb319a43ec53cb81c643a29e4c16914f54f1e0c99222a78b0b1c9e1c0f92185462e30c918aa783106c28451f7851a47da911c34d0696031a42dc57110b534ce9118cdb09ca34ca8f4c09123d14efe027805302a14ef603f808508793bce04080850a1d12ce2598ef2a73f12f49cf84baa7770c2c1058310a77311042818e62a72b0b4c9ca53b78bfa0efc97853b58d06081495e4577822a39fa0fec6590ca20c2a0dfc57703a207f40df45ad8b5a19729d9c3370322056296ec6830b6d417696e905c83ab15dc0ea8592a76305640aa80e90f554e8e029810ea61705a40a841e98d0a4c2a0ebc1e903ad409e19d815902aa0414813424b8456092a8d8c52d23614df68e18e80a42b3fd42ef503584860d62814c6812429409e040802ca0473cb49be50218a322d5280ec69902b13cd679a9027048a4082782d0351e0a407280fcf33206e3cf4124901e9e8f02149d14f418d3218ea79bcf3720723d1c12390289e6f3cdc12182491e813cde79b824520454ebe5c1851517092c5e58a8519162d4c0e3299302a6fb16d49be9090a71304a49c448c18916230278ec4fd1e394eb61438236a75708ac19553a980aa16429d3c1af04794e960b68132a7470e6c0165397a72e313426f8c58a72f136c9cb53a19ec24e6674581151f6d4b7696e84e527311cbe39782dc83af0cec0eb539f88a60f7a9cec2cd11814a869a892a11a594e6e093850aa7332fcc5fc84db1805075e0eb92d9020a0bb2945d28b194d1e6e3cd85dea72f139462353958d0a48529c9c5f10c2a08da9c8c5930cb215d42bb82f125cb041401652e39642136c58d52d9859e0b4401642d385a60b540164a35946a28bc2748cd4946b138c26d8a3489cf4b9496c84e71a6d4b7e342848f05aa197282ed2e31821136682e8c97194e136465f505da5be137c26d8c8c899b4174266538f824e143a9c6c51518dd03ae07580ed0cb902ce05980c303394e2e33a85b6a23315cc2fd9118a713124c2854bc9975a14645e44a2783ba09c23e8c5fb0fa1288e9c48a2309c2131c51353899932321c26a8a249447288c2658c88a70f1ea42db537b89ae292251ed37b147a13842658ceca70b352c53984cb1ad54e0e28a8cf4947f137c2758a3e965700849ae49f39656132427189f296572cac26b89f0a7034e0426f84c919c14e0668b84d319a54dfe21586a0a6fb1a042d9537b9a42292c26a8cde947b28f42638a54a6f32ce459f84cb13f94dde2df85c917a9219e00f8866a6eb2d7c0e28bd6a6e7070410e537187320f825cfcbdd0b962e7a9b7c56b0bb94db611291ed043d4dae2e08daa92cf0c7c4b353698a2a2ea29b3c51517794d969a482eaa6c711fc23e8ca8a6c314dc798535f8a2a2efa9aec011021e1fc20c7c6c10a6e063c8a4458b81fe162a3bccb63038a2f720c7c4ef102615940c78778a6b715949acc46509f54d5e33a93558d8213cc854535389e648828c8c6bb23221ab29a8c47f090634829a7c46d08b6031a9a6c4e914894c062678d1a83531a0432e857b035115f62be93009a4f146469352938d8e4a4a3cac79523c54bae16292eaa69719a43358c12a693073c0ef802ca68f1a0c102857b07aa16da9a2cd8d0a3234fa9a1c6b90c2e3cc4899863aa6831d5c375533f8a921ab294dc66b2535293627184c914994b060c08fb6855b186c15692c1018d1dd616f87750955363e47c8d8ea67b35cc28a8d34a6772d0428a8b2ea673025c0ac5337853a3f5a99ac5191a754cce16280ff05bd4cc616286710f194cbe28c8d28a23b014488e48f9864a23e2383c29d0e0d4cb63a78ebca657144c994c51916594bae0e292eaa64f00ac0138494a64b15ac2ef42e3838a0b8c12753239af6145469e52e78a324b9a98dc51926354b1e28c92c6a6431cb437d531f8a322ea298ec5450836143298dc5131a49494622c9250a6330c8c84e531787460f9298ac15302aa4c4e025810ea623102491844cd899a33442688a2ea6134c2467184cb14694ae695c8d3289cf139c66f48a58ae22292987c67b0d5d4c360f08594a617123432e5309898e138452644cd899a139c51f5307820e07a417850898d1e422433b84f6a60b147c1a0925ca607122c95e530183fe16da97fc20d08214bf61ec9270a5f7147c35852f58d064bd297cc5fd24914bde2fe8598a5eb0f642db470783020d7a006c70700194bce0248220a5e3078c2cc52e5a5ca4b62977c4db09be138c51a52ed89ca34c2975cf8905b94aa628a8519183535d66ba92a8a5d30ee42c852e78a26334a972c4dd09c23402971cc2f09b2)) (q (ReplayFast.packedGroup 6 0x142a3c7c0ff0f1d1c9e068872700d91fb614b80d28fb701540f547d5864607843ea82eb0d3e1a648a685928fab195432c868f0d2e164a3e7c57b07b616da3c5c65b0caa12ea3c0c78113ee136c4f8478796722d5426e89fc8f0313a42718b2e8ec327cc9bc474d8bf246ca37ec5790b65184e22386130bd51a9e23790ea8a430ccc29045518666078429045238b5e1042290c313229512a602a8f46894f15048b144898452091c79a443384ee212a1e4ccb706e3146464f423b82ce020407190d480b7016c3e7415d887e0e4c1e5412581ce057409241bd847608dc0de85ea86cb0dc41b286a0872f04547aa42db8ae617b20fbc6110c7507ce1a3874e834f18442f640a985364dca04fc78703e6488417b809f099e134440d409f813e0bd40f98fe1064e1af40318fc700c23a2c0328fed034e0b1405482f703ee1ac47f9834106ce148c7eb8f290fb6017a0fbc06103e6069c17b801b001e147c08789a923ae4e8483681750f161f1a0d3c1f3013e19c417a80a905ee1f9c2688fe1244222e4193906d0f7a1cd43b981a70a3e429423e889083e7027c17b84f912b2481435b80a90aa6147c358834105ee148433882c505fa1cdc39687410a320bd42f28953215e02a435b85530a3e1ac47e687ed068202f405d81ef06a6048419b81570a1a10cc8d941a78d7a1ac41a0888105920bf207ec34125f502960f5822081430344036409f85ee02ec056809f0a3e154c050819d09f2475c030801b001e13443c040a185ee469c18c913a813f0bdc04f8f7d234d027e35382f70aa20bdc24486a7015a02ec0ce80651f6a129c25480611cee3ec417b92050ec225643ea84d1003e01643f990b90ea21d3437e81a7023603f407b809f00da1b7c86881f303ee02941e489a2813f069c0308e7700ca3ed402c80a1013e03440f98faf0e2208543668fa9072e0b6c36847f38682497427c47d580c63eaa3b0c2f709a202ec05687d50ec221f47be874911091f563ea8f7d117d1f5617b84d1017602b4030801b001e06743c0c10f27411d8617b84d11fc202a405d80ad00c21d843c0819d27321f54960892c8fab19a4862478180c21af47be86b111c60da4334939921891d863b08325063a230a3b0c2f7017602b41aa8749833a4b02353c2f70aa61a9c40d84cf09f23fca353c2f709a23fcc2a984f88bcb006c007810e82cb144c17b40a98ce605942f2867d015117960b2867d27c2261a0b2c67302ca25ea2d2c48905ed14ae0e0822082cb19fc17b895905ee469c17b85190cca059434487bf0e5a3f440e087c90eaa018c030852b0b3b3d7c1ac452b868623ba0b2c2f702ca122628c8916868f1d040f7416582ca0bdc4d291d90cfa02a405d80bf0a9a0d1c1cac5190a3620da1a3c67b0cfe1af432483370d420d1c46c85ff0c06237c2de88d4868f192419b86bd0d421a9c332867b0d121efc3968653068e143c09083950c0e217c942860311f50e563a08651230e08a428c85f30c0e180c4349285045626da1a3c3370826141c2ff834721ea03d42198156868f0e5448041658cca269417b91d90cf619fc33e80a90d121efc3a086bd02ca192432983470a12142c4c584130bfe04842f286b3068207bc48088bf072b242472789070bf617dc42f928511f50d1e1a383370a26146c42043478cca19ec33f86890f7a1cd41a383410d521994032851311a2265416287f305f50d1e35e867b0c921acc01c86a083e3040485741ef858e0cb20b2d1d9134a19f42ce80a90cfe233c162867b12fe0d5433286891e521efc3de872d0e6a0bfc0f881ef02ca16944d7416582ca007c3ea8059135e110c1ca83cb0eba1d843a48781068e14ac87a90ed091200fc36649af803e24d432880651fda16fc2e1897d2622260a2cec67b0a3e0bdc290859d135e26524cdc5d90c51167617b89a5099e4764332899b0d121ef439a8773095a167416282ff0b4b169494d459d8cca133c34487bd0ee612b478b859d0da13c5e33f82c7117d179605f80bd0bca18a24cdc2f70a42269428f84a7135e019417b84cf1fda194400f89390b7e170c4c79311133526be35e86490ca61424285842b131526a64c393e112e2006c007881b021e13e407f8f60934b19cc4bd498b8176006c3508337025925ee17b851912e1256628c889091ef146417bc2f712f6256447b891f8cfa0194479c48b11e5234e34288d291ef14544c548f38a821302469c315241522762b985f725d1201633f920a8e4b018c32c8651061918d616386d085ef18d417b84a309f10bde31a89af00ca0bdc7f684a301510bde4d4801f134a18d44d7866900c2201426b8e8b05ee3edc9d080cf0e4a0c7c174891f1f8241b40bb80350f7a01b43b986df12b2067c23e85150956110c294472580c218d44d7880509ae26944d482f7273219a444e90c3058e23da17bc805017602b40ce8369032e0d5418f831906f23f9c44e88d31fae0bdc14187251ec203fc4ac4725826a05d407a814b02363c5c37d872511e526a631a89af094602a47f049a580c618d44d784a3100a135c27c8fc693474734036463580c6006c0078635100a25644d18323113a043c07f8f509347018c31a8fc28faf13c48ee4635900a018c03087d7113a0c8c11181d900c6018411280bd015a01947ee85a3134a19d49f188f90d1e18d416047d785b2227400d800f12b2) (ReplayFast.packedGroup 6 0x14ae8b7852b0c1a276439e9403139d1e0e1068f048c1b14ac8b78911138219fc03f80830b7a273c7eb87e913aa086c10c8315063209a4483892f10f608ac14e901a8a5745bc04280812806273c10285b525ba1aac32b85110503268428a897482c70a040b1852b22de500a295d16f139d0a060b18e87016e008c1038085010614ac3c18eb51d821eb4762843f0726167c140860d136a27143d3913d21ba27242e583cc8f07021404185a3136a230c73e8e891d1e09f421f83930bb618343c191c49187021404185cb139223744e291cb1cf914ae46185a3136a273c2d188db016e008c1038085010614ac73e8e89087e0e4c5aa83cc8a5742741f585cb13920c8c46e88ab138a0b143ca86370a55230e05b8023040e39ea450c51512651eb675a85db1d891d761c9843f07d639941e6448981063b220b1c67b02c612243ae87ad0fd21d8c444c6bd0d2221d619a917c8ec71d8c49747e9840a16dc32c83088f5b19ec1be892f0ec608149f2437d86320df23aed09d0eba4974910873d05b202d401080ab00fe004404087ad26ae06740878151112a39823d6c55525a9122639e867b091242741918325016a02ac45388b71112172c4479357033a22843f481811ced122645e848910060c7c7fe8690891324bc3b1831509111d8e48888e706863a0a244c2cd016e02ac10291b5058208920b1cfd702c642744ea808501063b2476f84890bb63b92244c163010a3b7c0408e9b213a1aac78088c31341058e0b184890ebb0c6c1be46f990ea2744115890c891302dc05a831d06a5058e7eb859b1d0e021403f8075010602044e089d50ad6397c30486ab0c2e27642e5875d1d3e396c76785dd1dee1e7c0b184430f5a1224760827d034a1be4066862e8913021403f80830416083c24492188ebb3f5c4ea8e5f0d563c044d0859b00fe10fc1c983cd0eba1d8c37690cb1d2e1c5472685031cba3b0c105820f1d6200ec76b4e4d80fe020474a8e4d0416083c749803b1d313a5e042808301023a5c76885032809397e03f80830b6a082c107826910f6501c72f85db1cab395475482491d8d397e72f8ed904923acaa03c08500fe020c72d84891d9d3f5e33d85791fad3b9e1948ee6a80b14344d05403938217042de894b08ce27624cbc603132d5006015802905ad2a96a008aa50a322a82a00c51b0a3a31622bbc0290922143c2bb8508a7ff327428d8aa695d32ba456853fd8a36146456453fba7f6145c28a8aa0a7f72a8c297c51d18ad106e20d852f0a110a9e153934ea7f3020c0429128a7ef0ce40ec826a84db150413653f588264dba9f9c0db23d94dde15b8690a4eb192c32483d924e92f2e9bb8bcb0b862f3a9f8d0ff0b654fbe8a4871b1ffe0a649e893caa7d706442b252e98d360eb421e49518a92409224dc95127d64ba424d8a34a7db147455d449b92a211ac24d52e98cc2137c97453eb8936197c23584e6a5f7012488852c18cc2444224dd2c109364766330865f23b14b06330849b258217342e78d3ca5d313ac2e68a44a583198466b85c919b9476669f8d4b0b96337a4a8c4c312a2198432f866325824ba423393e325f647629f1c6610cbe4cc29e8c6490c9a05ac25d5395a72a270c0c485351ac94e5691786950aca14e423952e98cc24e5427193d108e24ba453393e18b8629a29e8c4e309b64de42df8a5ea72b19849278471271616fc9a68d2ea71734c42748a46a5f74bec5e885bd17b94de626d84e314c12a3656880ff15194ba692785c90b7e4ba29b9c4db09c6298a998cd3f1a9616f46a252fb8cc2197c8ec80ff14e616f453552e989c629b2960c6490c9a0f6425e52718556186c31d524f8cc2493c2e185c91a71493e33092359a7a16fc6a1522f8c92193403284bca4172bcc2de8af492a3197c4a8849b1a41254624d86610d36346c4a8894d0b9216fc68f93d11a3947de2718a4ea3b3197c3318a6f01fe2f5a8ebc68306214736163822b0661461e2fa8611230d469e2fe91878d6e3c8431d514d863e4a4a7a8c8f90d6e19e433d85790c3a3ddc7a886af040644da8a5c0eb005943ae10290db8c3a15e433d85b2a1ab1af419a834922f93ff6166924e8227143c08985089e33182478c4ff387b218749384fd78c3a16c27e6c61d1db53e8e0ee86051f453f1e0ee86050b25229635b88a524fd3f069ca802c9f17115c8fb4f778c3a49fa7afc67d0a961ac27aac327043d3d4633d861d0b653cd634f81549e5717245754f21a4fe44cc37f4f178c061662785c31522953c1e30791689dc7020c14993ca9d7f41442d1902e9cd3359c53784cb1a89393e20f83aa96ab436c38a4aaf806e0e4491789f7819201b24f9c62908ae1ac24dbc293047d0f8e22483e2935f41941a1873e93531af491186b0934b038c2b249a3934604f409b8f2a93473c8409f8ffc92b32564783498b9e163ddc09c8f8a92b33e1c09c8f72920f270443d81c5117923be74081191fc1238e19b815491ab47fc11b48d182da03c2461c5031dc522fe8ff90a0910b0ff40c24881872610fc1e6432d85920cb22bbc16f02590e5e1cb85771cd10b9e13e82e690fb00ac01482d70f6d21a619e85fb2495217e57189e903022aba425cabb0b962bc237ac045021d002e22783a107c9002637a83cd0012002c37c48418bfa467216dc5f705b5017602e82fe85cf0b9c75f47f38a62)))) (q (q (q (ReplayFast.packedGroup 6 0xce40ec875c856f239c48880b701561a4443d8907125e0d0c30b89d905820a747e9427f92220c541668205236a16d496e8225044621ec30485670af20a6c0e089d5027b092c115879b0e3902960b1827f06d202944978319027a1a0c1a487e8827b058c13f82b710f622f41b480a5125e2444163831900ce004401189cf0f060aec11381c103d64fe442089d50c1215b41158349241e177c94987a10f4a0cdc15f872310ae0b8409e824e8f07058c13f89cf056e21ec0418911017202dc042807f13b216f42e289c112964fe44ea86290c1608ac8258f43155e0ee482342b786d2058c13f80a5125e0c64033807f055e0adc7d1822513b2270410285bd139d0296052846b02c609fc78d45d78062175c4fb874b0dd114ae2b6807f0106093479f871d0b3e1e6a052c35506d2058c13f8067017202dc055808313b214ac43d82c1053a02944e785bd13824fe44ea86290c16268481d40a58022008c3418205229e0292295c16304fe27641aa83690a5627042de89cf040a230c96e452b8c0a0774295924910c91d7630382708a0308ac4d7448980fe020c908436982c609fc45e80670042004440f848910ae042407c875d0a021e0c1b48f568f0701fc0408f4a8ebb00440108109016a02ac193819526f912260b1827f11ce02d405b8329125e0c9c48883530eb90ca619b8b2a84ff02d4010916f065248b405b80ab00220d4c3c18109032a2254042807f00ea02042448efd1eea3dbc7b98f65019200c413f815f07e610fc02d4783804201fc00880810f050ca603f80210022020419487838f061f8608781508f0748b405a80ab033a1b0433c89d10f051f5624192968f0748842ab925c865348b405a80ab032a2254910801100420424042807f01020ca44ac8f0907e61e0c3fc84f30ffe146440347838f060fcc3ea891509e6246c28c89208fab02dc03f802302f23bfc7c080c900620c748b8859b0b46081c7bd43298022008408487e10f060ca44184783864a470a194c0b7016a45bc1a9848906523d62244c0831ea51036301878282c710340b184890cf24a0c34b86c10f074b543b1c3b9277912260b188630a561f549fc808313aa273c43d8489122208ac49488db0bfa217410c840b0b3112260b188630a5621ec9fc89d5122208ac3c18763041612223c1c07f0106084c3c148db8faa273c0b193f913aa02e405b80830c52276430588db2091218e3ea840d02c64fe405c80b70106218c91582bb055e27544e789110c52276443d822b0c163b4c824821111b7168c816486391b6058c20688630faa2194159887b139e4fe44ea80830412085c49489a18456244246dc163081a218c3ea88650bfa164c461c6571de60a02432c863139e02dc05582c113b218140ee85c50b320ee44a54863816e02ac03f80830cf24a0c34b8699144e0b0242ed02b0b4640fa3eac40d251a058a206c163081a1f542b8885d1f8e1a4242ec571016e02d41a98fc7016e02ac39e82c08fab10340b193f9016e01fc0418023040e26844da8b55120e340c10a88db0faa24a4726824710ba218c46188649c9b3ab42d18ea692533b342d18eb491b7241c041890511b624a44e2887104560d0c7654d0382c610344d080b70046081c84e89cf1d72168c76e4b558d2226d60b18605081a4fe405c80b7016a01fc041910d1f8e0774159865104e218a434c83530d5d268603f8083136a18148868fc703ba086c32882710d321a3c4d049b5842e086c05b80ab0d220b042fe85930ca242ec4d0c0b7016a0d4c011820711ce24bc48889cf06863afa4c4c6590b29256679189588fab39642d18e52881b10340b1852b120d1e8e30185928ec701fc0418e550ec639441218e568ec709141238eaa881b058c3d1840d0faa1d8a461c8c30686168c75d47d582c610343ea48c3810602047668ee71d3922262b886750b6e4b0c92447d58dfe497484e92210ce64fe405c80b70042008c3ea82d71112082c8a786290bfa1554461858f2779230e330865d262212bc27b4889816e008c11082070a23180c924440d881a1442441c2190b251036301840c8f4f084c2db440d8d6e02ac008909d043201cc8d2840d0b311e8e03f80830d22181419a826e8a234fe44ea88e7016e020c0118501125e14ac43d8511040e083497c89d9053a24441a1822b206d144628088e70a22273c2b8867b0b6d14ae03f8083110514061be888882c702dc01181630a561e9c4e088e70a02273c10385bd13b21e8c4c493770a2324bc288807f01063afc10c88c29313276405b80b506a60adc48347a38f4e270428089cf0b7a276405b8023040e02d447382bb043624bc28883531d7d14461a189108a031e9c47385110a02086c444892f12221d761a18fd88a031e9c4e085110e7a27642cd88e7010a01fc04180811312090413489110382086410681d905923f7c44488bd125e0b741a1873120a2402c81e902f0f2614043ae91e30f452626473807f010621ec4888691125e0d0c14e9037209e08647994511816a02dc288835311370abc348451193823f5c4ea856b0cf60d044738085010226d42da85b70d56195c28884c113422624241867113a2226c164914693a302dc05a8352936b01fc041820d04d2241e05b80b50d220d4a461c269203e21ea3d6c6551a051e9e05580112442103c039452b8a56058a306c6c72331) (ReplayFast.packedGroup 6 0x33ba23ac98f0e3619a43338d510cd6304c95f8d4f0cca1aec35786ad0a7a25e44bb853b069e031c2e68ce108ea17244e44ae9867a054a557c3d914ab08142da4a4d8c0e24ba51ac33903b23c2a513c333059a148418990f3070527461a49148932b1474554498f8cd2199c3358019131e272430b861b0c32307c6b789951aa245241a8918e931f19a4333866b0cca17242e789d1131e33bc6a68c1b1ada0f64102914e931f19942e4898f0b9e19ac513853d0e060d449a58bf707b213b425f498fa346263a513c6250c4e00648bd49d999a6275628e8ab493a3006460f8d6f1aa233cc29b914905320d446b249c9930a35ca4e2c54b233d27064e080fb01fe2a2a4e0cacf01f22eaa4d5c0fb01fe2a0a065c0cb1356138c2748d18936b4de49c549b18d2e1a7c1c149ab8196357406584dd1a41262e4c58a651496131452a49a1866e05624cccfe11eae045c740498b93162934521498b89b6414a4b7c6c9066e46024b1cbd30b862f623ffc27d0ffd23be4778fb092b70b149e1493b9e5e0b72497c663279924a6162878f0f7e41b2490c4232285246e574851d2529245634b90fd087904f6305856d0279244630281dd2491243614c91f8920b0cdc1c348db82da4c2a1e8c28d0c6e0b02165c2cb20060f4468a48c387320f7245ec46712850a8e13a82a2915741c423c400387e6000a453c5730b2d22861f991c4911f039444746f18bd226da000c0010de122562f38ed48b5b17e48b445a98b5216b2447c28d21d121ee31b8478800f0a140034871852e115431448238d0e13f23dbc7b723910a8e12182a28fff01ec73940078b421ffc000c001000e208a432d19303dd218e19e90a090bb440c26044e789ce216e51a92ef09d61394521485785d642f4028810a90a3138c2748d2e909b180415993f6909314544f2484781a6089a41ac11702323d32418c831048e090c78948319e1e09147dd478782ce142a3c0c7810f0d207e24589a690331a1425d480d8d723d7a403c38f2389200e29d90248fff0a1437847f98ff216842d18e428ff3385c2cf8e128fd305bc079404f809e4b0237ec60f0df91f864f48acb01fe2a223cdc0df27b51d8e163878e8ebb466419b810c8df34b9c66a45d799b2145467945538a2a0f969738cee856f488446e8611230e49fc28f85550aa50a0615d8226814b08141124021a7f2266200cc01907ca0adc052890d0b9e170c476921b1209006600c82b700420a020f3c22b01570a744d7401980320f9405581e7014a0adc9fc86f90b86175c31cc60310b5175e03f808102a221344e28f6910e10066055801887cb0adc05283e5056e02ac052807f010200640a886390eba172442485d710191d7603f80810032054440c85d710a11be603f808102a2214437c8f028c7302944b785c912c50ade05582b68baf0064343807f0102138c05a8f27241213e2295d06921564192194c07f01063e0a05ac63913150086055807f0042004404082d9016a1f840b142b780fe020400c815102c7058c28e851b08d6256a0b1c83b0a3211ac42340b585b202ac05280b50b9e170c0b182b700fe008400880810fc10ade15b851d0a3624cc232895a856f20d490d884c82c7029405a85c905b202ac03f802100220204087896302a2147442440b581560b6403f802100220204087896f02a2147442840ab82c602ac29580ab02c602942e485cf06520adc05a43298652228449d43298c061d8a140c0a5116e17242e785c3114e223c90d88aa816b02944ce85c9132502ae14080b5015611ac0ce8329032d0a0605a80ab050206742358163014a0f9405a80ab0502065419d819d0cc60d96301911a85030d942ff828102c602941f2c3e50b9214ae4ce851512dd0d9642782810626198c0b180a523320d943638307040a0f942df85c913910f964c982b78a2a258a140c551109d058e0b180b501563c9c0cb41639e4e0204042850f0cb6194c05a80210156067419b935d10061a4418983490615006600c807f004a008400880230216409c08740a582c63c6c0528011004a008c010828121de02e41f284f124410a060b1867511f20a0415b868f02c602ac1408011016a23e40ce807f010205440108f62856f1a649034281850202e401280a507ba058c042808124022b1a140c0a50806488213fc247048a3e3a0b1c0a5017200940b1822f07ba4d5c1f2419b8c0e41ea0b1cf270501029605282b70e46058c05282b704fe273c49785512805058e05282b704fe1c8c4e7940302c6029413f82b706aa1c8c3ae89b112220c5416691b510f6273c03380b50156020c2c293f903c22754113915704560a6c4328857033614ac315817d0bae0fcc809475d814a058c13f82b706aa1c8c18a80670eba0784113846b10c91d7613f89cf138216f423589d88e470c5484e42b7814a0adc98c8910856f029442782b7263224ba15bc27f016e008c10380a5016a0d541a982b72632239c1a18fc50b463f9215bc0b7014a0d5413f8023040e058c03380ab139e0c8c111822503b20b0435f89aa84ff029498c859b014a058c033807f0106244413f88e7056e16d41b487230d2221ec483892f06861e0c4ea822b0eba3cf23c1c085010643023aec03101920214041904522e2410a391c07f010607648da820f04d10da632a86590b610ade0b18067014a09fc03f8083056e)) (q (ReplayFast.packedGroup 6 0x246a773c67f0a621c0a554c91115e51e2e09081f282271a6434f82b303ba28e431d869f03ba44e40ea8112837342bc0dc8ed8860319f41cc830107bd141630e916883e707cc1ad426d8a0a09b419e8ac68a0b0cd434c850509861e2c5504aa383ba0acc97b863b03aa28e4089c43702252a8633e85370d624f247ff48198a722062546c07f04d11e2e342850509860cf419a86990a6e159441d80c302d2206425f878b06221234102846507bd2a0628a8ade948305e456749958a2a26524f1c5171935269629b908a907726940ca85648a0b0cf434c83350a0a14dc4d28565032a05a47af4505951a13b4277826d067a0ce441d89e30a3a14141a091488a0b14145208a4b143628bc091853703de1d0c15f90f50b8e1f842e78f31149114160bc80f90a0a279628b8d2c8a0b0d6c3a787510e5a1f0428249e38a3a2e3c5d685370b9e171c5d58f31174d20ee136833d067220ec4d5ca830a2a2a0241dc33909de0cf427690e1151a09b434c89ab15422b44558883b0cfa14dc35686b1058e0a641a089e513c61a243df87c90e5a1d043aa82dd06560d640e0822905363ca4134844d152203641a880c693c7278c33387e11e62173c4e049e5a18a199c5658f310b9e26124d5c54f0a2a2b7c4f28aa308ea26ac8624a8d84da0cf419c8335151a1a649d7851d1936289462080f90cfa14dc35882c7024643d41a090e6951b2aa428a8aa684db0cf419a826c93db27b454680fb01f22eb24f6ca4b13da04045064ee598be170c62e4ed986860cb25cfd269173d09b634c85410e1e19f4358826d1db12a1628e8a849daf4a445404ed58a3a291a555c48b1dad2a265e1851b1511169e9ff851d15550e966cc84dd1a9509b6342848b0d3a1a642a0826d0d623b541a78edf0a1211442f3919f074a169c23386289daf3b5c2844edf8916150433e84ba9dbb084c1884ed982da29ea516ca63145a05f44f54ed7891612e276ac48b0a821c3c33e86b124da05b48af43018a920c02098c0ef02613b1e0718ec692ef07844bb4ed3a45e4fba2bbc41f0aed156e0b5855a8c2717d43094ed1866e47a25ecc65717b12f365e6873c9cc710fc731487b81ca21ea767c6c927d522be30388ae96ab1ae45aa48718b5e21c21e8c0e507a13b2e18c90d493ef493c9f147cf806227da09bc6810f9d049609b8124834f17d40d34e978d763a5a764c5f7227d254633e89509d8717d478342ad8d8e0ab2756c33b27212f6e2fa939297b312449814bcd9d224d0a5e2c0d122e128fe331939c947b28fc51e4789908e08921b7c559058e1e221b1c36306de1a825ddc2930bd24612403c3eb100d1ece32987b297633cc472c873c97530d0c4b14b9b868240125c5c31916fb1af47564b6f8a8a4092504c6752492082c8a741ab83564c7c5e2496385924012458c6c9066e46e44b741ab97761aec0d548af877244e2456c20524c51bce33a857124924b0c95e429f8cea42a213ac661245106ae76584c308d62f6445688af1162258c5ed84f324ba41cc2778b9b14122ea41a08bb108fa4d3c0ad8351069a2dbc5c58b7d0ce20b2417e87370e761ce43a087b50eee1d4483281ab095a0a7c1ac8275078a0a74379496392c62dbc33f86b10d5a0a641a8846b115e22c423992ca92c711ac7658963176213b496549639d96130c83487bd0ee6258c3678ba892c73b2c764846b17b2130c83487bd0e6a0f0c76183410d5217244b182f9179a07b48a74ecd86860cb409b90f69d9711ac7618565134a22bc4588ec71d9649fc5ed4ecb916222bc4d285651d8e3b267d2846b12c53b1e226890c9d8b135c7f04ec3a4ba394c4b18bda9d834524486871a9d7f0d3c7fc4bbb8a624da45dd4ebb8a6249fa43dc44d10f53ae621186970be217bc32b86a30a1103c6078850c9d6b3ad4063854713513ad62a286212475150e2a1939a9d6719fc1864113936e09a2025c4230226124c085805300963cea521c6c9233128fe52184d3147d290e52184d709c63342521ca2f099228c2266c4cd2612335452184d51a311bce03d86f29063014c1e04829905220c47884eb181c20672170c2c705c1087610e82e7852a081a0d2c1a505cd289e1a48a269d5b39ec3584eab8a3629d2453c5f7114d3aa616487b4903f150440f4ea79242195c8ca4e9fa64a25ac3d044cf899e156274ec2b907153a6e630851918ed19b66a585191b31191e2b4866d0c8d3a66911880d23153a5e33d853b1d2b18943564e9387723c5a73dc6bd070a0e0c7c586ae9ce704b4098816f0a11399619d924a9cbf014c92b83c09053021c41888291f7139761d183dc9cb70054013810a9cb30a5489b4e57804e00ac4cb83c09cab014c89547e18fc2395407d8101140d395652380f9174d394e33d86b094f729ec35844418882476a0aed10102b9394611592d29c9b03b49224e438bbe3fdc1954e178b2244fc2ba92668dbb03e408d9321215d105633e86b90d5d0d761a190650dba0d72165c2cb082a35942e685c71b39359620a8d651b4914ce299939a9c2717e491c4d658b0a10549b54d4d805608dc11e82930291340e211913c983740342c49016982717842ca4bd38bfe1b125aac6110d5d272635c9270931f4f3c95785e1077a4bc24c4c615225925e619c92d905e125de4c490ac88eb11d43338d6f131e19ac60d92bf1ada19a46a68aaf0b9a) (ReplayFast.packedGroup 6 0xc00384d1068a16942ad881b0f8b06047af455b800602ec871806500c6156a345c34500061a2c27682f70a360d14001868b09da0bdc28c88368d170d1400180070d161d2426888528e93000c34384f908ca0d12345c68b0a3a1fea345c0bb015a06542d2816500ca018c0bc851d12ca156e7d585a31f690d1600184c3000e007c2d287f7068a0c5419188c71292156c8708179129a43da2cec42b0a11156e00383450646198c001833b0ab62f4c27e455b800e007c0b28943068a0c8c4a485c312890d160b28007003e250c0018345064e433c27e84fb0a2a1a1449c852d1ef10d168b687f7003e006c007916f118e433c08782c5266603fc39587350cde019490f82fe82cb000c0038165068a496c8b786750d16433c00f80bb0a32145417b893909e314c453d44d186461f5a1a2cf5f068a000c003854f013e0c8c27c434582ca000c27884ed12f505961a280031d22007c33d91a302ca24fc4be84ed11ee257a0b2c1650b92260c27689ac82cb007c49a9241123e3bac49c853702c90d160038003098615643e487550f7e1cb4748867b23460d141a0880f09a207042ad85c912120c5487688b28ab723ec18a90ed114513462d2806300c216721a2c67b23463a4426185590f7a1dcc33484a30d0e13e4381851f068a257c2e4896c868b11f4255400389a2019403189b3117a19ec2db92472346000c1a2801f0b923dcc49f4345803e02ec0568945102a260c1a284d721be3eda1abc5c910110d160ba85a5102a06049eb82f6800713440328063136622f433d85b5003e02b4030855b0d560d141ab8945082210a4001434580c601942db9247068a3edc7ba882a868b20544c184d71f6d000e032806313663d9445e867b0b6e491c26887ad23ae16940308357102a237c4c1817f09ae489c7f38ff11d163fb41a2843f00050d5e03280630b6e491c3d691d7119e16d4304882b0b4a3dd434487c50dae18bc1ab8fe689a3019403189b30cf616dc9239221003e252440d898709a2488440d85a5017602b47bd874905ed3dee910801f08ca2522268c4d11ebd3dd626b8f6f89921fea7b4c1e1147126ce7b288bd24420184032801f128610444e383b9125a26ca45ecf65003e3a4445e4f65a4423d947b489bd003e25247b789d708e23dd27b7c59b12593d9603280611eca3dba7bac0bb015a067417b85a500ca018c40d8971030213747ba4f6f9ed2488492d4f698b7e3dbc2e18f689ee717944af4f6f9ede1fdc23892049edf169405d80ad00ca3dbc867847105ee067427481811ee6489a7bad00f1ee7168c80c4f6f88d623da7b4c01f00ca01844a289b91ecb0ee42084f63868640d4832495380ca0184208494d868623aa497c5c3136524b62e485bd139524ae19e809b0c0e09ca491c33d0c0a492a433c6d70c5d20ae2e491a312f9201635d930e8fa720ac28e88c8800f001c49187fa8bcb14647af40a984ae0b0202fd1dd0a3214dc17b4007800e02ec030801b001e043c4cc90e326f9001e054909d0b4a219c49585e5000e2014464400780c223bc26190690f8a1b5c497892d2426110c3e9806300c23f0c47783e709f211c47408fb112da033c0bb805f000e18ba497c06111de130c83487bd0ee619ac7f1892d09f225342988953090612aa496c4ed123e4b5c17b45e590ce0184477909d125a179427c492d90ce018447780a909da23da495d09d12e2248e2f288f690cf02ec056819d0bcb1194054456389c6135c4a640a9a13a16940548563219e23dc867925b003e019403087f711de138c27d85e50f7e1d0428a8939236214b4245812111d6467c76c88c68bcb007c8348805118d158e05485e5124502a684e925b0b4a02ec05687f7033a06540ba801f219e138c49588c720d202a43e4916d0eaa198c19d856310ce3af45e989448ac70cec33186070ac524ae03183070e4a0d0400f806500c60d6c3a887c125ba1a243338942924701849be87f6815319ac34487bf0e5a018c03082c505ba02a492147d789e213cc04f45a58b4a1f5c84e892c8faf1f5c491892a922f018c03082229227180449745a58b4a24ac3ebc467122516963eb89170a6216927afc46505ed1f5e4898923125a19cc3eb832326aa027a493c06500c615e430e92369247170c493867b00ca018c2e4914f124524767098657134d245e48e8515122d233e334866b119d3d663388cec9ea7488c5be48d58bd617c414988d49e9b18744524f4b8772475274cc1c11d2520361a8880c882b3a6491184149e8700a400d8ef71e8a3c2a6d6c69b0d2a18ea6d0cda11b4649946d64f3f8102462279ec511078135be91d8352931735bc28a8d3083d307a47e040cb8196262a78dc4831935153678d854c9e671aec9ec4f2f8cba3c8e249849100593c6e35d86ae9e271aec3818ec70ac913168358d991ad613146a54f118a3a352a2c0c5fb0b0208cc2f64f0f80da1f3c0198efa8fcb0ce43f24f0989924dea079c49301e53be60418ef89e0f02bc06184789e0b0184022914a93d727044f58101141509fe13f8efa9e072d7c5b185bd16b53c063578f8b0d6104c68af8131017615dc96c4eff8066033c08a80689dfb039423c4e7b9efa0d241898e7a83ef1ae40fb4ef7862a4702554c33d155211ac48d4aa9867a2bd477b8ac11552172c5774aa9867a3bdc5608af50b8a2aa277bc33d08ca))) (q (q (ReplayFast.packedGroup 6 0x488b40bd800214c47938f13015b14c48e340a980024d92053c5f503ed028e27d809f8cfa3de2032c69f0eb9018e30e8fa480c3108c2fc89a70a1a41e4249812c80bf14c49eb40598bf61a8201cc6730d6e00ce9cd8a7a803f19ec72986ad0682182419586430bbd00762bc861d0bda1a5c7d2401b82960432007c001020e4b92003c0e521fd00060008007064a4274003c007001e000402f83370036007c000801d249a027c21a836280371af49684007813e017c00f8039000200749268007057606440a1837706260bdc21784f924024c6c96385c91ae9003e007800100360074087831f122d007602c801d0066007c000805f066e027c0ac843b06e5016600e8001013e0aec90e881b102a0d5c01cc01f0772001a00ec033000e000402f809f00ca018c1bc836d06fe064400e91970f5a42fc18980391cf213e200ec01f000e0ee4000809f06f20abc0318061001e00741424033813e0004157806300c2003c00e86630cc207ac0198379044500ce0078663013e0004157801d0cc207ac031806100660d9c11140338002007c02f833702b210c4019401f8002017c19b809f0036003c00f831f06f20d9c0878159087210b41b9803380ca018c03080591be2378c6eb8def1b6637ac03e843f019e00cc08a815f0f5e0a0c6f3401f800e0f9c04f8001055e02f4032806300c2007400f80a71f7a3f747e18e811fb60e3c2d180370152249c11c8fcb0e2a1c5c86887650dbe0f34051806c8153027c0e589ca814f070448b401f814e130c007801b021e001c02f809f00020abc0318061003a088c0e081eb003e48741bf87ca803f000440d87e721e2007a053c953000f027c00082bb017e3bf400387f6803f44ec3f5400780be496c0fc80010322018400d800f243a23bc07a810f098613ec0b084a3003e484c86788c720d214543df87c712721db436c852d023a001a02fc0010036003c054805f063e02b4053881a815b000402f80ad013e0aec40a810903c20d5a084c00100be0c7c199801b001e042c17940ad8152006c007805f00020c7c053c10b000202b4030919713324874889816480bf029c05487fb033a017a053c09f0002003c00d8109015201843ee819d13320f3c1bc80a6833b0e5417b84ed033902a61e58063001e006c1f8810901520184219822281530f2c24083f1000244ec400866901510f2e24083f100020c6446783cb01531fac05487e7058a1f7486143cb8902000418c88cf013e0de4007801b07e204243e98061079620f444b895b01f2029a1e5c3cb104a24a441b43cb89ae256c1e54481801e006c1f88109013e0004157881b10a622e407c843324b63a4c43b8f4e8867027c00082af001e007410a81eb0f0a4874330837687e3027c00082bb00ca018c18f83f11f42465c3d6843313ae24b44de4433813e000418f833307e20bcc0318065232e1eb40e543f18036003c08543cf800201844cc837927410c4e000806500c24564208428583d6088a0e5c1e100020aec14281cb125e0a162df85c9138d072e00082bb03c226e204fc06300c208940e5809f0bca25c204fc06100c608840e58285013e0c4c23281ca8627130c0e0800106320bdc28c889121e2232204fc06100c60884032841108ca027c9178785003a0ee418987da8797147444843458bf2290a189d09900010a16000806300c20c7c11242778bf246620b0c72502c1072e92d81cb03f3000400f90cf06320c7c3fb88c71116138c33580ff218a23aa0e5c93d000205fc0cec01f12621474419417f8d920cdc3af417781fe43120b2c06507e10586000806306261ecc51f411f8bfe183208ecfe302c2046a003c54f1fc6110c00340bb858a1dd2054c5631ede2002053c8351cc100260e08a38800300043a484d08007119427c400180020d1400184ed2409001e28a85250efe437489783cb09021282000c5a500021f141a240018006018c00080bb0ab500062d284d1068a059400184c303960004003818105ee13b44bf89650ab219a423e87bd0ee61b3c22184aa800f000405180a7001205940e585a509a2000c261801f000e1f1c36c811b006601b436f90d103f242dc480400782ca13441a28003098602ec056801b001e1564834897f11b213b44698965033a043c7ad88a8800300240e584d10006130c003801f017602b4032800101520bdc0ce8fb508663ebc10a8fa9034204742ac907f079d047687d85a48153072c004800102ca169426883450006130c00f84ed12fe25942ac86690f7a1dcc3678433248500062d284d1068a059400184c3003e06040bf817705ee0004276828304ee25fc36a85588013072c2d284d1068a059400184c300ca018474380a903020bdc276897f12ca1564334847d0f921ef43808773023a12ac07a8443001102a6268834502ca000c26180bb015a018408f8e770e0206743e484ed0ab225fa004c0611b66019474381cb0d16007c2d280bd015a00740ba817f02ee00243ff828304ee0a1473e8e831cfe3a3c4319145015205620e5c06500c2072c2d18e86839716943eb817f000e019400d8115039600d42d18f5d0f623efa0e5c01f00da1b8438584d1000e019400d800f0b7e168c7ae810f05b21ec47df81a103951f5e00180bb00ca168c3eb455ba1c63eaa268c007000605941a2855b09a11f5e8718fb489a313444e5455b868a) (ReplayFast.packedGroup 6 0x335c01982b70372047466a835d0d4d0f3e3538cd486bb337464386b70cbe066c58d829d06ba336c1e78433171d0f3e35b865f03362c6c1158c8719ba0a741e7435d884617e428285bd19b1047601c8cdd190e00cc35b82b7037219cc2988703068228bc08e8ab102f214fc66d85e7171e293458d829d04560d7421745e782f203e4919453f8a6204b208ec0330ce606e429887031d7641cc01c8cdd190e1adc15b89330cbe066c58d829d023a336c11589af085d0476000811d0c423f3a18bc1210e1d00e6019922d0071042679386128073042401c82f78a3a146455b4039837200cc08482f7213a1464671848b0a820c7401c42f780660424251814a84cf108c2864109806642740198673037214c43818341017a13bc35b82b7021228ec675851d157e0c5c5ce82c70f1e1cdc33c89631801042601981b90ce602f415b82f70a621c0c1a084ef0d6e14742de810915662aec23e8f770cf22af4547856b0592258c33887ba821319cc05e85310e060d042778ebb0c121adc32f819b062e1be429f810901fe179c87a8267163904264f78679053a04241e68a0e8df32c4c5c08c91058e3ddc649856b0d9f08ac72145e7800219cc2988703068241cc793853f058e1e3c39b874f12c60d649a7829d06a22c0a29fc6b715ee2e6414e8f770cf206ac2808b64862f14c433987030d6e42fc18b8a7b02da10ac28642f78ce614c43818341017a13bc35b865f1a0e323c6728a370a3a2ae40cd8b23053a42741ac874f0ea21ce44b18bfb062e1d8c5cb4033856e06e429f85e719be00cc17b853106e50bde66f82f706e50dde303909885ef00047be8c0305921af44a5846d05ee190c687856908b6488c4d488ab0d66194c59486090fe6269c090920f1a2500ce66f803306e71464680403399be00cc28e8ac0806700042988cdf12960ddc64b8c0305920d0c0198b29023a344c2b5822b06e6390c23e86090e3633b208ec531084604744d3850d1242194c8df870286e715ac115837280671aec298819b20fa192401945e783721b3c66e86f90bce1b3c66e853f056e06e436c80011efa300416486bd128e11b417b86431a1a15a422d89a9244622ac32986b3164e1fcc4d386090242483c68845e78d9e33740dc85e70df314c436c45e7856e1b3c66e81b90a7e179c36cc51919fd1b561ac8229053623fa2f3c5e70986132405e867d19d5179e0008c95128e1b54600867f015a1c0c14c85e68dab261483487bf0e823b64832812104521fcc753847b1a2215ac75446cf8b9214fa1bfc67f06fd1a9e28d8ab08d170d0c832835904520a6c14e88ff164114fe0dc8cd70a7e179466b89410a6211b4321851d1572028c7674643800219ec74b89a88a7f335c2f28001056e14fc5cb81b919ae2504298851d15720ddc35d8531058e34245fd866b059619ec72980bd14f6130c0b690c30a1a03d421688da8a7f335c29f85e58a3233e229fc0010cc6323c0dc8d0719ae250415b85310d762934591829d0a3a2ae419d87cd1a0a08ac4d78bfb06ef19fc05680bd0e0613ec14c83510a7e45ea15bc377188e11ac15b437786ee311c47681b90bca0adc309c0010a6241cc92e834d269d17966298377188e06e415b8c3f0cbe1adc2988ebb24ba18241a0851d153e066c586829d0bc9179e1a8934e8bcb30fc2adc35910ce1d4a1bbcc4f03720ddc62a8c47056e14c479885bf18a10dde1bb8c5485ef0004324864d0a62106c23692230e050ade28c8c4c8373156c3398f670371072e19b91ae8373156c0e582f719a6311c66b8c87056e2ac498c8b8f0bca048c0dc80f9145d0ade2ff865f0d7242fc0cd8b8f16360adc2f2d28317e50ade93d872b21ca419411582b719b516969cb8c548ac7195432c82cf16aa42840d3455b839617fc17b8cd719be154e49985bf179a3362244cab10a2e334a17bc2f70aa510ee35c819b0c920acc49588ff035e10ec240c23f136e0a44357443b80020cf435c819b0566122447f864b0c9218445aa861304621a9c35643138d72244a17bc46b03970c4c17b8481188e335c0e58b8f19a60fc458d86f90876145c558443b838a0b1c19b924b0a4a336c115886d0e3e1d0c125912705363bd20e5c0011266334c33983210666072c5be8bf306820fc458d86f90592204c3a68cd119b6120c21d448189024e0a292c3370e99134628e8abe89030c4c17b8cf10a2a16f447c8cf2887719c42b5822b22a90fc6303926085ef0c4c35b865f05ee334c6238cdd19ae321c1f88b8f0a2e2ac40cd8b1b053a10ce0e283cd085f19e45f943f1990e1adc6238cd3149a2c6c14e8b1b0a26145c66a8ab11cca17e466d822b079f26bc3918bf285ef0c4c17b93832632197c35b909d0a2a322c5c9851d063a2ad45fb8a3303360d0c9998b1f04cf1cb414e8266879b0d0c89043cb8bf214121cac51513a90e3e398879d26490dfe00083491715067618f8333055e07640ce4377989e1724629437385920cac72187430c121e3438d8f5886cf19fc51343138626337466b85c919bd0d5e303809b04e10c4e678851519ea172467b42f78a2a312a142c0a703f3000433f8ff922661ab20fbc8f919b1072e000867f1cf506763f2822721b20e2a0b2cf130e35058633d861d258a14120a5c4f7244104b621188d10a19047629886570ca214242f380ac821327fc0e28a36817f)) (q (ReplayFast.packedGroup 6 0x1a1c31f82cb127313b434280190ff518fe49c863f1a0e02440f78bcf1a7a137c53480ff130a431463d47fb8a6e1fea49cc347012224d61ec84ed0a6e12fa499c193125f0c6415c8380925b135c2648a448f83147428a8ad8868f02443438019068e0b2c3e0892d26451fee35d87fa925b19fc49647c1868e170c0488687059624bc6bb85c30f8124be33f8019125b14c4381834f06e11f0628a8d38868f18fc6b0820503de2f3c991809110ee1a0c00c8531017a0dc438184c317b20d0463d85590fe61efc09083468ea305dc63d463f8b9e0244267c46500650dfe29e816486e7145463443718a621c0c1a88164812300640488d8b124e170c6c38371125a0f6455786570c4e27143094371812234bc0488d8b0b86361c0f78bc11aae19a452f817718e103ce09480f283df1a0c166831501af081418640918122146469e4091923e024419d85c30b9e006477b8f0b06e602949a380328123024448f833700320dfa048c0910b86029628c8d38812324d40528371123e173c49a8033125e081400c84cf06820d441a780c7126201c404881c104420a6c06b80e106b21d3c3a8872d0e821f0434485190c7e0b7c07a8151024207bc62d4091a3de24f40ba8181053a287c4fc8719067a024492a44cf923e24d426789318a322e92267c5cf006643ac2678903925a0f6455786570c4e271431ec0190c25133e26789030c7a20f63349347040a00640c092430536088403782d323ad18f628c8a44899f08140e08215099e293c6328d5f030243b439887330e5a1e743e4874f0d120d7c75e863d0c5a2cf441e85de899f133c3df872d05ba0b0c8eb49038a32346a052c5cf006624bc8758205003224c449c80a504460d041a8834f0a0e0a6c12981c1018e0ac44998903188924ce49e8b7b03562bfc502822b126524f6833835892730814183490397122c64661822b0496240c893493589b64d32499c181202124c69a382050d0601bc169830c925f0f5c3128a54925b081497a492799f2173c6c5490d921a34e248fd3fd122f2b8428e8d2e92274ff428e8ae0921b1474575490999fe240628c8cdc835312340d448fb971e14545c948f783263a72476c0e902150f3e17b83ce91d7204c56048df8c1e467246ec333229923665f9851917f112e624584b922c5109621285ea897313f425f84b907b646aa0bbc4e302ed234e2ff90be8fbb1b240c88904833b0c7c3f281d9055e067408382270d2e3b440394489832220fc3ee8ece872b0e5424448d197e614545fb48138a3a337a30fc8131561113e30f9009089e45a2467d1ff04791b760bc86dc8d9f0d0c36748c98bfe2f32463c22b264922f635e819c917327cc35745e78686179a3fdc7fb0d5922ce15282b1018d22c60588297115701cc11045498a92031a1b6c6bd06da1fda454c349120e1d22451c53d0c521aca099d3a5026614f438148978cfa152474a4891866e0dfa447c13311c5218e4318cfe9117070407a875510a521de1a78f32817719c405d486786860604859896290c7144c67a43cb88460f2a345c7c90eaa1efc3a08c4d19fe32343458bf890a71a34940892a907b08a447f4357867a0d5a41bd01d14f6236c358483581ba01ca419d4011cb920ae0b68169104b10e479a481b82da4b3a07dc0fb250d205672d82f08ecb0ae43b2481395821324559400180023be2407c0011e7d20260008f529003000479747ff80023c8a3fdc0011e2507a600081e88fef000478047eb80023b023f3c0011d8d1f7600088b08faf000475a47d380022df23e5c00122091f1e0008c128f8b00044bc47b78002395a3d9c0011c9906a600081a88f5f00044c447ad8002435a3c6c0010f6d12a600084a88f0b0004447477f80022432153c001054d178600085e08eeb00049ca47658002441a3b1c00113511d7e00093d28ebb000479047538002469a3a6c0011dc50ad600082b48e930004911472580024f1a391c001279508ee000823a8e2f00048c5470d8002263a385c0011d591c060008f4683af00040eb46f980024b62353c001269d0b4e00082d2855b00041564613800249422f2c0012691154e0008996877b00041de453f8002474a283c001200111ce00089c2882b0004884437380023d1215bc0010e1906e6000910a818f00040634165800211ca016c001005904063008bcc81f7040407d89fe823b0004339853709de059204fc531134d00ce01981b9013e00cc08e846b0295047608e8cd70066337c2ff8552823b00cc1b98001023a00cc2ff81b90d720cdc83c86a11de619245b782b708de105215bc1b900661ae408e85ff066e1a84217843b0c1a11ac15b905f09ea179428c8cfd16422e5411581c51c424e9c705411d806604741b9c46b05ed04760dc82b700661ae42ff843b217e11ac21985e5023a141c1b9411d8d72122c33e8541094e4e6c79891ab0239141e82f851919c633f45ca850708fa19a483745078ab2338a219c5ff0c22108c6818e13037a19441488b54813f1504798809e885f000419b86b90c2217d446e91ad0c92192c5b78b55247617ac9118507031a10b447141f7a2ee02b208ecf1d14f50426000867f0e060d448c840398916452429989a480670adc0dc80330072335c08e810919aa1a9c1f88b1b19ba149466d822b06ba2e3c16381c510da1e8496981f686bb0c8484e411d8072) (ReplayFast.packedGroup 6 0x11741a8834f0c7a0244079885f03a204dc34380cb09f2078c33f89c30606163c186820d096e26622c7c6871366171c1b544b78382198407a87ab24ae03ac2dc83e10b1e19a433384b319cd117633f80f30122078c18193ba86d70fdc51d43038032196446a82d283a30244079861b03a2078c33f88cf0bc20d4416a93ba81f719fc00c83190d7a0d247be80fb11720aec20a838081f7224418c80b10182065c49740f390be024474981371e2e0dac22e871701f60c0c1a488630c3203cc20587ca81f7265c04885930cb21a1c1b58137019613e442f8e9308ba12dc3f480fa8e2f02443018716930719a4333892c8e2f024422e8e9306d61c5c18c85930cb2186442f81370cfe0c4410987cb0fd303cc43147cb8d0e032c27c81992742260a38bc09103fa164a07dc9c301f63e5a30cc0910c0612de04885930b32195c9d180e906d6217c0488e9310c610a4287436b812200642fe84b70c320dac1a887170f96037c247436b8d7219fc35880910bfa027432c8657255e186c9db85e106d61fa4467c01901490dae048861b013a1ae433f86b10cb2195c09b8687019613e43308019021a0dac21d88cf061644d4107814f1e6e02942a3897a930b2c6c2e38b3292f74cac99d4803826e261433486670b9e339a23bc6bb122e19fc00c861b100611dc06348d5876e475242fc0910cfe081409b885f24360e6242fc0910ae24752411c0eb02150e662b8914f07324af225bc6b9003207e431d41e9950a3b5a09bc1e901220ee409b448d936a170c2744137812207a409b897b091a0d441a7863c891f089c1828220891b235433f8301277619648ea43018b2a166432c86970cfe0c4410088b883d3024409b8019104607a435d85370602480c24789a9091a467a247d20308b907a64118091026e1984343801912f613f424781e303a2163c0f482d3073212da247c68709fa123c04844b7896e218a247c3b708ba123c42f445d8c061172411c823132f180c04840fb85b21f842e385c301f63372411c137012200642c885990aea26a4411871b0a6e433490148238122164409b86570aea208c42f461b869e186c9f44137812219842b892df040a04dc30189969387270c2e192cc93872e742e38bd4937b04848e649b98d9241da4dbc1e11e1526ce523851914c126b653185191491263e62f851518d913a69b98d3509d2292246ac6850cc200642b985f714723b244c78fc7255e0e764d484a9073a2352431c8630b86173c2eb486390c6171c4a149a983c6074401649978032492495781e300590dae32c865106210d861b0836a8d8b0cec362498f8cc215cc96f498987e63a9242fc685273d05f642f817902fa29824c3c4df25d9260e4c185c71daa27a24c1c9e10a3a28ba2f0c019005a17841db923088bb00642cc83b70aa50296237845d018d0246048846b014924c668d85151a9d24b668e85151aa1245e33f83510a7a1ac22c3c92d23ee346a26bc515195d0dbe1b78d1d09ae291a1b7c4e309922942054ccc10b8e323a052c931014a25fc019891701220a1434385871b0e362469786670ada260c6ab80a924f211f4638836f1781161e49880a512fe00cc48b86870b7e34c44c18d59015219a463985871785260e4bd809092ff17348bf40a98cfe00643318315059a0cec7a18f0b09f202a475981cf0f1a0e8c97f40a58122119c052497d8a26349a052c931006617342e380a492c718249f442858d720064142491792c6245c4b193fc850b1844142497b8bfe272400c880d12a211bc0634979a14e4b7a4b8ca5f09b629124b6c51b159525965e18519174d258e2df893112c62b8c28e8d3092c716fc498851b0a322b2a4afccb90a3232824adcd250a2e2b224a9c0a51b0d150e2458542929b1b1c4d8863a837b06f42f7406b819e01aa4a5d3011a5d25261a780c6928b1a7c7a044538b6a16cc22993dc9273145428c8c6692630244464c019119118d602a92f282ef24c45e040918d0e05dc31a82cb1272024431a85bf0b92251231ac1770122173431a8935006521de2e48877120734d428d8ace9203147454548778b9220f628c851d15cd18d604885c90b9a18d467f8901012118d6481817686e314746a141778d0e0dc4165846502ed161e23e84c90ab2161c3df437182ee02442e4837114a618d42718d1e8c6b172452981ef1766261468f80ff0d1216e486187bf0b121914733437182ee0dc404881ef0d0e11945cf437182ee02442e485cd06e228ec26b863519b90dc62e48f0906e1161e39682c721da161c3da463588fa03fc33485590f7e1db441e43718cd217242ac87bf0f7a1cb44a48683003221dc1b88c5f1a56120c31a49498ab21efc3b6872d0f7a19a42e4847d0c6a20f407f8a20907b20f42dc4635a1da161c31a4943928636420bbc0910b7e17240bb8945928a364222bcf7d08ae3b6a497c3491efa3b6c1c0892f08ae0a3406349458b9216fc4a1c5191a8525062898d7e82ef02442e485cd02ee33fc480c5c90b9a240249fc51d175505de0bb80910b92146c28e8d34927b18fc5d5483d8b1212820bbc09102ee17245738519159d05de00c88910d0e02442e484c503de05dc5248d351a3e2eac652906d0f7e1f2462f872d0eaa43b485c81c1068220f20bbc1770c7f14645e341778a32356c63a8a630cd205da1a3cca50a3232f2048c3470122))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40407d8113006614b433086050a3a04dc19e836b0b86446c36c436b807200cc302851d026e0cf4330911b06d5044e07d810102260cf41cad13500650dae28c8cfa822711ac08943178c022a8a089c3cf01f7040401c85cd0b9e171c0898d9d1a86198430289430a3a03ec578411388d6040401c8113062e171c2e6836b1a710e260ee892a862f0c5c1b5c6610d72066a18bc039096d044e080860100720c5c08982b32272077421b827285df134429641f992da34c2080c2ef072a040401c868708d614b4271836a826f2aec2e18abe82030bbc01c839d072a0bbc01c8567091e14b401c84d90cd604dc0fc81012562125c2e1929b0ada34420fcc03909b219ac0c883370aea170c1c481f91a2115d668581f91649159e1ca8039091e14b401c84d1a7da170c2684137826e170c62844d981222ff42e18c00891f11ac17741019a162c94628810119210e5617780390b9e171c1ca84df08d6350a1cac39505de00e41cec46b13850e562e385cf05de00e41ca839d0cd611ac09b8b5d1b4e04046648191066e07e2054c5c70b9a00e45ab8d9b18f20404054439d8b8e173c01c809108d630da177c68709ce0bbc1ce8b8f0a322e521cec2ef073a123c01980391d5e43c40e084d90c06164c2b3929b092e14b666c85c319b9136687881c10066027435c8567253614b426c8b1b188e336c0808c8689b3125c757448f812223621cec3cf05df00e42e389870b8e00e41ce84d912ca171c2e780391286024401c86b90b8e13c475790f1038202742b3852d05de123a296c09d0bfa428a278cc0b0a3230a226cc5c70b9a34e425bc51912fd0e762e3803915120e5601c85c701220e741ca448f807235046508985020231721cec7e11d5d0e56605851d15310c5e2e385cd121907e6862868901ea1efc0a98741137900e601c8911007218e41ce81f9072a337458d8cdb01222fcc5c784b703823f443988721062e321c14e824b188d0c5e1ca81f9171e02445f984b703823f4439590e521e200e400c848f0c7a2c6c3438cd520be178418b92e6891f2ac41e7851709b10e5601c863903f20e742e78091181e00e400c8bab072a12dc0e090f10986134c68f86810ff50e5669a84e50b1d0d96330836485ef04cc09384f083f307e401c81e1096d07e60fc839d0aea123c04880190a2a0bdc1ca84d9898619ec3fd80bd27010e56343905d1a661364971829d0a02169217bc4e3147507e601c839d091e07e42b8801905ee146447d875125910bde01c839d0aea123c0fc80910a320bdc2c78571012200643a888d085ef2fe4345906883f31a1c04881f9098615c417b851d072a187c46a852d155507e60fc851d0b1e2a3a247c575073a00e404885cf091e1f2c0488039073a173c24785710032146428a8bc70ea22ef23e5c4df0b9e0e7401c80910a32145438b858f0ae2006461187518c0623542989249271226a238bcd95197a30b45a9810118e9163e38b90f0891f240426f848e8aeb00e435e85750b1e0cdc3bd458f89be1f2a2bac7e9073a00e433087510aea163a3a8c7e90ea200e433080910aea14440e090f111b11fa63a887cb80320bdc1ca853108da190a3a8c751066e1af43bd80388f37146461647518b9e0e7401c80910ea11d7e8a4846d0e911d46480848f891e1c5e0e085108c7b19842ba4619886e4eca2f0c6871a6647342d2458f8a324b222bac603137112de2888038891f43c428e8a9a88bb301c28d8a9087ef0a6c3048944873b00e400c875e8617147454a403981221a1c01c80330b9a173c1ce88c91b4234f4619845d198a123c1858607179e198c19c911b07ed123e5ac810118f5117601985cf0b9a02444648c331a7a00e46b086871b420e7422e88bd091d11762e785cd18f611745ac448f94d224a45e7445d8d7a173c2e68091186619c4115851908ba362a23bc7d310121c9474e445d8d121efc28a87410f3e35ec298801e873b173426984df1a350406115852a807300cc2e685cf0072137c2728d3d26c234ba01cc0330b9e17340488039020234f41ce845d0d76293222ec5cf0b9a34f41fbc519124d0e76619866b179e1d44534430b858a19ac834851d21e2430c3e4888b15d9040600c8100807300cc2e785cd01221a1c00c830b1192368469e839d0a3a146428a8aed1b1635ec35d8038873b2d6434086bd06660c7c44b87d318f62024864822b057241041c5872509f90c2e01985cf0b9a02444648a691a7a2f3c61980ff1d5d0c0e33582c511990bbe24b929a85ab34f428c8d8a83f3147453f41e38a2a307209bcc7f0b8e314a079c57511a9024609b867f0122198400c80f30ae617dc875828514723b247e392af038207840f181f905aa20041dc8983060507e62fb85730cc20e72079c0f301220784749809101e6078418a82cd136e1a6433f82ef0616217c3cd8019091e459c0fc43898b8e170c59341d18a6202b43ff91750a1103ce079846501e619fc09b868709f602f442f8477100607440e0830393861a1c51e85b90d121efc39690ed1dca263c07f85cf07ed07460488e9303a10c0619e827483a3024407984770d76245c42f801903a20d3c35341d18d7619fc35788b9051a08044588635060103ee19e911a81e711741a783510c7a117418180f304320d4442f809101f607443438137019613e433f89c3096e163c1c493a08607) (ReplayFast.packedGroup 6 0x2536525851914c9252e11282e70705087610e838291ef082c95e48eb8d9223da349c94b11d6130c51e83210d2523ae1ae88eb063e252c1ae86c90666253422e8367109d253627d8333059607847d09131002e014c02283e1125f24bc82a494b863e246c27b877c928b08ac59c494392861474540494393ca2b42225c6bd089624fe77e9217071524d61468628925f3b841f690569253365428c8d46864719d4191868e924f34ac28b8ace922f19fc05e491393561474955490d8cfe02b2481c9e3154d1f063e0895a850f24ac1ab828727bd2406253870f083e04a401648fb852e1aba479cb050a322c2246cd0ed17c523565a885191669234e28e8a7891a34b6c92944b78cfa12da41ec5711079165e32c82d1059e165c1db83bf0059233e953931b23f5134e68f84d319b9233607381a49193146c68c48bd95f2146457e489581320eec02b488b96ea14645bc4113a6c6044a431c531247d217e28c8b8290af3a647e8484d89fa12f240ac6530e050ed61da8c0e8ff72fbc28c8bea8fc327ac4e08a488f6f31041158b148d8b1ae4469454ba2921aec29b85750186422a2a4c54b0a9119a633186c482f719a4935817b196d1dd633e884c8e2f19f43fd46cd80461b321d4c6570751154e07985528e231af41b3470d8d76245a156c33705591c1e16688568da3180c70b46cd802a1eda1d4c3a91129019634c806489db13b43ba436f86de39a20ebc1d702f919a655689e703022b82312ccbb0a32328a25ac607012a12d2138c2730c4a09c231fc35712561896152823e8c3f189440444538c2e19ec7988bb108e2114a2d2c09700ad15ee9ac87508adf15bc28e8515152515be60285171521138e54b851718390ed66038a1117d61c1c58242ff92f60bfc94f822b12710bfe95c822b05df315c2898c5885074aa469141139e36326207bc191276603a4471403f98fe16fc63d403980720ed42e180f7007e024400c82ef05fe187c1418c0b16da285407f84e30a2a307c749860303821c342dc886302250bfe01c881501ed0bbe1da85c3007e024427882838fc203da0d0cc270a32302207bc03908ca02441da85c9007e0bbc61385190a8500fe31f83b50b9200fc1ca863f076a17241778669007f217c2bd863f0cd60ed42e185c905de00e42d286890f7a0a0c4b08ba51a5e29144ae8d3b058a43c4757931b007e03dc0d0888b1a350a0e28c8bc10606297a0d0c735200a0bfc0d0828303ea1c44366856f090a1b422d2cbcb1a720c0c533457b8c7e0ed42e4885f072a217c45e863f076a172401c80190b4a15ec6978a4526360f541b8831f193e060492f8c5a8af7172401c80190a2a14646b6867b20d21ef439a83d506e20c7c65b857b0e2e355a2bdcba918e10f562bd83d5076612447274669807219a42c348bd8c7e0ed42e185c91a72217c28c8d86907b19ec400463f8072486c41e803905de0ed42e1885f091a3a4c0e090f112c912266168519181d10060ff84010af90ed630f82ef00720ed442f84e90c7e150c69e8d350b7e350c963848917563abc878928501ea070459b892b067a026c1ab868d055e0a1c15880b382ae02cc40744898912222e3408716891313a43438a4920d21ef439a84f91a3e3b1418f84888c7f0ed442f863f05de00e433e85190a2a1b646b9871787b223ca31fc85f05de024438b879b135a0c0c31f471790be024417789ad0f360bbc42f868709f213a438b90690f7a1cd417785191ab632f45d48c748e2f0c7c28c8ec51ab512266528ba918bd11de18f848888bb0c7c1dec6c908ed0ed61de82ef10be13a430f803901220ed474981c108ba285c8788a0a88bb0bbc0488519185a0c0c5e343bd85de217c27480390122303c41e8bab1d3243c21dac2ef0072024400c83b5077a2b5c22e86050a321c5a431c1292361217e2328038877b196416782d1077a4c321dacfa1215a25dc08383b4909b13b43fd483d807220560f08e92900733142df8cc888ef19ec74b8476876b0ed437c444b889611347d247e9927e2a2a345c68b0b863caa3f0d21b00711f2e7848d1f09c6294a3a8c67b01791b666c585bf1b211a2e57885bf15d9187e01c84650b4b0bbc01c861f0b1e486c2d2466988be24d42ba4667812230cc2df8c368c3f163c306c5c303f307e428c851d15c518069ea83868bc3112c2268d6e8b4b172448f458f907a240a2bad149139a1c6a2b3cd3d0992358226dcbc709b62eaa2a1c091181e172460444e5881e0892268c56d241d078e0f18c08896f150c2a08a7a892f49e44a5448f8cce044a22ec01903c21c2a1cec9b50b7e0e56428897081a70aec113822501a60a5c14a894c86e305f40ef81cf02010dae615851918190c2e24584c085df119c01c417d8676455c17981070df1040619d800f0df20bb207dc30b08b902a61678814807300e405480fb0d0e0b2c0f081370152040401c82ee820300e405480fb0d0e0b2c0f08101026f00643018f17077e1c2a080c5cf0152171c01c8af10b9e171c1b840a981f602a4080833b0729040623583cf015303ec01c813702020cec2e385cd012217fc89a8c310c1a02a4272846b12fd04de04883390c0221340ec82b320c609cc06a8220822719a43358c148203171c2e680fb00721a1c2ff846b0c1a169c08090832102139c27e819902fa406420589888203244c69c40fb8072)) (q (ReplayFast.packedGroup 6 0x8a465083310ad2048423187b48aeb17e428c851517de32b440f84231956141423e8cb90ad23aa22a8cc430a32310229ac877123d14ce2fc911a8a4325f44c544bf93ea14544f8448da58e4cf2231c47b232911865358c3518fa219c6b1445d8452048475344498a3a3042221c48d0d1110d65a98519166d106629980c680df01bc2d243ed8af2474479685b287bf161c2e487ca87b71f2c9c243d38bf64fda1d9cfeb1d1a0fb47f7419d8aba15542ce410ba3560674015810a87570124039412b8256142a1a2c34500590e8e63e822b16b506ce1d181b3262d0e7e6a4894518c10e6e0ec863e870300ac1cf83b30582076443d892a86cf0dc41aec57f068b35341ae410b8afe042a035c44300d50cce62d8c9f0a56302218fc99512050bb691a8d4a858317e48a182810bd509de2de8a7283a7074c1cd41e58bb636820ebc6c11499074e2e785cd14d106f627b84fd0cee42ea0cec3df219a46ac06281bc821717d45ed85ea8203030405782c081a71af41b38047063e213c069810112de0d2c1a681648203034c023831f0666213c22e88eb086a04040f081df0216179437c82ed01da03a43f99319033a118c0e985bd03ad067601c834501a5040618f8333109e034c475909b0caa1f4c404834b069a1782069c277109e011c199831f033a073c0ef83d30caa19ec17681e5005a040407483ab01a60e0415482b908324c7456341e586660c7c35e884f008e042c1ed81e4886b4a4c2308748821700a418f83d306661954176819d03be042a20cc6bd0e92031c49a838502d61aca1edc34b069a184a1e9c31f0666213c3e9834d0696184c02342778d7a09da1d5c6bd00e2085c2d68749070507961c28383055207921d2c67d0c424cfa1c5c65906ba1be21b4c6330a3a21221aec42122850c362bf85f285e735f428a8d3e85cb145461242cf874a29ca10ecaf30a3a35120f2c1870c25075e57985171b01074e57a85171b0906a68f28d4a833b198c18f833305e63c3432a8659059e1484427819d1e0a011c038865b10120f4c1d984190755067618f822705720aa418f8f0d0caa1484427804706661a4c404861f07ae0da2071c0391235012e0258ac6808f0c7c071819d042e011c199909308690676071833305e6436421a80e306660bcc022883481c71c4410e80e3063e25bc33189b91056087418f80e302fe25bc145811f907e1a9a071c11f01c505f60be81d303ca040208fc19d0439038e348821d063e038c0eb833303c22572071c11f06660c7c0d480e30b5610d490b9087089215d20d4c2bb0d220b9410e8333063e0bb4083810501c6198c1b881a90b560b2a172c655063e038c42286550cb6256c426421d843a154410e80e30d0a0c7c166835d061a0ccc33182050e0e0d144bc421d843a076410e835d0d920c7c07183330d2212fc1c582e505da196c32a82d1059e2174364831f01c60ccc2f283db12950b961ae84bf0d2208740288333063e1b241c580e3039e1ecc4a5868105c912fe1ae831f0d2212fc19988eb08b61d2225fc2a906660d7418f88eb0d92038c1c2818b018e14d43d4855f097d08761ae831f01c618044278f0d0caa196c19982f30d920e2c10e82e585ca2172300c2a906ba0ccc427845d0c011a5e5ad85cb16c5180618f869286bb0c7c071835d0b5719dc422435d8e22047c34b870106ba46ac18f83330c0207840ec81cf03be444448a894a86bb4b5434b831f01c60ccc1ed835d05e60bb416885e486bb038c34b8701063e0b96331822700a20b940e7835d0b560892380c95b0d2f047c34b421d8666087234bc84f0e021a5c85682ca8d2f038c32a86968e03038c340831f06661c040e781df0efa1a5c176477d8d021ecc426470181c61a0418f8f0d0d2f196c42646939e1a088c16782068c030c7c11345ada12a10d22bac4fd097d118e57785171af90c8638d844d0ae904e64ac8e4907da268c77d832102723dc21aed029035200b2190cf8507da3e1a071c31f0642038c199835d020e436403982b9086b1af41c5435d863e0c84071833305e6085c9f9838b01aa4072190c35d09f60c8423180e3086a1af485f44778a2a3042231c97701c611dc364905f023e1a5c2319091089210f40498478899b3044259c519185d11de0718477147a047c199831f127e1124231c4b30065112e3a48600870308944a5878905ce1b241c0439b94e6172c535438192da0e02071c31f06660e6c17980e30cc63c3432c80450caa208a1f4d195158d0e6e07180df23d9038e07183330cc6118c2d6831f044e038c0f081df039e07641cd83e900650e6e1e0839b0bf205242bf82810be10fa626683330b5a0c7c364838b0abe112c1f183e9125d133622583e309ee1334259444b81c60d14199831f089516b618f80e306660aa43498521015216b410382228b5b0aa415c82bb0b591a4e15d81e10d260b2c15482b90576038c2d6c3451e0e21ec3d685ac8d270c7c07186c3068a42222d0c6930b42168c82c4693a062167c81945ef8e02450a231c6c723590a061498236832f17b42f78085017d038e199869301c6065c4b3831f21b20bca0cbc0e30d260c7c14040e38efa076434988dd02d2038c0cb846311511df64b38692843b3c34167821c86430c843be469380721a4a4b8c029002e042a4b6c0b10182065a4aec603076e46824adc4491df9) (ReplayFast.packedGroup 6 0x181c2bd81e0820f012c083891a8217320c5388ccd1ad230ec4338d96820f02ac2bd8424820b18e405540ed83f2182c56640aba63202aa059c3c1277902ae02580b301560f4c362833b0cc603b416689b71e16073c25383211ae903b606983d30d8a02ac059804b0a9619f46ba85411dbe12e4201830a81670f4c055833b0096198c299881f1ae902ae1e9833b0096034c33186c506ce02ac51a81d90736181c1948015223602cc385817c81570d9c1e986c50676012c06980ab136e3c2c0e080ed0cc60f4c0558ef7020a19fc166810706763c2c0e78367136e0c54759820d06121b140d9801905961e340e884f9082103b699892a5035214546c08c6f1696360c14e813c8157012c1b383d30d8a034c076813703be02ac0f0810b0a32364c6ae8c77197e30bc2b4866f03cf2ea423e82c90f75078605581e12549042e35d853102164d6a0f0c0ab03524e3428a8c251696079c6c140ab98c230446538b391a960e7c055413787a6078409b41df998e0c4c7fb833881db0f4c19d87f103be1b1402580d301da05f405941df83c2180c2cb82f081db034c025836707a60cec3f8866306ca446c07682f1039e077c16187ff0a6214249c4841f0bc90b0e1758443058605d421c8158858711a428a8c25059231ba076c3d306760d9435d804b06ce034c161865505a203b417b82eb0886054c0ba8469a54a11a428a8c25068631ba234d2a306b614543aa8d810c8e35521b3c3d30676198c299800f06ce0c54234400f81a60cec90381d9096a003a234c0d307a60cec33185330d8a012c0598f6902f9118679d84691061050e653814314950bae1758ca68887331c63e8d9f1a7e30d41898da3254619bc164911e884b012c4a143d381a6012c48d89430a620f4c210c46501450fa6205822087a71aec05e853100be194c3c3883a874741cc314438b903205921c0c6b90c22139c5aa43399b4636946cf92d30746368a189cc351b4631f47788b5a82f717c42f5862323e5050e6088d2118c2219c69b410b8a621aec0a1817b02150bae6088d2d1a42351469f8c6105d64d4416487470c8d0bae6088d4916723bc463040ed8a624e2432d865501d90b9e10382e711f508ce2ab810a833325641f98e4882fb02642de8c811996364c6b38c3910ce29ba0bdc6530fe504c669f84dd1b1904be83a90c90d5d048e1a988b8821729ec0b486b08133026466340ed8d760bdc3f940b3990a29cc6678c3d1ad6219c6cc40a9846e428406080c50c46153435a409988c23632029c12f02da05bc358404b81a6198c343810b146a076419c80390bf60ca402592490c3a19ec2bc8505179a160404c82eb0fca12d488d81491c2610740be86f91e0a014c0cc847925fa13e406588ef02f617245168c1a8133042c01c804b0c3a16042bc867b0bf60ca419c81d90cc6052486d820f04e602643e280eb0059012e08580b3067202a43f28663007217ec88d804a815303b405980a881db0c4c08540b38cc6042c06980390bf60ce488d81d9096a0ca4007c09b12560d5c15282330166003c0a4842107024c1a059c0b302b102a6331810b007217ec19c911b0afe02a205ac7b3097502a60698663021628d401c85fb0672446c0cc8687084a0ca40ec848f015213e406584430f7e1d04091821b07a602d44b8876f077600b447680ed07d102d619c82f1112a0e2c098822904ae02d21e9c6870595048e331810b01a628d401c85fb0672446c24784430f7e1d040ec842506520f4c1148535067200e42fd827301320bc43e282c30aee1a2c01f85750662048c832910e82f705ec50f84e3145514d602580388a27151c9cd44e7a26e1ab2237c3971f5d042e085842583c20d1651c8038816b4e8405a89db13ba41944ef413b84fe3e32085c13b021600e430785f50f062f320dec683040a1bf20cbc0bf068906060cb8083017e1094016410b830204ec01c85130c2217d40ef86870292119c235846f078200cc08591ed09ce06f44974513827600e40c0856322ae00e4219846b158d134e26984c909be33aa184c67f069e080418443678676198c2998366894f23042c184a687bf4824480413b812204ea199c9270a3a145456e430d8666147428b8b2c82770c3401c866302760cec299413b861a144c0698039061a00741ef813a803b19ec30e8579003a16ca09dc0d3061a00e409687c127f615bc18f834320d2497c3df87c90e821d5476c835902760ccc14e85bf15e10c360c0803906ce14d20b0c0d30cf618742bc8783003a0dc42dd802b07420c34850816086cf0cec069920706cd00762bc861d0cf63cb400e85ed1cb24b122bfc81f158d117676c845d20c915d640185c90b86330201fc6db007d0e5633d861d07d906061ca803903021b142198ac689c7497c271439588d6060618a80d3072a0602289c6bb007217e485f812d0f810f7e26186bb0d0e2a842e483da872b1aec01c85f9217e0e542618aa107bd0e5601c812d27f615bc18f834305923ca2199ca750a2a29da096c531013e04b440a418181a60c5401c85f90a6a42fc0c08395119e0f240d08eb904520ccc29583b58a3231c20c0c1810b9213a20c0c0d3062a00e42fc8535217e172424489ad0cd641a43df87c90eaa118c1da852b24be08a40c08eb92679118e63a851918bd0ed63a085f90aea32741da85130592326c2118eb90a0a))) (q (q (ReplayFast.packedGroup 6 0x32245fa85710b361e8c3a586e90f2e434414e800f172207047e887310e42427483082510432082c10a87150f9e3ada0dec1bd0c3a00e21bdc617037b12d426e8ceb1d8606f4214837a837b11dc6768ce50616137467581bd0969137623b8ced09ba172467244dd896a0b6c2bc84dd20463daa26ec911006512d623b84b3807233b223cc585006511de452803288932dac28c8b6684a7094c31d43dd82b2055407486f486bf02441854237835e08dc12993a70c2a17d431d42df896a0fac1fc8ea2829305241af410188ee309408083dd185e14c41534101982212cc080846b187904060808c3508922a7426686bb0a620b7a20cc423260e11e2080c5f908922a742668661137214c408043dd8a3230420b0c83307b904065f38c110c562fc4473800f0d7612dc5b9830118320b1c585847d053a058461d822b083229ec080812f1f91106632986650cf6142461c84130bc5058648e83670832058216fc4dd17ce0b7c2718c3c85bf30442ff866916e6286416380ff05be1ccc25b8f31183230e423e864689c7172c2328c0289bb1b24153806186ce0182267c0b1015e0d4a0d8d327036113060b4816b24b912e637f8e5924fd12d680a83f31d4112be31b875c894f2fd44d78c48892b0a2c37f41238d6e19cc09180c30a7a0e8a1c4c2af07110196183922b0632078422b80cb09f201947cb809113d90e8e1d1927e891f197c35b819a817b19fc05e44818d8219e205ec025017911fe2fb89b888f3180c2b988a7084605ea234c5df0682258a230c5fd255e4edc079802c88af0cdc0f044538ae203cc9da444b8ae6384a221c8d1053a25ea212c1c102790ede1db83bf05a510769448d48816702cc4698b2e84ff3bec13f82491f21106e28a8d8087370eec04b8f3a86470d7419b8423002a025c1608f3b0cae0e6c1919087134d106605886a687af2f742de8bd6830b42440c2843c860f0d2422b870d12660c1c06343d38a32280a09bc05103d502ce28c8eaa804b1c3433f81368023004401280b286773bcc20d80c68107020c546430b86760c2a191c3c110624ce2185c32306150ea63298a7a8617172427483290616026c2c28687074a00e400785cd006616fc19383a909fe108c79d840907fa415c82d8e630ed222021d4c039075215e42c285cd00663fcc34383a5001e0c9c27c8fe0875316fc2e4858512821b62185c5c909d200e40078585072a0c2a1d3d0f90f9d0e96007809e82931b24526409f865205241af809f029300e400c83290b0a0e9404d85f923360cdc0a493b0874b0e9401c85cd0b7e119c184885b164a2ff49428b98874b172427485c9127a17242c283a50f36150a1d2c5c9250a3abc59b80ff13f50d3e2a293c08373181c7fd83370d7a428c83e809b0d1a238c074834f03720e1a1a7d3a51c261aac4d3423191fe0d3c49541b9a3d61ac4357816f051a06e20a4c18d030e181c04d82af233623fc11880c7083a4c1c22c872302924a721cdc5ff0d8e428a1b8c09308c226821b3c423024e143207bcb110a322c3a04fc329013e0a9c29880f6854f20fc0c886c9066e11b4321845b0895027e36483370bf21f3483c8649013e0a9c07bc53b0a7a0bc43ee88a9012603da153c83f08da116c3b142918322026c471816f107e0a9c47f87dd05221a9a1afc09b0c0e064419b93b123350d3e0d78480867717342c2833988ce00ca194c3230b0a17242e6803308ce163a191c5850b9a133a190c6c9074a1d7a189c6bb06250c56136833e86271c3433f810b0d5a3fe429d8948861716fc2e48bcb0cce4a145ae43098bea237a183c3490632080418342f78c3a1c6a178c2b90552226c06342eb88a20ea2168c00f1ea90b3614688b0858703a49d242878c3a201213ec83f0836106212cc299070d0836a0083a683df1aec8b286ac83cf1af433f88b8837743240a6823d0376475a07bc19101ee223a0f0c3490cfe1f4a0efcc5701fe2872083c897020d076630882da83a34d9c5d541cf8682449a0e4c27d039106de857856e83674c9c0db41818d5e1ac425785a8815302a411e417d8c3a0b6a0b0d3f90215050e1a88948826f1554353834f0e05042e3118621018d041e2a48762820b1af41a593d881a7034c56184831589035e9398d3e81a711fc23e8ad28157108c12c40999d9200e2025c6bd0182030c1a688a2801f02ac04c80ab03de012c00780ab01a6035c2a0848b0d023b7c27e83d90981035e8a486bb236205b44d2404b81ae012c6ba40d7801e1aec06980ab0e3618749b0804b149a0782007c0ab001e026635b8322801f003c04c82cd026e02aa04cc0ab0cf606cc06b800f01a6198c083833b240e0dc40158029002e124404c81d903020a1a04cc04b01a602ac007810701ae05840a1810b020a05f404c41818c3a17ec0c041b38096035c6ba4137840a4a3a06bc0ab026e1a0c166800f01ad04de055857b01561aec526839501a6114c02581e0801f02ac02580d30cc60c5433d8107067618e409b8099240e050c0d981d90c0e026c49583570336003c14382710536083c114810b0cae009c015857d0b6615ac95e849507ae182435286a31166177c09381730f4a05d43aa851906be32fa0d9c0d3009604dc18a8143015618e404c8395021605f62b58519185e357463b8cbf0ce2079a09bc107062a1b14055833b0096034c331911b0a66) (ReplayFast.packedGroup 6 0x1a6401690a9210a100c2be42a58a1e124c32d800d01ee003c872906504524ab498a869f087a4ef404b87fe81db003c45e800d01ee0d0c1638fd122421cbc38c87310e5605d409087930f3a439422e906511aa08a48f1856b075a006431685dd01da104c32d8493255a4c543ff869f012e10f213acb4d001e22f407b83430cea07047e891210e321cc439581210f3a439422e93a70b9618b4910909d006603b41058657080616da136c6750cbe180c206924902c615c478f81c10252124c9c480eb0e5e143c0ba923c83f304a4249919483d3123c00641c7839a4ab2095c00d091e25ea071c65f0d7e038c84740fb92720bba077cb4f0a322cca076c97b1d4e143c9fa88d481c7003419e897b0d7e4a0c059c4670157488425b84f680bb07041a2400d8256163c563800d00ba247c33086030d421adc48d803908961874306405d801a09d407d800f03d20b14095858f0652246c32f86b70f9a1a8456686070166071402e85a711f221b40fc87a11ca22a9202ec00f03d209d4194891b0cbe003435b86a10c0e02cc0e280fb0256163c14e83cd1549003600780ab123e0ca448d86731ece169c18a826d00ba1bfc30480ef01c6169c0f4833f01da0032071c0e3154903be194891b0ad615a45668f5103f1003613a80fb0ce22b1c23d8641090a121c8ca850f159a104c2ee87a10f4a0afc39c87550e8e0032076caa504ea03ec0908ed90e861ce45d4405d801e07a413a8329123619cc7b380fb062a09b4338805d244213dc3558e59213e04ac2c785bd03f1038e13a80fb0ce23aa439b8ba880bb09d4194891b0ce61a6407d82c5158e1ac493f860914f605b4286850b0826108c23d8acd0ad646349b7400d84ea03ec1628ac709fe0cd42d38aa506863f4476c90af1e4a01741ad81c70386003409240ab825610345638163092609d407d800f03d20b1434c80e301661a7c957812b081a058c15280130256103434e858f158e04840778aa5107a03b40558a3881db07e456680ed09a10a96563812b0d3e003c0f4858f232a143c5668413054a07041e787310f3a255c0fc8571085216421e7c2751fa203ea152c58f1d2649241e785c503f1058e07989a90aa504ae56385ff02c60a9448f84611392124c052854702550c5e233814a854b17fc0b18bcd03f2170423383ce84eb45bc048891a84db09b428c851d15a909b64648ac283ab003c19f41238c0a1984488831703ba22bc0ea8a391f8e3c5c32883bf212e09d4071826d0cf2048c17380b1054a22aa136ca3904d909c626484df021109b601c81a7155209c42e28f1081c70774457827504da3f1c328821d147213dc85480e2883719841bb43d788f6143c95043818a7e00042a6427190262aa210ed11901360cf430281dd03aa09c20d3cc81034e08741eb8ccb070230e41a1800f050a2f5a1c0c21d09620d040d3800f17ae0f5c6658285850a03d487a872b0e5a43943a786d5224d0a1604d833d0d1a055c0ba878a834f003c5eb83d719962d7c20d8d9f26ea43b4396874f034e36ac14e83cd06b230e41a084b0834f003c5eb841b1b3e4dd4876872b21ca2d7c35c81a7050a36a411584411d0a449a142c285034f003c5eb841b1b3e4dd4876872b21ca2d7c1eb8ccb1872419477882291b52069c2fa865113920e0220dc4a7001e0f5c20d8dab226a0cfc8f389cf0a624e24230441b87ae332c20d8b5e89670f5c665841b853a106c1a08343187212c66a285190a2a364c7738d808837003c5eb83d719960d643a78741224e08a41158da91a8a15cc490841a87af08741eb84a688ff198423f44a79b2614646a2444196be08ac5eb93751d3d0f5e23283370d921dec687846b1ac90d26543830b13d90b0629886bb0c9a192428580ad0d6205b414c86a684ff003c0d5408b872211049a0808a83fb0f5c5e8413b90be2e1a042c27f027501963438091074a0c9a011c3490d920c6443a89d10632003c0328023010a07f41604479a1421f720dec3370cc221ba07ec0fd1a2a251c48481bd09861c5c26941bd81fa34540488033007228e40e08c010cd61a243df872d1fa206f223bc5710cea23da07ec0fd0379115e78f84b1141103f666e916f18020b1433986b72442130c51d8519266603fc67f872b045e1cd4084900508fa03f405d42518636115a0dec00f173904261288109191211e467281bd19d611dc67688410c2200e223bc109245a32220dec109191206f49168cec837b06f42e18ce6821304242538b1c86f708ac90a90f4821311dc1bd8cd1126e146428a8ce319c214c4084437b86f633a423c8ce508ee06f4673856d126e2fd401c82c519da1d4c30486cf189111de2538b1d06f633a4624822b08ed129e1bd8c49096611e467286b70cf20c045fa8ab30bce28c21bdc37b19d606f467384a70b8633b21bdc61106f5129e23c8ce5126e129c67586110ea5129e23c8ce5094e0a7426c44a788f2339425a822922521adc33985f70ae6198433c8a391d921a3c9578bf5094e12a4737821914623f44075872d072e2b9225ac47919ca12d426cd119163912d625390610e3e0afc8768c48894f11e40048ce488ef33ac14e8c49094e26bc23b916f19d911de0de84d886f711e467282db0ae61ae47e3847919ca08de11b8a3884a3003c5c841bd8066114c0de85850b36174c4888b1d06f633ac0de8ced11f2)) (q (ReplayFast.packedGroup 6 0x12dc18b84cc817f004c01687fa8157004c278409d805a257a037c02d0c49004e04880130d7201bc33c8d7480df004c2ff8019179a1ae40488679001a1b140288bc91d36069c03790ed0382071404e93448027024400c802d00a2090400680ab017e45bc945866d1d36069c14e85bd268a180c0b192af002607e4094823d07be107498e822b027a182c27c80cb0382413474982cd0c5102fe04880be8157024405580bfa2de35d2055c01900a209041e580ab0cc2180c2b881bb0b220efc1db81bf107902ae04880cd017e02aa066d16f0cd902fe05f8051038a0244016916f25163a6c20e829d011502fe04880be80df1cac87287310f3a35d474d8051048210cc20e856d045601ba05fd16f01ed02ae8b7934480df11a48934061827600b6006806f00a2090403080390059018635e81bd06ba17e421180ab00c2428c83c85eb0be24e3c000403d801e1122016c02d01ee0c94915803d00a20904348800d03961494016800f035624f422482c9017e00f4028822b06561d143ce802d25a623e44b240bf8d86003419b8341070a0e0c339836c807b03b4016c00d037a0b640068337005a4d145958325001a01440928525014a08ac19b8673007a073c3e940a5a66a362201ec00d00a20cdc09281cb05aa0b645958251034214943a18745057e1e7401e85191a7608ac96988f91a7100f6697933314bd00b60068337007a1af4350800d066e01bc01e91b300a2090474d802d083a08ac052812b0682192434a812f0d62150406584f91c4100b6006806f00a2090401e835d03f202ac0668019017e00b4490823502a619243eb4153801a052e19b882c819b0e6c19140ab831a0dc2052c00d066e00f48d98e9b058e01bc00683372366014474d80a5068210bc20e856b045649dc72140a580de003419b86c720f23bcc8f586c716de1abc28982ac807b00f402881c50bf217fc0a582c7015608ac052834122490296028822b019a0a6c4d880a50e621e7499286090dfd02ae49485bd0155052e23185bd11f2040662e851918e503361638051038a24ec125403d80a207142fc8e9b083a00f4045c24b12d61c7a01ec0510bfe00340378e9b0bf21074095834104560b1c0e28135053626c418c894d21da1e548dd81010e621cac09087210f3a1dcc1279179264a1c3c066803d082618b46b5808b07ae42946cc412b8ad608ac16381c5224e390c3a18745057e1d9c39082e123c6092c24f862d1a9502ae05585191b1d02ae47c8d40814b01440e2831b21da49ec04fcbe10a322f92037c06f0bf217fc301848d119e00e46ba88f90b7a1482037c00d066e01bc8d98d7480df003c03788cf0122027a037c1bd0019014605580a5001a0144037812b0c0e06e41bb8ffb031a061c325810b1c2501be028800d014a0e240378d75074a233a095c0a50c0e014400683770d7a3fec3268649069e144c15a8230824b0ed462d40a580de0292055c051063201440068337001e2cac0f0406fa45a01460378051015503b6007888a80a303b49458125001e003404d8d7500320cf45e48e9b00a20d5c095822901ea214c0ab92590e9d0146163809b067a07040e681db21da1ffc3958513069e439445988ff04520cc4090815700a203d433f828506820cf48ad8175237a0a6c47f81af0ffe4eec287841f05a504ae87a872b21ca0b1c19e8357125608a414d8331237a04840ba915a824b03b4266800d25163a6c07780f7801e2f22077c343050903b600680ed043a0f242e485cd06720d1a076c091001a03b410e830b119d03b601c800d043a024421d800f079600fc5e5830b050a0d0c0d040ab80de02964bd80ab01da2d3430183450072108c2b9817a813b186c04e86571de6144c05240ed86be02aa071c5ff179a119c00840aba0422ce2037c12b03d22c5c03780ef22de23cc055866f001e22f407b8343058e11743a1873905f902ae0f4800f117a038c095806f22de23cc0778435001a23540558b4d081a058c09484930a1e104c4ab87a1012e0afc42b40ab83d201bc07780e30b7a10d2037d16f0b3607a4006812b01ee003c45e82c701c610d458b84ff11e60d0c1368b4d04ea03b40e1806f02a6104c21188d50ad6025c055860926de390c3d087a5045a0afc39c87550e8e42bc1ad8ed9024a1c1438981f505f102ae910927f0dfe12e42da8547239e101c11040978e1e052a037c12b03d22c5c071843511e6003400788bd01ee0b1c1a1826d04ea04841968743057e42bc07a8097015601bc0b540ab801a04ac35b80aa82d70204006812b025207a458b80f711e60d0c00788bd02420cb43a0874f06b20a6c0718435058e09b413a867507aa00b40ff857d0442101c910409783d22c5c006812b01ee23cc1a1800f117a048419687410e9e0d6414d81290102038c21a82c704da09d433a865f10fa025c79e84010059025e0f48b17001a04ac07b88f30686003c45e8121065a1d043a7835905361d0c15f90af01ea07cc0ba8127025219d432f8015012e18d41dd82d7203a080c8548353030213da0a9c12b03d22c5c071850d02a605ac871922082a7143c2498491001a003c45e80f7058e0d0c13682a5277e0f0408793bf0cea05440a9807f0d3200b485483ff0af90a9628784930922143421a800d001e22f407b82c7068609b413a8675054a1cac85780f502a2054c03f80970126) (ReplayFast.packedGroup 6 0x14c435d927f121a1c6c05686b3001e194c28487f3001605b419380070b42069c2118038800f001c14a87ad01be1e22096c531088e11340fb409d813a04b401f853108d6116c23283a30146017a04ec03f00be027432986490fe6051c0ce409d813a14c435d86b11e4e064c0d0c16d0d4d064e04e85310a1a11ac21181ee83170274298836703dd00fe01f855f122d022606480891e1d06064fe8b0101fe2ce20b3c0912661051673884a0824309a419f403f88d60514298803f24ba119416540e1801e0c9a01fc0f1099e05a407887c302d20d040a280e102ce0a54298927f001e03c4193871b015a194c3f981210a12002c10f85a10382069c0558719007d03868f880e082cf02b4329833a81c3038429886bb0e061acc329828d0a1211440c0414581e214c435d81450a1a14240b383a8828b03c429886bb028a1acc05686530fe649fc0078327237e0b6c01c81a70e36002c11d82950b4105162358f2708a20514239812d0c5106067938531101e1dfc40a87f2828b1aec091809d0ca61fcc00780f106ca051419f40f188b614c40c08191031603c4793872503261c0c324925d0fd6157c232842b06ea28f47f0418188da06020cac5c30b8e03f20c0c05f08b606042988f270c8622a492e842083033c9c0c0418d8072069a0c0c2c106ed05ae4638d8282af081418540e381c6055c0b5817da44213cc004416b93fe05f450280e30b8a05ac503417d8b96038a0b5c16b02ef08bc004415782ae28320bac4f3236d05ae50083d301e6180c92486c108ee26320b1c0230011055e2e785c30b9227fc503921b1409054e20591ed0b3104f61f98f9a82771474696412ba752164a094c20b073104962608194820b17d412982da820314f417840fb81aa4f6c0a840f781aa0f72059c105016503b65d59367001222dc0768b8d01ee02f45b840ed81da180c33089b90fd103de01c80f701da15cc49082290a562dfa07bcbab09be136c23280fc81db0d7c5e740e3941603362358008817f15c42c89173141102ce2b885f702fa47cc2c9402b8056005c0f540ab979607f2052c0d1034600d43dc409f97523db4778409d8a6202b414c8702812f02c414693f080df111c1d0842d23fa1194215818480c3119400440518c0600ca016c02d27c229aa016c5bf04ed004e27482ce801b003c0864009807a00b404f8013013a0184028806f005a08ac4d78009012e180c14d82c9001a1afc31d86090d9e15b485f861712c901860168060812f00b401e8009012e027e007893c8013002401c80f6812f003c35f85ff013a004c028806f045626bc14d8ef10e8a1e74016817725664c92037c02d007a002401c800d125206ac20e85ff0d7e42fa016c03d00260bd401680090072003403792b71252025c20e406f80de029404e803d00a2002400980391de21d0c15f927b05aa4d1407191af013e254a037c0a50026027401e802d001200e4028834700de4a2c1e4822b235e071493d87310e421e7412583f72649029604e803d00260bd401680090072014400680a5091a0d1c33689290d6e488477884b70e860afc8768e9909ed029601680090072029446880b32515029689a8603013a0144120800900260bd405280ab01664adc04f852081671ae400982f5005a02cc00640ab813a004c004803900a2107404f81a6814b1cf44838bcc813f0b24115856d135e0fdc367409d807a0034004801305ea00b401c80fb08c63a6c04bc6bf016500f601e80ed001a002401e801300723a6c07d862b058a0274206809f05ba070474985530252025a04fc051005a002401e8551053a00e474d87310e5a1b5c3a7835906821bfc304862e813b004c028802d001200f42a880391d3603ec09285bd256a04041a080190b9600cc35b925d27b2151c309403d802600b4004803900a20b2401e809f00de4a2c11580a506560d0437f8609013a0f241c7927a813b00b400980090072027c94582c900a201bc11580a506560d0492e803d239a048435b867311a2180c854868f012e115c749809d038239447fa8fd0814b0144004809f00de08ac0168013007a1d0c3a282bf0f3a49ec87692d307920704288809c813f00f402882410012004c01c829d06860f344d78359256a070411582ff0e9e0294749841d0e823b640908096807b00f4030c00f00c100f6009800900a20a744d7822b04fd002602882410bf200340048423007a15cc0bd8419077244a422586cd050100f600483cb002600b4028809f015600f404e85bd079102ae04f8009079604042de8124813f0144120800d001210cc2fc801305ea00b4231834705aa117418587430cda0afc35b927b217e24f2004c5f900260bd40168051001a234407d83430012233c1858d750d6e42fc5d181c5256a0f34246829b014d0026009802d11a203ec1a180510482027c0ec848d08860d643a7800f0e5a2e8c00490ec813f03ec01688d1002601441208229135e0a7424686b9046d00f614e83430e7e1172009c013007a004c0668283001a027c2668039061607e40d0840d02c5027e02880bf00260334244829d001a0a0c04f802d0d6e12dc09580ab079648841b584f7243606840e2808a825700b4009800d05061adc25b8051013e02fc0668489053a16f40d0840d2442058c27b81f91d2610941b540cd802600340288241050600b421986b90072)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac6be899302e6224456c83070a3635b20b9ca57183a0c0c692416b82d60e9461282c516961af493d85bd0e621cac0d3879d21ca19ec1ca8d83001631ba0b5cedb0c1217245a58c6f038a43b42de8731034e1e747e6816a82972a0c28e8ba08213003c0828bbf1726003c2e485c3176e486c5dc410582fa1adc0078b9319a6041433c8bf714664ccc28c872b19de1cd411781091752312a082c6731ece322a04cc3b9013102ce059824704923862059cdfd048a37fa053c6950d3a0e1c869409b8f620ba488e4013805a004c1ce806f0b7a069a03ec9ed01220d2203dd22101c101e62c38d6280ef352c28a80071b0901d60788a5c80d7043404d93b0808f011c048804700ea01e403b874f016601ec1ac834100fa242c35c86110e7a01ac19785bf11f901f6023807500f202cc1aa85c90b8623f41978911003901ee0598075008e0a6c053890b053a1724430911911f901e603b87370166011c03a807b00fa19ac9f389af03da0a6c03c800f014e436c45a85c3065d01e603d804700ea01f403c91bb038201dc33589af05361cdc9f381ed06aa1a1c168407d8166011c03c807b001e21fc8dd81c1061628e446b407781e205ca03ac07d00ea02cc2fa8077179a0cba059c039008d01de03b804700fa171c19c407d8166070403e40b38166003c0a5407d8166011c082807713760e9400788b50cfe1af4078807500f20c64765889110e6014c0e2900680ef02cc03e8076829722d403c807b2376242a03bc00f116a011c048834511c207040ee807710e501f608280471082052c01c809101320c242149081086e0cbc3f6807c82970d1402340b3808e041404883a501e200e4059814b132101de03b807b031502ce02385c3065e244408280470072170c059832e82e7003c3a08eef030e3c940b941878e8223c47928eee82e7145447a414b8a2a145c2fc89610cc2052c41c4105808e02440b982d9118a011c0c98925020a1d0c0c341938616011a0c5cf891fa1011e07880470316210c28a88388317145c28e8954830f221c79288e8808f011c0048187000e267a0c3c187008f011c0044173801e221a023c65f0d82066c023800f02e6064c449417382e608bc360818a82e705cc0c9c515000e22620b9c19301fe14540b9800711e9064e03b807b0fea1f8c3f78f250e8a1c844c0846b102d062e48c894f11e23c943a18739175219e4465404780121b240c591b709e6011c0c9819d033e21ac42c87e301fe05cc430419f8cbe066a0cec009031606740c983f10a3a20820cec009031646dc27980471126067c3fe4193a36e13cc023819d11261ff40c9819f907203e40b988f0832746dc2798047033a224c3648337249617e43bd8969032625820ced1b709e6011c32f851d033a22344dc8826833b1474364819d0fbe0cdc92585f90ef620440c9880a833b147403b807b01fe0b8c07f8173105e18f447e418b8316215428e89728317062c004819d13a61f4432689730a2a267c14889a6833b003c45d819d137e460c3d287471e4a243a0cec21d031721e40c589d3001201dc03d800f1176067438e872b049a0a6c0bf8319103a23949998972833b01e487291cd121d064e03b807b113d062e43c800900ee01ec23f89bf001e008c45d92eb11c9061e28a897282e7464c792407d80fa01dc7a48f3882cf061c48241659bba1a820a3c5070fed04ce016800f015603fc0964131a4162bba096c16705da4cc418585c31a7100b60168a6d14ce049e2e481a682430a3424a4059867a0162085c951101a186c0634105857e01747e840fb9436145450e80f1800e002205fc0bf0d82197c0cd80c1800e0da205fc007097d00f60608a2f007a145405f405f8ae2017a076c6b7024600ca060c0cd01f902fe0038a32817b486c22940ad800e04ca051c0ed17b9027673685ee811f1584119406f90a204c2035c1051471018e33a85f7089e02fa02fc6750732165202bc10b05b5002e4638f192755001e00388630c4e14c435d8e531e4e002c0d087f28017002c003875109164d62006c085150e172c3f0400b800e218c313800b1e4e1a9a005c0070cbe218c29886bb1ca619ec0788f2702da1fcc28686570cb610b4214937f00160f4412e819b03ae09540e3810d1002427410d8056801714c4003875109e61aec260865f1ca605b4286937f085a1fcc057806301e2003407d800a801b001c3a884f30d7614c4729816d0a1a10a42158f1f0066197c9bf842d0fe6124c031806f02b603c42a784ff00be003409a848f1cca432408787ab005e0ecc414806b011e3c541f98e4a80d71bbc37586e3033e149c29483c51fd23a1c8b58fd4801b03c400387510a621aec729806309e605b43f9850d085a197c9bf800d00bf236c005d09d17b2003c10581b50241001e23580070a6204b41d18f2720e6497400586a6807f00fc4258aea807f17042e28aec801705b413340079e4e02f4078800f000e027401f805f1e4e14c4193800b052e1fb41038015004e028c23881650812103c20187c7108e0f449be806b0692049c574400b801e03c41938007007e04b404e805f0a62002c06080a308e2102420784030c523b249be80ad0d5201ac0c5834880d73e647358f931f2a3e04016806a815b05cc09383491ead002e0038f270f0a003c0788327007e017c29884e50145001e09680f11e4e) (ReplayFast.packedGroup 6 0x2206ec01901fa03b406e80510c96197c34d82ab04361ea47178fc30b46069c01c87af0f5a17aa07ec0ed01ba0024324864d0a723ba425d86f7080e005c8a940ed80a20aec15e801901da0704111810b21a503b66f482151bc901461078de8807b007403a4033807a00cc084867500121b04347822f00a249240948f1e807b002401e80070bad00f6084922d007a03b4084403d821245bc01e8009000e431c045403d801e04b40a282c9019a03f4337803d17020a741a190b506b100f60848145007a0024089805e828b00246238113800e06a201ec1090066033407e829d0cbe014484e803d0ce60d0c280811306b21d3c396933319b504b602881090cbe2c0c5b28be90ce600cc066803d01fa42745ef811317fe15b4305837b01fe2fca089c29d255e15cc51c8ec91cde220c0bd81c1095243b4075872d072e4cb2084c01d0012337c28a800719ed0266004801d1a7e017404c8f6700f5026600e8d3f045e0264604801d1a7e4d4c0198a45001e2e9468d810909aa1b745644109803a34fc5228c091a36001c692848326a600cc26a86710d6e197c0cd8b3118b62ea404f873b1a761ddc1ca84ad078e34e204cc01d22de34fa00ec0090122026400e86bb00720164057868700b703846f4401d88d6024402d800701160f9c01c80af0b9e065400e8d7e820b1dd4165405b812200e423580af0a2a016c2b9801d02cd016e048803908d602bc007805b06be30245988d3d174a0a74343846b025a436c14381ed068205aa081d3f908da0c4a04cc329000e1f0435d877b015e02640ea40a388ca004204cc329000e04143e0405d80ba058c0048099000e003c339935e8133003c339867b0012058c02e846b0146001c28a85c3177101760b18009000e19fc33d867d028a040c235819f013201740ca81130fb21cb428a8108833f1194138410380120514003867f0cfa0c2c49881450cfe0024003830b03c605140b184c90cfe00240cf8665000e0c2c0d785590f921d543de87350f7e1d042ec90f102060dcc2958f6303924f9a0d7c0af000e135a0a2c1af0ca23d2c00481af033e19cc33e80072542058c33f8075147a03fc0a288a7075a12843b8873326660b920a2c1c1028a0eb476441af801211ac339867b035e0b2a0cfc039033d06be004800702c60f9c0d4c5150115067e004846b000e19cc0d486730cf6069c0048007033e1714045419f8a2a058e00486730cf611ac0b181a71a9617142328cde82c700240b1846b0cf619440b3cf4b0a5a06542e78d4282c7002435d80070ce619240b181670336250a0b3c6730cf6058c0d38009000e34b433f8c110cfa34840078bad1a7e15a43ea872b24f9058e33f867d0616161c33f80af0616003c5d28c0900b6199434490f11d5e1efc3e487410eaa316c76683431ec62b241428b30823f06cc17340af815e1af40918039015e28e405785730c0605ec21491d4815f00240b1883f066e1af408f80af01860d340b3853d0c861d8c35991670c9214ca08fc16303221af408f81af0d6614ec0cf41af907e0d2c353411f8d7a064419b81b9023d058e0d78163007106e61468258835f03c41d287c08347003c1068426833f0cdc482838506fa1d92081c1031d5d05f633f8351062104be303924a82270024003892c80f7016c02f8091194d017e8b7805b819a017c6438ca500b61714650405b80b6329c0668ca500be173c643405b80b603340cf8ca480b72444910817700be2fac0668ca500b613da02fc07b194e017c0049355013319447a5407b8132017e0be8ca70616327a02dc2f500b61e44279807a80b719cc17a8a251932003c5c182c5162a001c0898a2301760684395927b1fa2327c0e092211472427464386730d6e023c02d812f1f5a04542e28e7d1942084c02f41a18ce21cd43b99005260a12aa05dc2c5215e02ec395851f0e6a2e6c381419f993e00249a985cb190d016e3db8ca2803f002438d9149068214dc02d89750eea337c00f82f70c22069c2e28d4a803f1aec65382411a9211ac6a5829d06b217143a781a70e821e7c630839f003d016e4ba80090642003c5d6800913a23044162871b0c1245241a08c610d7a09044ba8d49073e390c2b681a7112e1d7a023c04700b5067629d838081df0334077416f8aaa00220b6c16d02de49720c9d3df264e08fa0c5c7850eb9061e0bc8ad282e734ac0778d7b133a003c5de8333001204740de8d53196631b41638a5b0f1e1cdc5d48481184503be045800f01de2ef44ce8d2b0666002408e848f1aa62d2426381c50b16296a077c5cb0117022c07780cd1b0a03f49a98d730a3234aa09dd32f1ae103be09d803308ce03ba09dc13b013203f209dc46708d60f92077c35f1af5022e04580ef115e08740828cef0a362ad2084cfd111b1041635d812281df022c082813b021217246348caf1a4a147456c80ef0122307209dc10908363b2c1d28172820b04140308cf6811704ec045416ba2824b82045c105021205ac0c58187169635f46378cb5038a0a741e6808b0b7a30946c190eb034d062e082810902d6061c2e480910072170c00e8d76830f3a4c0e08099169631bc65a829d011622746c1416b820a042467b8b1f1916312c14e816b03820f340488bf682d7041467b8345006504ee0848105027627640de8032827705ac0de818702762b7a0c3c09902d7)) (q (ReplayFast.packedGroup 6 0x36476884790bda022401c869680cb005c001865f0cc2021c11082cb040a089c77680a7010e005c00180650441019e6f083f31b61019634d80030d3a198421b82730852197c16582030032192c33184fd09f6019472f86a722ba16bc40d85eb00fa432401c808500cd021e00b80030d3a1a6c1f38403008205bc0438055011a025c135409b9b6a16246de40979fae06d2046c3e7080601040b7808700aa02347eb814c811b0064043869502de192435887e70cbe0f9c201804100aa3f5c226860903da005c0018227040a023406c876301c1023634a86490d620074330869d0cbe198c326808916c22ce45858b5b1602023439b872d0f3e07c49b78a7d082605640aa85090585023632f801d0cc62c0416286950c921ac41a082fb0ce23ba459f4089800602cc6e58dc70486372202ac297089a005c00186610c96192434e86950cbe1a6c31482270bb20074358830520c609ac2f88f03085a02cc6e580551b8d021e0b7806b8c921a54356402983f608040144041802e0102033c65f2161019632f84fd09f6155477440618bb2029202dc3a7007501566d780a51b91014600180d10192372a020c003044100be7058dc31c6e39046fd80d104f2057c03680470dce111421f87291c8e391415080051c4100ae06e8dbd008236d200bc02b00aa00bc00b820b0cbe192432585b7003a069c02885a31bdd014600b820b1bcd00ae030802a809b168c0d3402d8cc2197c331802d00ea0f640328586805737b401983f907ea370c01980170cc21a7432f866303a613f42af80b700d6026a00bc0170006198434e869b0cc636ec7168055005606b43ed802f1c5e0fcc0198409009a166c2cf89f71c6a113414b87ed0c5202440288431000a09ba028ce331b76000c71180d10c96197c34d8e310be2096c6e6803102ba132c03a404d9c5a01540178e2f0006388c0688e2d085202749068e30805f19841fe91108057000c11240298c921a541734017802e000c330869d0d2a1a6c3318e231b7638d413d8037044a06b4316916b07f21c9c36f803304821d6c09b880702ca38bc2018e33093a045c52440178006089400b844d0cc2192c34d8663035a0a5c015804d04b610b42f880290c5100ae0d68017075a000c330869d0d2a1a6c33192e9005607ac5dd8137005e388c6dd8dcd1c360594033824502820222015c0030d3a1a6c378826e8053166c0018e231b7638bc71880371789005e00186610d3a1a5432f869b0cc608942d781ad002e37347118dbb22d60b2c4fb86e108061bb4719849d02ca04dc120808c802f06b43308663009a21c4325869b04b6004621685f08007000c32f805b010e004401980970056115446181051b79004602d802b0006025c95d838d002e00a422a88c323ea166c84880510c921a7434a869b0cc6085c10d801110f64c1c0c2811104ae001c0298e2d1f86386c7008df502ca0104466409780a200ac00186610c96192432f85b70c6e0b2a015c087005608441078dba8057025c001805b07c6025c01580030066198432f82cb0ff20acc0d385cd16ad025e32586490b664a6434d864b00b6000c84885eb010e08441048dc51b6a061401c808700b6000c8488dc10cc2197c02782891b7a36dc2c485db1b45021e001803307f2025c001805b0d3642440c2804f224600a43268087260e095c739825f01ba005c3318111071a0f8c2cd80c51c3a377c6fb85af01ce06947084087812e000c02d869b030a021c07e40c5812e000c02d869b030a013c8488e3b010e1984325865f0bd638fc062828901fa387415981e4818b025c001805b07c6192c32485b2813b38b421b8dcc812f000c019805b0cbe0fec1f984fb1c81019e03380d68057000c019805b0cc2192c32486630482025c0158217253a082495e83e101ad025e120805b012e0274062888501fa36f4001803300b6197c082c3f509f6370a07ec05b018a2214001803300b6197c51e84fb01db0fe471e40dd806e00d470240c5813a000c01980c5086e035e06b86d31b7d035e1f583f31b7903166e783f31b5d0276108821b002202742168dcc813b192432585b70006198432f869b059618dc3fc85eb0319004610d82110022000c02d864b0c921a741f185b307a20ef443d4097812e021c12080c5000600cc02d86610c96192432f80d7013a38e41fc83f51b7e390410884f50b6e11ac16540d78006016c34d8184818b000c01983f3000600cc1f783eb0786021c02d86610c96192434e865f0cc6039404e8dbd1c0a38f410884f527b6157c2db8e111bbe05646fc85a3027e1b2a04ec0030d9a4eb204bc087000600cc02d86610c96192432f869b012e061406283f30d9a035c10880490b6e02741658039034e18dc3fc40d79b6e091c6da4097810e000c019805b0d36025c0c283eb018b381c1238e1e812f38141238e1c8023000c330869b0021000e00c8002807b125c06b40039bd2086c6d980971bc600f408c805b0cbe000c6f9403d8cbe00f204bcde90cbe083c1bc80e1012e19243278eb102d20c4204bc6490d2a117c0a3405b80b6037415482b90032025a05bc0b707f236ca05bcfb31b7a04546ef40978c921a54083405b812e197c02d4097812e0374327820502f9025e06e864b0c9203b405b80c5012d03b606e820524ea198434d80110c9619249c340dd81ba0064330865f020a) (ReplayFast.packedGroup 6 0x394405e84b280370a741a18501079a4ad40e0801b1af900160028368804f03346114005800a022a008c4f30d8218140ee91a4800b003c489800512860044004854f08ea13ac9e2852e8023001400780090a9e2a0c56f847509d61a243df876d004e004456285b92186070432284a1075e144456c402795b600142e38ade800b009c0028adb019a171456e4005800a0024360829e804f1474007810d004e03e40028009045e345c26a8f60800b002427780290056009c00884c3000a05e4069916f15260b14857802d83421caa002c005063d00ae0028187195100a6002800f021a009c008802909860c7401586fb023500ae008872d036d00a688a8f80804f003c0a5401b868a28e46c1401794ae28e452c401181f203fc5624005815e48b44a140038a2a01ea000c64d0c92001400884c3002e101425e8017000a0004202929900061a6c34a863b0022197c1ed836f0ff2084c71a862d1c45005e00b801b00020014330864b0c92197c16582130b65006e019801100360fbc717401b8066004401483f51c59005e00080031b5900460088df2802700740d340118022000400280030d2a1a6c31d80df0aaa4542008c06b0003001400b821900220014207801d002e001400d80010426009a000c01b002e001432586490f4e000424d84a30cc2197c00981328037004420280048003004400e8017000a0004109801b080a009e70a864b0c92197c72085b70099006e002840f0021000600280030d3a197c34d8663003609cc015810d07ba0004065876103121d3404440018022001434e866300e2005c10986f5004e043459583dd008a1a6c001827309861924327865f016a4f4415b80010622022486987dd0f0100ae34d80030d3a006c13980110cbe00b423287808037197c00e80750986198403f802f1bda006c6ec85891a7e01bc265871700f1006e002804300fe130c32486950cbe198c00d86f5004e00ac05a8565019500be2058004805b000c6ec8ddb04923bea008c02f003a005c00280030d3a197c331821901aa03dc4f6801104260fa4016402f803a005c00280030d3a197c34d866301b6086486c807301aa00540248273005a06040448293047217a421e402d8d36000c34e82730cc2197c6ec8ddb1bbe3bec2c4824916b500ae00b80050006192432786ab1dba029a00bc017001100a6002866125f5005e2328005002e102c71640178cbe11ac33082cb000a037c019800307d638bc2d7936c800b033400240138cbe032c2388a3c8023198c08640058006198432f801700ca00e40148411000a36e46e1809b0442004429183d91b8a18b42b38da48023005c001803900ca00a40028dc31b72026c11083e70032198432f801d1b4a18b46e2829700aa0dfc009400580ca00e40148017000600147158e250022002400c8ed28023000c6ff85890cc2197c0174005802e000c110800500720f9c00b80290056034403686e70f32019420886610cbe004429183d9005a18b47078e3f0b1200be232803c805b166c1f385d502ae1742008c00500720f9c00b80290056198432f8663015627dc00e80110c5a09ec6d28727038a00c2008c01d0cbe19840028065007200a42088019002e19340168011051e418c009838b07b5004632f86611b4a000c325869d0d36198c1358b630ef20224707801110e100b600b865f13ee0014014802f005a00c624c8e04805f16f4093402d802e000c11389f7000a019401c802908220f9c28e802d093238fc70e806110e100b64fb865f0cc200641479063012204c4009802d09da132c6b1400580720f9c00b80290056034403686e70f321ca403284111c1638f42c4802f1c8a010401880350c5a391c43880050bb2029471040358cc2197c6d282a30122418c710403187ce166c29185d10c5a391a017c01700ca382c0148e3d0b1200e41f3802b01a201b4370875907220ec2014c03907ce019400c801700060ff402080290062382c6e18e2b1c8200d405086df0eb610a47228393178a00ec450859b082a391c355802e807700e41f380650062370c0018e2b002e382c01a80a10dbe1d6c1fe8e4100820e4c5e288a10b360154723403180b6013c00b803907fa010401483e70032000c330865f08ca116421b861300a2056c0188e271bfe00d40ae9171094613142de803c8063014401d8e071b8e10fc018804702ba09ec13c84a51c1e380c3558e0c807700d405086df0dc21d5c376803b1b9e2f1421f83930b36167c20b899b1ba9016e027803907ce005c0018429086e3824714805b1ba1013e02784291b8100a63258649052e16c4014404f80720ff46df8393087e116400b8db5000636e402083e7086e36bc01d86ef0dd643743ab91c51102105c6e2859b0bb20a5c3144039802e000c32f866104420b2c102822721a600cc0e980650c92198c3268039089a16bc06b8e5f097a019c51e83492732186490b40398cc2197c165803300ca005c001864b0c921a7434d85b10072476403b84e104e6370c02780ec8073192c34d84eb0072370c2f5842901d901de0198065002e000c330865f23b21a5c2708e0b1b8638ac12480ed086e374a032c01700061984324865f0cc61934043803305963bb41138221040a07fc101806501ae16bc0e984fd21a602dc086807d04fa24ac1f6803905e6172c03b407d80061984325865f0d36))) (q (q (ReplayFast.packedGroup 6 0x400380f5007210e49d9403387e600ca01bc3eb006500be29b8050804f033402540078012001c017400b838a43b4398872b0f3a4394163800a803b14540134003803a000a00fc01d003d00d600e839e805f00744a1402d803a25d2015c01d1a41009e00e8bac804b00746084021803a2ce200dc01d18c1006600e8d4a802f001c0498c16802b002400e800723bd003619b803c800b20fc4b7817f10560a2c353400381e20bca000c481019a001c001922109de003c92b908d09e6448c2aa927f089a19cc38180010d8200ac0028659001a00bc214858d111244a41d1400d801e04342aa855f001a03a417588250042053c21e400d801e043405693131e6a0bac21e4005804e005c087801505ad000e001800d2442155493f844d20e619cc381855f09e600cc2778007000a003c00c807f086e035421680250d4e05b402180bf05be006c1fc81150279000e0079221000619cc2aa927f089a003409a8703068241cc2af84f3006613bc00380050a9e006403f843701aa10b401286a702b605b407d8043001e038c16f801b019e060c38486e50ed601a477f80371f3a21947cd93b91f3d000e33992210aaa49fc226800d20e61c0c2af84f3006613bc00380050d82000c00c807f086e035421686a702da013c16f811500373a241d985031ce900660a888db01021a9a001c46b0d82488427985550abe19cc381800124fe0064006844d005a00d4003800500360a7400140358ce63dfc1cb80d50cf220da016c83f0ec603649d9401ba2de003c00381d1244219cc27784c3000e001428a8007000a347c607848301750036000867324421554381927f0032157c003909d001a006c060846f005a3d9c199829d063d00b6910855524fe19cc3818001001e18c48d4803b067d006e00080070619003684e9221000219cc2aa870324fe0064279803309de001c007840b01aa037c10c8f6700e6005419f80a9004218c4368800d0619006622680e511520f42000d221005a000410c909c800300b40ee800f005a157c360801b003219cc279800709de0114000800f1cda010430380a3004a0b5a00cc33d27610006235801909de19cc2aa86c1000e00b4279855f006a49fc226801b004a014c0004035803622148489160805b00d41589221006a011c01f826304c200b2023c0b90186062a01fc6c1007e181c09180a2807f13bc27981210ce61b04063814702da04bc2578607067a061402386c10246003c08684f30066066400880990b962b3a000c00f021a13cc01980070ce6458409c80011eee00fc01940478436427201ac673010600d4134811d08da014493f844d010600d43398269023a11b4028907324fe1c0c00386c10286181c02392251eee01241f4843c80a3001c29e819c809f19cc0078679008500d691080830d8211ac4958095006a048c09284f30066035408e80070ce61b041108679009212e40ff8fa7086e0b7c0608011013201ec2e58a408023001c008404d800e0012000c00103450126000811e808f00040c94045800206c2021c00102c1010600091e0807b00043e6403b80020d8201cc001137100d60008376806300041b1402f80023952016c001223500ae00088be805300040cd4027800203aa010c0010ab9006e0008264802f000432e40118a2a001600480110066005c00280cd1966006c2e28cb08037006c3608005002e28a40148bed0cea0a7c007822f09862e1402f80391951005e916801a80230f9c0454005801e0014010801b002e2edc0668bbd00522da400486c1005600444c6891100c62bec0d5829d0a022dda008c005002200cc0668027177900ae00d8005019a2ef400486c1002200cc14f80278b8a2ee2010c01b045e00145d080051769004600d8177000a005c5db8e93000a2ebc00b8bb700362e840668bbd01c6132c00480110f2213cc57d8215266d005e077801a800b006c00286b7005200ac010801706022c1a00bc02f0042006c00b802b2442130c00282c5004e248c596933308fa00b2013c02f0946006c0139220805f00840158029005e00d4018801a805f006c002818f12462cea010c021003600ac06681730052488426186b70116001414e8009031e00bc280803a807303fc01c403b803619cc6318c5703be00e623e80ba805f0f9c00d860301e61bcc017402b803603bc014802b183900c624780048043000400d86b701de001401080311af201645a140318042006c0148005244200c40c7813b223200d69948b408063006c35b800500620c045a34031803603340b9808b000a3d3401388690b8a2d12013c30f0115008600d80ef0052022c0108c1d004e30847a6802f8b8a307a010c0210057006c0778993002e19cc04580091a4a047407f84e11a9e49bc05d40218002090400b801b005219cc1aa80cd244200840b9829d005e15cc2fb80090056023c957909d147204ac10a819701d611ba017cc6b06860d643a7872d266634a200bc01b005e27d40778029142603340b9829d0062005c0e083cd01f500c64fa850101f500be00d800501de1adc1808a568057002400d82d906aa001423286732442023c07b80df0d3e054a014d16f00370074004801b08d6361200dc001000a002435d819b1696003c5df80751a5a03fc63790f50e5a1d3c398879d0116172c6be81bd196a006c14e8c2506b2040c1a08d832292) (ReplayFast.packedGroup 3 0xa7402e80170d7600a401684a30a7a119427d86a7016214f401080cd00320a7400d802d0d7601740178057002a00d404f9039004a0a3475f401f8946032c2328a3c803b002400e804c802f1ab435886090682156a006c01f0041001601986c9001a0a9c00280330fba05c40a483370322005c29d88a8800b001415c82af0d923a5c4548e53115a0402002c2a9000a008c2fc80270d4d008e15482b9055e0aec05c889b1152008c0f34005800a00c2019c005000d00c601c8006800b0c94019817f12de00140184033a36e13bc0ba88f9064a003c01d810d006e3e4c9b88f95006639ac06f83aa806f00dc1f18f948077)) (q (ReplayFast.packedGroup 1 0xa4008800d0055000e0048005009a145435d80070052006c01080cd0032007c02e8017000616f40058013072a005200bc6bb00520084066801900f6) (ReplayFast.packedGroup 0 0x24000800f003a001c00486bb0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28484 : (runProg 6 (evenMask 217) (s28484,get4 s28484 0) p28484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h11 h28 h30 h46 h52 h64 h75 h76 h84 h93 h102 h104 h106 h116 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28484 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4014 u76 76),Z7303,(R u1 Z4 1)⟩,⟨(R u84 Z948 84),(R (R Z4789 u76 76) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1848,Z5451,Z1848,Z1848⟩,⟨(R u126 Z2813 126),(R Z6362 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4258 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4942 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),(R Z5579 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z3058 121),(R (R (R Z6754 u11 11) u28 28) u75 75),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z459,(R Z4402 u93 93),Z459,Z459⟩,⟨(R (R Z1366 u11 11) u28 28),Z5206,(R (R Z1366 u11 11) u28 28),(R (R Z1366 u11 11) u28 28)⟩,⟨(R u46 Z2304 46),Z5691,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3439,Z6887,Z3439,Z3439⟩⟩,⟨⟨Z777,Z4603,Z777,Z777⟩,⟨Z1653,Z5340,Z1653,Z1653⟩,⟨(R u121 Z2551 121),Z5830,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3754,(R Z7072 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4055,Z7506,(R u65 Z28 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4823 u76 76) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1903 102),Z5484,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2865 127),Z6478,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4288,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1203 u20 20),(R (R Z4969 u93 93) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2160 u58 58),(R Z5612 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6785,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z599,Z4444,Z599,Z599⟩,⟨Z1433,Z5251,Z1433,Z1433⟩,⟨Z2402,(R Z5759 u106 106),Z2402,Z2402⟩,⟨Z3531,Z6924,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R Z5374 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2620 52),Z5857,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3805,Z7154,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R Z7648 u28 28),(R u1 Z45 1)⟩,⟨Z1076,(R (R Z4860 u76 76) u106 106),Z1076,Z1076⟩,⟨(R u7 Z1992 7),(R (R Z5511 u93 93) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z6638,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,Z5000,Z1232,Z1232⟩,⟨(R Z2241 u75 75),Z5638,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u126 Z3302 126),Z6812,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u46 Z670 46),Z4492,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨(R u127 Z2439 127),(R Z5779 u106 106),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3591,Z6978,Z3591,Z3591⟩⟩,⟨⟨Z864,Z4688,Z864,Z864⟩,⟨(R Z1762 u106 106),Z5397,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 Z2669 52),Z6006,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3860,(R (R Z7211 u11 11) u75 75),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4199 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1116,(R Z4884 u76 76),Z1116,Z1116⟩,⟨(R u104 Z2062 104),(R (R Z5549 u93 93) u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6731 u11 11) u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4359,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5036,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2257,Z5672,Z2257,Z2257⟩,⟨Z3352,(R Z6844 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z714 7),(R Z4567 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,Z5308,Z1633,Z1633⟩,⟨Z2499,Z5804,Z2499,Z2499⟩,⟨Z3647,(R (R Z7049 u11 11) u75 75),Z3647,Z3647⟩⟩,⟨⟨(R u84 Z905 84),(R Z4739 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1815,(R (R Z5421 u93 93) u106 106),Z1815,Z1815⟩,⟨(R (R Z2743 u54 54) u61 61),Z6142,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z3976 u76 76),(R (R (R Z7253 u11 11) u28 28) u75 75),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u76 76),Z7332,(R u1 Z14 1)⟩,⟨(R u84 Z997 84),(R Z4795 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1855 104),(R Z5467 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2825,Z6378,Z2825,Z2825⟩⟩,⟨⟨Z268,Z4264,Z268,Z268⟩,⟨(R u71 Z1161 71),Z4947,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2102 57),Z5589,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6758 u11 11) u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4410 u93 93),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1389,Z5215,Z1389,Z1389⟩,⟨(R (R Z2342 u110 110) u125 125),Z5696,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3472,Z6895,Z3472,Z3472⟩⟩,⟨⟨Z788,Z4616,Z788,Z788⟩,⟨Z1657,Z5346,Z1657,Z1657⟩,⟨(R u52 Z2576 52),Z5839,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3760,Z7076,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,Z7518,(R u65 Z32 65)⟩,⟨Z1023,(R Z4830 u76 76),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5489,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2874,Z6510,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z317 7),Z4294,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),Z4983,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2206,Z5617,Z2206,Z2206⟩,⟨(R u127 Z3255 127),Z6794,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z632,Z4452,Z632,Z632⟩,⟨Z1461,Z5256,Z1461,Z1461⟩,⟨(R Z2425 u63 63),(R Z5764 u106 106),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3550,Z6937,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z827 1),Z4658,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5378 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z5864,Z2652,Z2652⟩,⟨Z3823,(R (R Z7188 u11 11) u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4100,Z7672,(R u65 Z65 65)⟩,⟨Z1088,(R (R Z4865 u76 76) u106 106),Z1088,Z1088⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5523 u93 93),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u121 Z2949 121),Z6713,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4330 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5015 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z5644,Z2245,Z2245⟩,⟨(R u126 Z3306 126),(R Z6819 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z686,Z4506,Z686,Z686⟩,⟨(R u127 Z1586 127),Z5289,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u127 Z2444 127),(R Z5784 u106 106),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3610,Z7016,Z3610,Z3610⟩⟩,⟨⟨(R Z887 u20 20),Z4700,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,Z5401,Z1779,Z1779⟩,⟨(R u52 Z2677 52),Z6054,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3864,(R (R Z7227 u11 11) u75 75),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4214 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1123,(R Z4891 u76 76),Z1123,Z1123⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5560 u93 93),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u57 Z3021 57),Z6737,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4371 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z5040,Z1328,Z1328⟩,⟨Z2261,Z5676,Z2261,Z2261⟩,⟨Z3359,Z6856,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z739 71),(R Z4575 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,Z5319,Z1638,Z1638⟩,⟨(R u57 Z2509 57),Z5812,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7056,Z3663,Z3663⟩⟩,⟨⟨Z910,(R Z4746 u76 76),Z910,Z910⟩,⟨Z1820,Z5431,Z1820,Z1820⟩,⟨Z2761,(R (R (R Z6194 u11 11) u28 28) u75 75),Z2761,Z2761⟩,⟨(R Z3988 u76 76),(R (R Z7265 u11 11) u75 75),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4035 u76 76),(R Z7424 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z1002 84),(R (R Z4803 u76 76) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1868 u116 116),(R Z5471 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u127 Z2853 127),Z6418,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z287,(R Z4274 u106 106),Z287,Z287⟩,⟨(R u71 Z1169 71),(R Z4956 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5593,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3120,Z6764,Z3120,Z3120⟩⟩,⟨⟨(R Z491 u106 106),(R Z4416 u93 93),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1393 u75 75),(R Z5228 u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R Z2347 u125 125),Z5702,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,(R (R Z6905 u11 11) u75 75),Z3500,Z3500⟩⟩,⟨⟨Z800,Z4627,Z800,Z800⟩,⟨(R u1 Z1666 1),Z5354,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2607 u116 116),Z5844,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3778,Z7107,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4068 u93 93),(R Z7590 u28 28),(R u1 Z36 1)⟩,⟨Z1053,(R Z4840 u76 76),Z1053,Z1053⟩,⟨(R u102 Z1957 102),Z5494,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u104 Z2907 104),(R Z6546 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u71 Z321 71),Z4300,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1220 84),(R Z4992 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2220,Z5627,Z2220,Z2220⟩,⟨(R u127 (R Z3260 u125 125) 127),Z6803,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4474 u106 106),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5271 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u127 Z2430 127),(R Z5769 u106 106),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3568,Z6942,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),Z4668,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1735 u38 38),Z5386,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2660 u116 116),Z5958,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3830,(R (R (R Z7192 u11 11) u28 28) u75 75),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4112,(R Z7734 u28 28),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4871 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R Z5527 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),Z6717,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4338,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5019 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,(R Z5663 u106 106),Z2249,Z2249⟩,⟨Z3323,Z6826,Z3323,Z3323⟩⟩,⟨⟨(R Z700 u110 110),(R Z4556 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1598 127),Z5294,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u46 Z2458 46),Z5791,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3616,(R (R Z7040 u11 11) u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u84 Z894 84),Z4712,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1791,Z5406,Z1791,Z1791⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6078,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3881,(R (R Z7235 u11 11) u75 75),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4236,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1127,(R Z4899 u76 76),Z1127,Z1127⟩,⟨(R u104 Z2073 104),(R Z5566 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3034 57),Z6744,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4383 u93 93) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,Z5048,Z1339,Z1339⟩,⟨Z2276,Z5681,Z2276,Z2276⟩,⟨Z3382,Z6865,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4582 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1642,Z5324,Z1642,Z1642⟩,⟨(R u121 Z2535 121),Z5819,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3715,Z7060,Z3715,Z3715⟩⟩,⟨⟨Z935,(R (R Z4774 u76 76) u106 106),Z935,Z935⟩,⟨Z1827,Z5441,Z1827,Z1827⟩,⟨(R Z2770 u125 125),(R (R Z6210 u11 11) u75 75),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨(R (R Z3996 u76 76) u93 93),(R (R Z7279 u11 11) u75 75),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4040 u76 76),Z7470,(R u65 Z24 65)⟩,⟨(R u84 Z1010 84),(R Z4811 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1898 102),Z5479,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u127 Z2859 127),Z6450,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u102 Z292 102),Z4283,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1175 71),Z4961,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u46 Z2147 46),(R Z5608 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3203 126),Z6768,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z564,(R Z4431 u106 106),Z564,Z564⟩,⟨(R u84 Z1425 84),Z5241,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5754 u106 106),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3519,Z6918,Z3519,Z3519⟩⟩,⟨⟨(R Z807 u76 76),Z4636,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1689 65),Z5358,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),Z5850,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3799,(R Z7134 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4083 u106 106),Z7639,(R u1 Z40 1)⟩,⟨Z1072,(R Z4844 u76 76),Z1072,Z1072⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5501,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u104 Z2924 104),Z6602,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z326 71),Z4306,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),Z4996,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2237 u75 75),Z5633,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z6808 u28 28),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z654,Z4482,Z654,Z654⟩,⟨(R u126 Z1544 126),(R Z5275 u106 106),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2434,(R Z5774 u106 106),Z2434,Z2434⟩,⟨Z3575,Z6965,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z853 65),Z4682,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1750 102),Z5392,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2664 u116 116),Z5986,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3841,(R (R Z7203 u11 11) u75 75),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z88,Z4191,(R Z7753 u28 28),Z88⟩,⟨Z1107,(R Z4879 u76 76),Z1107,Z1107⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z5544 u93 93) u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u121 Z2962 121),Z6724,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4350,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1288,Z5030,Z1288,Z1288⟩,⟨Z2253,(R Z5667 u106 106),Z2253,Z2253⟩,⟨Z3337,Z6838,Z3337,Z3337⟩⟩,⟨⟨(R Z704 u110 110),(R Z4562 u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5300,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2488 104),Z5797,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3633,(R (R Z7044 u11 11) u75 75),Z3633,Z3633⟩⟩,⟨⟨(R u84 Z901 84),Z4724,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1799,Z5412,Z1799,Z1799⟩,⟨Z2719,Z6114,Z2719,Z2719⟩,⟨Z3955,(R (R (R Z7248 u11 11) u28 28) u75 75),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4247,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z4930,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2081 104),(R Z5572 u93 93),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z3048 121),(R (R Z6750 u11 11) u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z452,(R Z4396 u93 93),Z452,Z452⟩,⟨(R (R Z1362 u11 11) u28 28),(R Z5198 u106 106),(R (R Z1362 u11 11) u28 28),(R (R Z1362 u11 11) u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5687,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3388,Z6878,Z3388,Z3388⟩⟩,⟨⟨Z770,Z4592,Z770,Z770⟩,⟨Z1649,(R Z5333 u93 93),Z1649,Z1649⟩,⟨(R u121 Z2544 121),Z5824,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3738,Z7068,Z3738,Z3738⟩⟩,⟨⟨(R Z942 u20 20),(R Z4778 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u52 Z1834 52),Z5447,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6318,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨(R Z4004 u76 76),Z7296,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4020 u76 76),Z7308,(R u1 Z6 1)⟩,⟨(R u84 Z950 84),(R Z4792 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1849 104),Z5452,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6366,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4260 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z4944,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z5582 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),(R (R Z6755 u11 11) u75 75),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z460,(R Z4403 u93 93),Z460,Z460⟩,⟨Z1368,Z5210,Z1368,Z1368⟩,⟨Z2310,Z5693,Z2310,Z2310⟩,⟨Z3441,Z6889,Z3441,Z3441⟩⟩,⟨⟨Z780,Z4610,Z780,Z780⟩,⟨Z1654,(R Z5342 u106 106),Z1654,Z1654⟩,⟨Z2556,Z5833,Z2556,Z2556⟩,⟨Z3756,Z7073,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,Z7508,(R u65 Z29 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4826 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1905 102),Z5485,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2866 127),(R Z6494 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4290,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R Z4971 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2189,(R Z5613 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3245 127),Z6786,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z609,Z4446,Z609,Z609⟩,⟨(R u84 Z1435 84),Z5252,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2408,(R Z5761 u106 106),Z2408,Z2408⟩,⟨Z3534,Z6925,Z3534,Z3534⟩⟩,⟨⟨(R u1 Z817 1),Z4650,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5375 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2623 52),Z5858,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3806,Z7155,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,Z7653,(R u65 Z62 65)⟩,⟨Z1077,(R (R Z4861 u76 76) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5514 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),Z6650,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4318,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5012 u106 106),Z1235,Z1235⟩,⟨Z2242,Z5639,Z2242,Z2242⟩,⟨(R u126 Z3303 126),Z6815,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z679,Z4494,Z679,Z679⟩,⟨Z1554,Z5286,Z1554,Z1554⟩,⟨Z2440,(R Z5780 u106 106),Z2440,Z2440⟩,⟨Z3593,Z6981,Z3593,Z3593⟩⟩,⟨⟨Z873,Z4695,Z873,Z873⟩,⟨Z1765,Z5398,Z1765,Z1765⟩,⟨(R u52 Z2671 52),Z6014,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3861,(R (R (R Z7217 u11 11) u28 28) u75 75),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,(R Z4886 u76 76),Z1118,Z1118⟩,⟨(R u104 Z2064 104),(R Z5551 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6732,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4362,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5037,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2258,Z5673,Z2258,Z2258⟩,⟨Z3353,(R Z6845 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R Z4568 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1634,Z5310,Z1634,Z1634⟩,⟨(R u104 Z2500 104),Z5805,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3649,(R (R Z7050 u11 11) u75 75),Z3649,Z3649⟩⟩,⟨⟨(R u84 Z906 84),(R (R Z4741 u76 76) u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1816,(R Z5423 u93 93),Z1816,Z1816⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6174 u11 11) u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3983 u76 76),(R (R (R Z7254 u11 11) u28 28) u75 75),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4027 u76 76),(R Z7353 u28 28),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R Z4796 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1857 104),(R Z5468 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2826,Z6386,Z2826,Z2826⟩⟩,⟨⟨(R Z269 u38 38),Z4266,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1163 71),Z4949,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),Z5590,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3116,(R (R Z6760 u11 11) u75 75),Z3116,Z3116⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4411 u93 93),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1390 u75 75),Z5220,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5698,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3489,Z6897,Z3489,Z3489⟩⟩,⟨⟨Z794,Z4622,Z794,Z794⟩,⟨Z1658,Z5348,Z1658,Z1658⟩,⟨(R (R Z2585 u54 54) u58 58),Z5840,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3762,Z7078,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4062,(R Z7568 u28 28),(R u65 Z33 65)⟩,⟨Z1032,(R Z4832 u76 76),Z1032,Z1032⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5490,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2878,Z6518,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z318 71),Z4296,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),Z4984,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2212 u11 11),Z5618,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u127 Z3257 127),Z6795,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z638,Z4458,Z638,Z638⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5268 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2427 u63 63),(R Z5765 u106 106),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3563,Z6938,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z830 1),Z4660,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1706,(R Z5379 u106 106),Z1706,Z1706⟩,⟨Z2655,Z5866,Z2655,Z2655⟩,⟨Z3824,(R (R Z7189 u11 11) u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,Z7677,(R u65 Z66 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4866 u76 76) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5524 u93 93),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u121 Z2951 121),(R (R Z6714 u11 11) u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4331 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1250 57),(R Z5016 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2246,Z5645,Z2246,Z2246⟩,⟨Z3318,Z6820,Z3318,Z3318⟩⟩,⟨⟨Z689,Z4508,Z689,Z689⟩,⟨(R u127 Z1588 127),Z5290,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2446 127),(R Z5786 u106 106),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3613,(R (R Z7037 u11 11) u75 75),Z3613,Z3613⟩⟩,⟨⟨(R Z888 u20 20),Z4702,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1787,Z5403,Z1787,Z1787⟩,⟨(R u52 Z2678 52),Z6058,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3866,(R (R (R Z7228 u11 11) u28 28) u75 75),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z163,(R Z4215 u106 106),Z163,Z163⟩,⟨Z1124,(R Z4892 u76 76),Z1124,Z1124⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5562 u93 93),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u57 Z3022 57),(R Z6738 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4374 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z5042,Z1336,Z1336⟩,⟨Z2262,Z5677,Z2262,Z2262⟩,⟨Z3372,Z6859,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z740 71),(R Z4576 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1639,Z5320,Z1639,Z1639⟩,⟨(R u57 Z2512 57),Z5814,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,Z7057,Z3666,Z3666⟩⟩,⟨⟨Z915,(R Z4748 u76 76),Z915,Z915⟩,⟨(R u52 Z1821 52),(R Z5433 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2766 u125 125),(R (R Z6198 u11 11) u75 75),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨(R Z3990 u76 76),(R (R Z7269 u11 11) u75 75),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4036 u76 76),Z7427,(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R Z4805 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z5473,Z1871,Z1871⟩,⟨Z2854,Z6422,Z2854,Z2854⟩⟩,⟨⟨(R u102 Z288 102),(R Z4275 u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1171 71),Z4958,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5594,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3123 u116 116),Z6765,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4422,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1421,Z5235,Z1421,Z1421⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5703,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3501,(R (R Z6906 u11 11) u75 75),Z3501,Z3501⟩⟩,⟨⟨Z804,Z4628,Z804,Z804⟩,⟨(R u1 Z1672 1),Z5355,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),Z5845,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3780,(R Z7129 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4074,(R Z7596 u28 28),(R u1 Z37 1)⟩,⟨Z1056,(R Z4841 u76 76),Z1056,Z1056⟩,⟨(R u102 Z1960 102),Z5496,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u104 Z2912 104),(R Z6554 u28 28),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 Z322 71),Z4302,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1221 84),Z4993,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2221,Z5629,Z2221,Z2221⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6805,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4476 u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),(R Z5272 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2431,(R Z5770 u106 106),Z2431,Z2431⟩,⟨Z3570,Z6950,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z847 65),Z4674,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1739 102),Z5387,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2661 u116 116),(R (R Z5962 u11 11) u75 75),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3833,(R (R Z7194 u11 11) u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R Z7741 u28 28),(R u65 Z70 65)⟩,⟨Z1103,(R Z4873 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5529 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6718,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4342,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),Z5021,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2250,(R Z5664 u106 106),Z2250,Z2250⟩,⟨Z3326,Z6828,Z3326,Z3326⟩⟩,⟨⟨(R Z701 u110 110),(R Z4558 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1600 u93 93),Z5295,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5793,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3617,(R (R Z7041 u11 11) u75 75),Z3617,Z3617⟩⟩,⟨⟨Z895,Z4715,Z895,Z895⟩,⟨Z1792,Z5408,Z1792,Z1792⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6086,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,⟨(R Z3935 u106 106),(R (R Z7239 u11 11) u75 75),(R Z3935 u106 106),(R Z3935 u106 106)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4243,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1128,(R Z4901 u76 76),Z1128,Z1128⟩,⟨(R u104 Z2074 104),(R Z5567 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6745,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4384 u93 93) u106 106),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1340,Z5049,Z1340,Z1340⟩,⟨Z2285,Z5682,Z2285,Z2285⟩,⟨Z3384,Z6866,Z3384,Z3384⟩⟩,⟨⟨(R Z754 u75 75),(R Z4583 u106 106),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1643,Z5325,Z1643,Z1643⟩,⟨(R u121 Z2538 121),Z5820,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3716,Z7061,Z3716,Z3716⟩⟩,⟨⟨(R Z938 u20 20),(R Z4775 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 Z1828 52),(R Z5444 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2771 u125 125),(R (R Z6218 u11 11) u75 75),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z3998 u76 76),(R (R Z7287 u11 11) u75 75),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4042 u76 76),Z7501,(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z4816 u76 76) u93 93) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1899 102),Z5481,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2860 127),(R Z6454 u28 28),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u102 Z293 102),Z4284,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1182,Z4963,Z1182,Z1182⟩,⟨(R u46 Z2149 46),(R Z5609 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3204 126),(R Z6769 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4432 u106 106),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1427,(R Z5248 u106 106),Z1427,Z1427⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5755 u106 106),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3521,Z6920,Z3521,Z3521⟩⟩,⟨⟨Z808,Z4638,Z808,Z808⟩,⟨(R u65 Z1692 65),Z5359,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z5853,Z2613,Z2613⟩,⟨Z3800,Z7145,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4084 u106 106),Z7642,(R u1 Z41 1)⟩,⟨(R Z1073 u93 93),(R Z4846 u76 76),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1969 102),Z5504,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2926 u116 116),Z6606,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4307,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),Z4997,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2238 u75 75),Z5634,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6809,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u46 Z656 46),Z4484,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1545 126),Z5277,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2435 127),(R Z5775 u106 106),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3578,(R Z6972 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u65 Z854 65),Z4683,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1751 102),Z5393,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2665,(R Z5990 u28 28),Z2665,Z2665⟩,⟨Z3854,(R (R Z7204 u11 11) u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4192,(R Z7755 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z4880 u76 76),Z1108,Z1108⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5545 u93 93) u106 106),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u121 Z2963 121),Z6725,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4352,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1296,Z5031,Z1296,Z1296⟩,⟨Z2254,(R Z5668 u106 106),Z2254,Z2254⟩,⟨Z3339,(R Z6840 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z705,(R Z4564 u106 106),Z705,Z705⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2489 104),Z5799,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3642,(R (R Z7045 u11 11) u75 75),Z3642,Z3642⟩⟩,⟨⟨(R u84 Z902 84),(R Z4736 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1805,Z5413,Z1805,Z1805⟩,⟨Z2735,Z6126,Z2735,Z2735⟩,⟨Z3967,(R (R (R Z7249 u11 11) u28 28) u75 75),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4248,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z4932,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5574 u93 93),Z2083,Z2083⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z6751 u11 11) u75 75),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z453,(R Z4398 u93 93),Z453,Z453⟩,⟨(R Z1363 u28 28),Z5200,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5688,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3433,(R (R Z6884 u11 11) u75 75),Z3433,Z3433⟩⟩,⟨⟨Z771,Z4594,Z771,Z771⟩,⟨Z1650,(R Z5334 u93 93),Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z5825,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3741,Z7069,Z3741,Z3741⟩⟩,⟨⟨(R u84 Z944 84),(R Z4781 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u52 Z1838 52),Z5448,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 Z2807 126),Z6334,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R (R Z4010 u76 76) u106 106),(R Z7297 u28 28),(R (R Z4010 u76 76) u106 106),(R (R Z4010 u76 76) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4022 u76 76),Z7309,(R u1 Z7 1)⟩,⟨(R u84 Z952 84),(R Z4793 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1851 104),(R Z5465 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2816 126),Z6370,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4262,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z4945,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),(R Z5584 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3060 121),(R (R Z6756 u11 11) u75 75),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z472,(R Z4404 u93 93),Z472,Z472⟩,⟨Z1372,(R Z5212 u106 106),Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z5694,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3445,Z6892,Z3445,Z3445⟩⟩,⟨⟨Z782,Z4612,Z782,Z782⟩,⟨Z1655,Z5344,Z1655,Z1655⟩,⟨Z2560,Z5835,Z2560,Z2560⟩,⟨Z3758,Z7074,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4058,Z7513,(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4828 u76 76) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1914,Z5486,Z1914,Z1914⟩,⟨(R u127 Z2868 127),Z6502,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z309 7),Z4291,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1209 84),(R Z4972 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2194,(R Z5614 u106 106),Z2194,Z2194⟩,⟨(R u127 Z3246 127),Z6789,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z621,Z4447,Z621,Z621⟩,⟨(R u84 Z1438 84),Z5253,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2423,(R Z5762 u106 106),Z2423,Z2423⟩,⟨Z3546,Z6928,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5376 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z5860,Z2629,Z2629⟩,⟨Z3809,(R (R Z7174 u11 11) u75 75),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,Z7654,(R u65 Z63 65)⟩,⟨Z1079,(R (R Z4862 u76 76) u106 106),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5515 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),Z6658,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4319,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5013 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,Z5640,Z2243,Z2243⟩,⟨(R u126 Z3304 126),Z6817,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z681,Z4502,Z681,Z681⟩,⟨Z1558,Z5287,Z1558,Z1558⟩,⟨(R u127 Z2441 127),(R Z5781 u106 106),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3594,Z6983,Z3594,Z3594⟩⟩,⟨⟨Z882,Z4696,Z882,Z882⟩,⟨Z1770,Z5399,Z1770,Z1770⟩,⟨(R u52 Z2672 52),Z6026,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3862,(R (R Z7218 u11 11) u75 75),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4204,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R Z4887 u76 76),Z1119,Z1119⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5553 u93 93),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z3018,Z6733,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4363,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1322,Z5038,Z1322,Z1322⟩,⟨Z2259,Z5674,Z2259,Z2259⟩,⟨Z3355,(R Z6847 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),(R Z4570 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,Z5315,Z1635,Z1635⟩,⟨(R Z2503 u110 110),Z5808,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3651,Z7053,Z3651,Z3651⟩⟩,⟨⟨Z907,(R Z4743 u76 76),Z907,Z907⟩,⟨Z1817,(R Z5424 u93 93),Z1817,Z1817⟩,⟨Z2748,(R (R Z6178 u11 11) u75 75),Z2748,Z2748⟩,⟨(R Z3984 u76 76),(R (R Z7258 u11 11) u75 75),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u76 76),Z7407,(R u1 Z18 1)⟩,⟨(R u84 Z999 84),(R Z4797 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1859,(R Z5469 u106 106),Z1859,Z1859⟩,⟨(R Z2851 u63 63),Z6390,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4267,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1165 71),Z4950,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5591,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3118 u116 116),(R (R Z6761 u11 11) u75 75),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R Z4412 u93 93),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨(R Z1391 u75 75),(R Z5223 u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5699,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3491,(R (R Z6901 u11 11) u75 75),Z3491,Z3491⟩⟩,⟨⟨Z798,Z4624,Z798,Z798⟩,⟨Z1659,Z5349,Z1659,Z1659⟩,⟨Z2592,Z5841,Z2592,Z2592⟩,⟨Z3763,Z7083,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4064,Z7577,(R u65 Z34 65)⟩,⟨Z1038,(R Z4835 u76 76),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5491,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u52 Z2885 52),(R Z6538 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4297,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,Z4985,Z1217,Z1217⟩,⟨(R Z2213 u11 11),Z5625,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6799,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R Z646 u93 93),Z4462,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5269 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,(R Z5766 u106 106),Z2428,Z2428⟩,⟨Z3564,Z6939,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),Z4662,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,(R Z5380 u106 106),Z1712,Z1712⟩,⟨Z2657,Z5869,Z2657,Z2657⟩,⟨Z3827,(R (R Z7190 u11 11) u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4104,Z7684,(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4869 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5525 u93 93),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z2952 121),Z6715,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4332 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z5017 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2247,Z5648,Z2247,Z2247⟩,⟨Z3319,Z6822,Z3319,Z3319⟩⟩,⟨⟨Z690,(R Z4554 u106 106),Z690,Z690⟩,⟨(R u127 Z1589 127),Z5292,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2449,Z5789,Z2449,Z2449⟩,⟨Z3614,(R (R Z7038 u11 11) u75 75),Z3614,Z3614⟩⟩,⟨⟨(R u84 Z891 84),Z4703,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1788,Z5404,Z1788,Z1788⟩,⟨(R u52 Z2680 52),(R Z6062 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3868,(R (R Z7232 u11 11) u75 75),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4216 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1125,(R Z4895 u76 76),Z1125,Z1125⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5563 u93 93),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u57 Z3032 57),Z6740,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4376 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5044,Z1337,Z1337⟩,⟨Z2273,Z5678,Z2273,Z2273⟩,⟨Z3373,Z6860,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z745 71),(R Z4578 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1640,Z5322,Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z5817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,(R Z7058 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z917,(R Z4749 u76 76),Z917,Z917⟩,⟨Z1822,Z5435,Z1822,Z1822⟩,⟨(R Z2767 u125 125),(R (R Z6202 u11 11) u75 75),(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨(R (R Z3994 u76 76) u93 93),(R (R Z7274 u11 11) u75 75),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4038 u76 76),Z7461,(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z4808 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1893 u38 38),Z5476,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z6434,Z2855,Z2855⟩⟩,⟨⟨(R u102 Z289 102),(R Z4276 u106 106),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1172 71),Z4959,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2131 u106 106),Z5595,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3200 126),Z6766,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,Z4424,Z557,Z557⟩,⟨(R u84 Z1422 84),(R Z5237 u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5705,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3505,(R (R Z6910 u11 11) u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z805 u76 76),Z4630,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u1 Z1674 1),Z5356,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2610 u116 116),Z5847,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3783,(R Z7130 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4076,(R Z7633 u28 28),(R u1 Z38 1)⟩,⟨Z1062,(R Z4842 u76 76),Z1062,Z1062⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5497,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2913,(R Z6566 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z324 71),Z4303,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,Z4994,Z1222,Z1222⟩,⟨Z2223,Z5630,Z2223,Z2223⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6806,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z652,Z4478,Z652,Z652⟩,⟨(R u126 Z1541 126),(R Z5273 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,(R Z5771 u106 106),Z2432,Z2432⟩,⟨Z3572,Z6953,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z849 65),Z4676,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1741,Z5390,Z1741,Z1741⟩,⟨(R Z2662 u116 116),Z5974,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3835,(R (R Z7195 u11 11) u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R Z7744 u28 28),(R u65 Z71 65)⟩,⟨Z1104,(R Z4874 u76 76),Z1104,Z1104⟩,⟨(R u71 Z2022 71),(R Z5530 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6719,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4346,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),Z5022,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2251,(R Z5665 u106 106),Z2251,Z2251⟩,⟨Z3333,Z6832,Z3333,Z3333⟩⟩,⟨⟨(R Z702 u110 110),(R Z4559 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨(R u104 Z2485 104),Z5794,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3619,(R (R Z7042 u11 11) u75 75),Z3619,Z3619⟩⟩,⟨⟨Z897,Z4716,Z897,Z897⟩,⟨Z1794,Z5409,Z1794,Z1794⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6098,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,⟨Z3939,(R (R Z7241 u11 11) u75 75),Z3939,Z3939⟩⟩⟩,⟨⟨⟨Z194,Z4244,Z194,Z194⟩,⟨(R u7 Z1132 7),(R Z4927 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2075 104),(R Z5569 u93 93),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u121 Z3046 121),(R (R Z6748 u11 11) u75 75),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z440,(R Z4391 u93 93),Z440,Z440⟩,⟨Z1341,Z5054,Z1341,Z1341⟩,⟨(R Z2289 u106 106),Z5684,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3385,Z6868,Z3385,Z3385⟩⟩,⟨⟨Z758,(R Z4584 u106 106),Z758,Z758⟩,⟨Z1644,(R (R Z5330 u93 93) u106 106),Z1644,Z1644⟩,⟨(R u121 Z2541 121),Z5821,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3718,Z7062,Z3718,Z3718⟩⟩,⟨⟨(R Z940 u20 20),(R Z4776 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 Z1832 52),Z5445,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u126 Z2800 126),(R Z6254 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R Z3999 u76 76),Z7293,(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4043 u76 76),(R Z7502 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R (R Z4818 u76 76) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1900 102),Z5482,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2862 127),Z6462,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z294,Z4286,Z294,Z294⟩,⟨Z1197,Z4964,Z1197,Z1197⟩,⟨Z2151,(R Z5610 u106 106),Z2151,Z2151⟩,⟨(R u126 Z3206 126),Z6772,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),Z4438,(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨(R u84 Z1429 84),Z5249,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5756 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3527,Z6921,Z3527,Z3527⟩⟩,⟨⟨(R Z809 u76 76),Z4640,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1694 65),Z5360,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2616 52),Z5854,(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3801,Z7146,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4086,(R Z7643 u28 28),(R u1 Z42 1)⟩,⟨(R Z1074 u93 93),(R Z4847 u76 76),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5506,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2939 57),Z6614,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4308,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),Z4998,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2239 u75 75),Z5635,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6810,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z657,Z4486,Z657,Z657⟩,⟨(R u126 Z1546 126),Z5279,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2437 127),(R Z5776 u106 106),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3579,Z6973,Z3579,Z3579⟩⟩,⟨⟨(R u65 Z856 65),Z4686,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,Z5394,Z1754,Z1754⟩,⟨(R u52 Z2667 52),Z5998,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3858,(R (R (R Z7205 u11 11) u28 28) u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4196,Z7799,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1113,(R Z4881 u76 76),Z1113,Z1113⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5546 u93 93) u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6728,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4356,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5033,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2255,(R Z5669 u106 106),Z2255,Z2255⟩,⟨Z3341,(R Z6841 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z707 7),(R Z4565 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5304,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u104 Z2497 104),Z5800,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3644,(R (R Z7046 u11 11) u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z4737 u76 76) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1813,Z5415,Z1813,Z1813⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6130 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z3974 u76 76),(R (R (R Z7250 u11 11) u28 28) u75 75),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4254,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z4935,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5575 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z6752 u11 11) u75 75),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z454,(R Z4399 u93 93),Z454,Z454⟩,⟨(R (R Z1364 u11 11) u28 28),Z5201,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5689,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3434,Z6885,Z3434,Z3434⟩⟩,⟨⟨Z774,Z4598,Z774,Z774⟩,⟨Z1651,(R Z5336 u93 93),Z1651,Z1651⟩,⟨(R u121 Z2548 121),Z5826,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3750,Z7070,Z3750,Z3750⟩⟩,⟨⟨(R u84 Z945 84),(R Z4782 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1845 104),Z5449,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2809 126),Z6354,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4011 u76 76) u106 106),Z7299,(R (R Z4011 u76 76) u106 106),(R (R Z4011 u76 76) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4024 u76 76),(R Z7310 u28 28),(R u1 Z13 1)⟩,⟨Z969,(R Z4794 u76 76),Z969,Z969⟩,⟨Z1853,(R Z5466 u106 106),Z1853,Z1853⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6374,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z247,Z4263,Z247,Z247⟩,⟨(R u71 Z1158 71),Z4946,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2099 57),(R Z5588 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3071,(R (R Z6757 u11 11) u75 75),Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4406 u93 93),Z483,Z483⟩,⟨(R Z1388 u75 75),Z5214,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2336,Z5695,Z2336,Z2336⟩,⟨Z3446,Z6894,Z3446,Z3446⟩⟩,⟨⟨Z787,Z4614,Z787,Z787⟩,⟨Z1656,Z5345,Z1656,Z1656⟩,⟨(R u52 Z2564 52),Z5838,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3759,Z7075,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4059,Z7516,(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4829 u76 76),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1923,Z5488,Z1923,Z1923⟩,⟨(R u127 Z2869 127),Z6506,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4292,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1210,(R Z4981 u106 106),Z1210,Z1210⟩,⟨Z2200,(R Z5615 u106 106),Z2200,Z2200⟩,⟨(R u127 Z3254 127),Z6793,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z629,Z4450,Z629,Z629⟩,⟨(R Z1443 u76 76),Z5255,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R Z2424 u63 63),(R Z5763 u106 106),(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3547,Z6934,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z825 1),Z4655,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),(R Z5377 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z5863,Z2651,Z2651⟩,⟨Z3821,(R (R Z7176 u11 11) u75 75),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,Z7666,(R u65 Z64 65)⟩,⟨Z1082,(R (R Z4863 u76 76) u106 106),Z1082,Z1082⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5522 u93 93) u106 106),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6698,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4322,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R Z5014 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,Z5641,Z2244,Z2244⟩,⟨(R u126 Z3305 126),Z6818,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z684,Z4504,Z684,Z684⟩,⟨(R Z1577 u63 63),Z5288,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2443 127),(R Z5783 u106 106),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3596,Z6988,Z3596,Z3596⟩⟩,⟨⟨Z884,Z4698,Z884,Z884⟩,⟨Z1773,Z5400,Z1773,Z1773⟩,⟨(R u52 Z2674 52),Z6046,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3863,(R (R Z7223 u11 11) u75 75),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z141,Z4206,Z141,Z141⟩,⟨Z1121,(R Z4889 u76 76),Z1121,Z1121⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5559 u93 93),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u57 Z3020 57),Z6735,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4364,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1326,Z5039,Z1326,Z1326⟩,⟨Z2260,Z5675,Z2260,Z2260⟩,⟨Z3357,Z6849,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),(R Z4571 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R Z5317 u106 106),Z1637,Z1637⟩,⟨Z2507,Z5809,Z2507,Z2507⟩,⟨Z3661,Z7054,Z3661,Z3661⟩⟩,⟨⟨Z908,(R Z4745 u76 76),Z908,Z908⟩,⟨Z1818,(R Z5429 u93 93),Z1818,Z1818⟩,⟨Z2757,(R (R Z6182 u11 11) u75 75),Z2757,Z2757⟩,⟨(R Z3986 u76 76),(R (R Z7261 u11 11) u75 75),(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4030 u76 76),Z7419,(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),(R Z4801 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1862 104),(R Z5470 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2852,Z6398,Z2852,Z2852⟩⟩,⟨⟨(R Z272 u38 38),Z4268,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u71 Z1167 71),Z4954,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),Z5592,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3119 u116 116),(R (R Z6763 u11 11) u75 75),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4415 u93 93),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1392 u75 75),(R (R Z5225 u93 93) u106 106),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5700,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3498,(R (R Z6903 u11 11) u75 75),Z3498,Z3498⟩⟩,⟨⟨Z799,Z4626,Z799,Z799⟩,⟨(R u1 Z1663 1),(R Z5353 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,Z5843,Z2596,Z2596⟩,⟨Z3764,Z7084,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z35,(R Z4067 u93 93),(R Z7588 u28 28),Z35⟩,⟨Z1046,(R (R Z4839 u76 76) u106 106),Z1046,Z1046⟩,⟨(R u102 Z1956 102),Z5492,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),(R Z6542 u28 28),(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4298,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),Z4986,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2216,Z5626,Z2216,Z2216⟩,⟨(R u127 (R Z3259 u125 125) 127),Z6802,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R Z649 u93 93),Z4464,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5270 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2429,(R Z5768 u106 106),Z2429,Z2429⟩,⟨Z3566,Z6940,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5382,Z1726,Z1726⟩,⟨Z2658,Z5954,Z2658,Z2658⟩,⟨Z3829,(R (R Z7191 u11 11) u75 75),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R Z7688 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4870 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5526 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6716,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4334,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R Z5018 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,Z5650,Z2248,Z2248⟩,⟨Z3322,Z6823,Z3322,Z3322⟩⟩,⟨⟨Z695,(R Z4555 u106 106),Z695,Z695⟩,⟨(R u127 Z1597 127),Z5293,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2454,Z5790,Z2454,Z2454⟩,⟨Z3615,(R (R Z7039 u11 11) u75 75),Z3615,Z3615⟩⟩,⟨⟨(R u84 Z892 84),Z4704,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1790,Z5405,Z1790,Z1790⟩,⟨(R u52 Z2683 52),Z6074,(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3875,(R (R Z7234 u11 11) u75 75),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4228,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1126,(R Z4896 u76 76),Z1126,Z1126⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5564 u93 93),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u57 Z3033 57),Z6741,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4382 u93 93) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z5045,Z1338,Z1338⟩,⟨Z2274,Z5680,Z2274,Z2274⟩,⟨Z3375,Z6863,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z746 71),(R Z4580 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,Z5323,Z1641,Z1641⟩,⟨(R u57 Z2524 57),Z5818,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3712,Z7059,Z3712,Z3712⟩⟩,⟨⟨Z932,(R Z4772 u76 76),Z932,Z932⟩,⟨(R u52 Z1826 52),Z5436,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2769 u125 125),(R (R Z6206 u11 11) u75 75),(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨(R (R Z3995 u76 76) u93 93),(R (R Z7275 u11 11) u75 75),(R (R Z3995 u76 76) u93 93),(R (R Z3995 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4039 u76 76),Z7464,(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R Z4810 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1894 u38 38),Z5478,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2856 127),Z6446,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4278,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1174 71),Z4960,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2143 46),Z5596,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3201 126),Z6767,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z561,(R Z4430 u106 106),Z561,Z561⟩,⟨Z1424,Z5240,Z1424,Z1424⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5753 u106 106),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3506,(R (R Z6913 u11 11) u75 75),Z3506,Z3506⟩⟩,⟨⟨(R Z806 u76 76),Z4631,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u1 Z1675 1),Z5357,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2611,Z5848,Z2611,Z2611⟩,⟨Z3793,(R Z7133 u28 28),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4082 u106 106),Z7634,(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z4843 u76 76),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5500,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u104 Z2914 104),Z6586,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z325 71),Z4304,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1223,Z4995,Z1223,Z1223⟩,⟨Z2236,Z5632,Z2236,Z2236⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6807,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z653,Z4480,Z653,Z653⟩,⟨(R u126 Z1542 126),(R Z5274 u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2433 127),(R Z5772 u106 106),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3574,Z6955,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z851 65),Z4678,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1744 102),Z5391,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2663 u116 116),Z5982,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3837,(R (R Z7198 u11 11) u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z87,Z4116,(R Z7750 u28 28),Z87⟩,⟨Z1105,(R Z4877 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5543 u93 93) u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),Z6720,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4347,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u93 93),Z5029,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2252,(R Z5666 u106 106),Z2252,Z2252⟩,⟨Z3335,Z6836,Z3335,Z3335⟩⟩,⟨⟨(R Z703 u110 110),(R Z4560 u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1614,Z5298,Z1614,Z1614⟩,⟨Z2487,Z5796,Z2487,Z2487⟩,⟨Z3620,(R (R (R Z7043 u11 11) u28 28) u75 75),Z3620,Z3620⟩⟩,⟨⟨Z899,Z4722,Z899,Z899⟩,⟨Z1797,Z5410,Z1797,Z1797⟩,⟨(R u52 (R Z2692 u20 20) 52),(R (R Z6102 u11 11) u75 75),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3947,(R (R Z7244 u11 11) u75 75),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4246,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z4929,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2076 104),(R Z5570 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3047 121),(R (R Z6749 u11 11) u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z443,(R Z4394 u93 93),Z443,Z443⟩,⟨Z1352,Z5196,Z1352,Z1352⟩,⟨(R (R Z2290 u76 76) u106 106),Z5685,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3386,Z6871,Z3386,Z3386⟩⟩,⟨⟨Z764,Z4590,Z764,Z764⟩,⟨Z1646,(R Z5332 u93 93),Z1646,Z1646⟩,⟨(R u121 Z2542 121),Z5823,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,Z7064,Z3722,Z3722⟩⟩,⟨⟨(R Z941 u20 20),(R Z4777 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1833,Z5446,Z1833,Z1833⟩,⟨(R u126 Z2803 126),Z6262,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4002 u76 76),Z7295,(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4044 u76 76),Z7503,(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4820 u76 76) u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1902 102),Z5483,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2863,Z6466,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z302 7),Z4287,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1202,(R Z4967 u93 93),Z1202,Z1202⟩,⟨(R u46 Z2154 46),(R Z5611 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3208 126),Z6773,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z571 u11 11) u28 28),Z4442,(R (R Z571 u11 11) u28 28),(R (R Z571 u11 11) u28 28)⟩,⟨(R u84 Z1431 84),Z5250,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,(R Z5758 u106 106),Z2401,Z2401⟩,⟨Z3530,(R Z6922 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z810 u76 76),Z4643,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1695 65),Z5361,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2619 52),Z5855,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3803,Z7149,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R Z7645 u28 28),(R u1 Z43 1)⟩,⟨(R Z1075 u93 93),(R (R Z4859 u76 76) u106 106),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u7 Z1990 7),(R Z5509 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6626,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4314 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,Z4999,Z1228,Z1228⟩,⟨(R Z2240 u75 75),Z5636,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u126 Z3301 126),Z6811,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z663,Z4490,Z663,Z663⟩,⟨(R Z1547 u93 93),Z5283,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2438,(R Z5777 u106 106),Z2438,Z2438⟩,⟨Z3589,Z6975,Z3589,Z3589⟩⟩,⟨⟨Z859,Z4687,Z859,Z859⟩,⟨(R u102 Z1757 102),Z5395,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u52 Z2668 52),Z6002,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3859,(R (R Z7208 u11 11) u75 75),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4198 u93 93),Z7831,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z4883 u76 76),Z1114,Z1114⟩,⟨(R u104 Z2061 104),(R (R Z5548 u93 93) u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6730,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4358,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5034,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2256,(R Z5670 u106 106),Z2256,Z2256⟩,⟨Z3351,(R Z6842 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z713 7),(R Z4566 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5305,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u104 Z2498 104),Z5803,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3645,(R (R Z7047 u11 11) u75 75),Z3645,Z3645⟩⟩,⟨⟨(R u84 Z904 84),(R Z4738 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1814,(R Z5419 u93 93),Z1814,Z1814⟩,⟨(R (R Z2741 u54 54) u61 61),Z6138,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3975 u76 76),(R (R (R Z7251 u11 11) u28 28) u75 75),(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4255,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z4940,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z5578 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z6753 u11 11) u75 75),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z456,(R Z4400 u93 93),Z456,Z456⟩,⟨(R (R Z1365 u11 11) u28 28),Z5202,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2295,Z5690,Z2295,Z2295⟩,⟨Z3437,Z6886,Z3437,Z3437⟩⟩,⟨⟨Z775,Z4602,Z775,Z775⟩,⟨Z1652,(R Z5337 u93 93),Z1652,Z1652⟩,⟨(R u121 Z2550 121),Z5829,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3753,Z7071,Z3753,Z3753⟩⟩,⟨⟨(R u84 Z947 84),(R Z4787 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1846,Z5450,Z1846,Z1846⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6358,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨(R (R Z4012 u76 76) u106 106),Z7300,(R (R Z4012 u76 76) u106 106),(R (R Z4012 u76 76) u106 106)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28484 ok28484)
