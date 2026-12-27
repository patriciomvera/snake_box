import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 57349) (lf 57349)) (node (lf 15369412773) (lf 1117015864433901612) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389105) (lf 1103458883646619656) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892579) (lf 7674701293364533772296) (lf 1892579) (lf 1892579))) (node (node (lf 1400971) (lf 3219847) (lf 1400971) (lf 1400971)) (node (lf 1417261) (lf 8412553067204515938358) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1103486372243030036) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143398363182) (lf 972881979022753824) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 945853788618653843) (lf 16107044875) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 16174686353) (lf 1080983769819512890) (lf 16174686353) (lf 16174686353)) (node (lf 15101206729) (lf 1103478676735262756) (lf 15101206729) (lf 15101206729)) (lf 16577781975)) (node (node (lf 10335977612) (lf 1053962169773539352) (lf 10335977612) (lf 10335977612)) (node (lf 16711622837) (lf 126457259802696) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 138002669437008) (lf 122610245066907) (lf 122610245066907)) (lf 3260687))) (node (node (node (lf 1204363) (lf 3260753) (lf 1204363) (lf 1204363)) (node (lf 12282290339) (lf 8633895980591412068404) (lf 12282290339) (lf 12282290339)) (node (lf 15235326147) (lf 134702523547656) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 7674512144379207122956) (lf 2040039) (lf 2040039))) (node (node (lf 385041) (lf 119858311290924) (lf 385041) (lf 385041)) (node (lf 8707655931444491223180) (lf 981902378725457974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 138001460477974) (lf 14698504387) (lf 14698504387)) (node (lf 202317723467824) (lf 999900283486847014) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 30238650343447) (lf 7379508360984463310872) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 1130500274633703462) (lf 14430134419) (lf 14430134419)) (lf 2056429)) (node (node (lf 12819095707) (lf 8855491081263790243864) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 131955757547606) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099727) (lf 1103503967650562116) (lf 122610245099727) (lf 122610245099727)) (lf 3326235))) (node (node (node (lf 4630814725) (lf 3424613) (lf 4630814725) (lf 4630814725)) (node (lf 1450149) (lf 105565196386356) (lf 1450149) (lf 1450149)) (node (lf 15369543813) (lf 134699569823756) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545428901930) (lf 7969903243938975268876) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695903) (lf 963872580610506763) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 1035951071812173878) (lf 11879702695) (lf 11879702695)) (node (lf 114362766885004) (lf 1130500273828397082) (lf 114362766885004) (lf 114362766885004)) (node (lf 811059) (lf 7969876242132420296752) (lf 811059) (lf 811059))) (node (node (lf 48930482233353) (lf 100065759117336) (lf 48930482233353) (lf 48930482233353)) (node (lf 9002857885867424645268) (lf 1053962172457893952) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384979) (lf 1130500274902138922) (lf 14564384979) (lf 14564384979)) (lf 3162371)) (node (node (lf 3422871587) (lf 8412535047308448284716) (lf 3422871587) (lf 3422871587)) (node (lf 1548461) (lf 15705260138) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 1130534363252768862) (lf 6913040483) (lf 6913040483)) (lf 3162411))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 1035951071677956148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 1130517865075179532) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 114361557975062) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 1026938369496236043) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 7379562422871689527354) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 16845832224) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7969930293024530235454) (lf 1859763) (lf 1859763))) (node (node (lf 1270031589404983306) (lf 105563317338136) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1107989974287311014) (lf 9150639008433912496192) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 66526426767385) (lf 1103489672657010736) (lf 66526426767385) (lf 66526426767385)) (lf 3383707)) (node (node (lf 29140078338053) (lf 109962706092076) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691372703) (lf 8855473108646722584676) (lf 106115691372703) (lf 106115691372703)) (node (lf 8634112179769926238370) (lf 747672307484590088) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375413)))) (node (node (node (node (lf 548869) (lf 3522881) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 9150611975841031946284) (lf 125905692565637) (lf 125905692565637)) (node (lf 141300197695665) (lf 137997836271624) (lf 141300197695665) (lf 141300197695665)) (node (lf 2023655) (lf 8781559980984648679432) (lf 2023655) (lf 2023655))) (node (node (lf 1206973497100812292) (lf 837753097467133963) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26941055082509) (lf 7379562420672666271798) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564335817) (lf 137999044263958) (lf 14564335817) (lf 14564335817)) (node (lf 131407411994831) (lf 972878685588357156) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3556974613) (lf 6715389545532692463640) (lf 3556974613) (lf 3556974613)) (node (lf 3691421747) (lf 1080987068354396218) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 1103486373316771876) (lf 15101206673) (lf 15101206673)) (lf 2039929)) (node (node (lf 12617678988) (lf 1053965468308422680) (lf 12617678988) (lf 12617678988)) (node (lf 136902151184537) (lf 1117012568717590614) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126021967331868826) (lf 138003608961118) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3162391))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 7896044232040197341236) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14161633475) (lf 1103489669972656136) (lf 14161633475) (lf 14161633475)) (node (lf 1974501) (lf 972854491231731724) (lf 1974501) (lf 1974501))) (node (node (lf 647175) (lf 11543085067) (lf 647175) (lf 647175)) (node (lf 1433647) (lf 8634040096878999814198) (lf 1433647) (lf 1433647)) (node (lf 129207314768067) (lf 138002668584982) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 8781532975879558823974) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517438318590189256710) (lf 8633886957998994522136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 6863008549520194945170) (lf 981894682815037504) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 680005) (lf 1130507971215212582) (lf 680005) (lf 680005)) (lf 2105533)) (node (node (lf 35736342749209) (lf 136349643374616) (lf 35736342749209) (lf 35736342749209)) (node (lf 9224227824150620029082) (lf 136354476015736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008928926708908190) (lf 1103500669518282826) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3359079) (lf 13221568645) (lf 13221568645)) (node (lf 12416589961) (lf 109963242962996) (lf 12416589961) (lf 12416589961)) (node (lf 15503843529) (lf 137998104789004) (lf 15503843529) (lf 15503843529)) (node (lf 131407411962027) (lf 972858889278324756) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1140957193) (lf 1053944574500093963) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 15033876534) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 1130517866014703642) (lf 1695823) (lf 1695823)) (node (lf 2056437) (lf 1071961177267748926) (lf 2056437) (lf 2056437))) (node (node (lf 10330573015638421438472) (lf 8412553050711841521688) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578662) (lf 1035951072483262528) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967038163) (lf 1130511270018580522) (lf 14967038163) (lf 14967038163)) (lf 3227907)) (node (node (lf 12013838499) (lf 100067101294636) (lf 12013838499) (lf 12013838499)) (node (lf 35738356244511) (lf 1080989269927788644) (lf 35738356244511) (lf 35738356244511)) (node (lf 7181492323) (lf 7969660047360073564168) (lf 7181492323) (lf 7181492323)) (lf 3309867))) (node (node (node (lf 10268778629) (lf 3539313) (lf 10268778629) (lf 10268778629)) (node (lf 102815948431523) (lf 15033860148) (lf 102815948431523) (lf 102815948431523)) (node (lf 1477229061658451976) (lf 1130534357749841932) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 15906676909) (lf 999883785980084250) (lf 15906676909) (lf 15906676909))) (node (node (lf 936845489248239752) (lf 128657491320938) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030849709) (lf 8486367067296275890234) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 134703730999328) (lf 16040845519) (lf 16040845519)) (node (lf 2007269) (lf 8191291228506517274698) (lf 2007269) (lf 2007269))) (node (node (lf 12550660251) (lf 8633977029991542095896) (lf 12550660251) (lf 12550660251)) (node (lf 101717107974297) (lf 1008923977697640520) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1103500667773452336) (lf 119311441666201) (lf 119311441666201)) (lf 3260681)) (node (node (lf 10773132750418740527108) (lf 8855401020266358947884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 864796144299327662) (lf 9150639028225121796196) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603336999258325028) (lf 6125057697579801018376) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506485)))) (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 128654404042796) (lf 56628540137507) (lf 56628540137507)) (node (lf 1153027620231151792) (lf 1103472077786349576) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611021453) (lf 1026904287253135384) (lf 11611021453) (lf 11611021453)) (node (lf 1351106279510409228) (lf 8486367065097252634678) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 137999715434518) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 8781532974780047196196) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516071190675) (lf 1008900884731887640) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 8634103149472806371386) (lf 3959873587) (lf 3959873587)) (node (lf 132505178546321) (lf 1103496268921569316) (lf 132505178546321) (lf 132505178546321)) (lf 25233924184)) (node (node (lf 4228128799) (lf 8486529178191163850776) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 1117015867252473942) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312102153994270) (lf 1130514569895690302) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3293463))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 8855274923874838855732) (lf 12416589991) (lf 12416589991)) (node (lf 6778560579) (lf 1130517864806744072) (lf 6778560579) (lf 6778560579)) (node (lf 1974473) (lf 7969741114352389636108) (lf 1974473) (lf 1974473))) (node (node (lf 1187979) (lf 12080021515) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 123159933534262) (lf 7449485359) (lf 7449485359)) (node (lf 14027415693) (lf 138003608223766) (lf 14027415693) (lf 14027415693)) (node (lf 16175177937) (lf 1071957877793341482) (lf 16175177937) (lf 16175177937))) (node (node (lf 1253401) (lf 7379517368183718068248) (lf 1253401) (lf 1253401)) (node (lf 1387137825643986964) (lf 1008923977160769600) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5973254165) (lf 1103496269055787046) (lf 5973254165) (lf 5973254165)) (lf 1153058959936815292)) (node (node (lf 1297071879269629968) (lf 8486313016404165951532) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12685107381) (lf 1080989269525135460) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490641) (lf 1103512764146368586) (lf 141302345490641) (lf 141302345490641)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 8855401024664405458996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117661570236610) (lf 1130494775330652172) (lf 117661570236610) (lf 117661570236610)) (node (lf 9224444023324234498218) (lf 972878684514615316) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 2214731785) (lf 900825483422728199) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 125356540198966) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 137999715434528) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 936859785516154954) (lf 2056439) (lf 2056439))) (node (node (lf 101165338624136) (lf 102264782405656) (lf 101165338624136) (lf 101165338624136)) (node (lf 105015777091751) (lf 15033958464) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 1130522265135022122) (lf 5973401673) (lf 5973401673)) (lf 3293443)) (node (node (lf 15235080355) (lf 8633913990591875072044) (lf 15235080355) (lf 15235080355)) (node (lf 34638576148511) (lf 15436873830) (lf 34638576148511) (lf 34638576148511)) (node (lf 15772459235) (lf 936823494652641288) (lf 15772459235) (lf 15772459235)) (lf 3457325))) (node (node (node (lf 900803498022609028) (lf 3375481) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 129204361715875) (lf 126455917625396) (lf 129204361715875) (lf 129204361715875)) (node (lf 1646789) (lf 137998641659924) (lf 1646789) (lf 1646789)) (node (lf 62129856929871) (lf 936849887898239002) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1812127763) (lf 1785995) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 1008916280176607290) (lf 12953460909) (lf 12953460909)) (node (lf 1513254010252492816) (lf 138003205521440) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 8121147479)) (node (node (lf 14698373275) (lf 1008923974476415000) (lf 14698373275) (lf 14698373275)) (node (lf 136902151184567) (lf 1026940575230492744) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930329) (lf 1103512762401538096) (lf 136904298930329) (lf 136904298930329)) (lf 3195149)) (node (node (lf 15369281699) (lf 1026940573351444524) (lf 15369281699) (lf 15369281699)) (node (lf 860289795624386718) (lf 136354743648356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369543845) (lf 828753600028393480) (lf 15369543845) (lf 15369543845)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 7896026217641687826484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033730115) (lf 1103475376321282056) (lf 5033730115) (lf 5033730115)) (node (lf 1892581) (lf 828743704692031500) (lf 1892581) (lf 1892581))) (node (node (lf 1155205) (lf 810742494416699403) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 8486403093894271664182) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328513094792527882) (lf 134701985955862) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 882806693175001126) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190661) (lf 8855211858086892765208) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550840499) (lf 8634112156672061128762) (lf 12550840499) (lf 12550840499)) (node (lf 712787) (lf 1103512761596231716) (lf 712787) (lf 712787)) (lf 2056427)) (node (node (lf 6375596059) (lf 125354526933016) (lf 6375596059) (lf 6375596059)) (node (lf 1414162721943142426) (lf 125358687682646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195727) (lf 1130525565012131902) (lf 123710025195727) (lf 123710025195727)) (lf 3195163))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 1008911881727377460) (lf 1515687) (lf 1515687)) (node (lf 13490495683) (lf 1103512759717183496) (lf 13490495683) (lf 13490495683)) (node (lf 61030076801067) (lf 936849886958714892) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302667) (lf 1080963973643681799) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1080983769551077430) (lf 4228243495) (lf 4228243495)) (node (lf 14027366541) (lf 1130493676758532122) (lf 14027366541) (lf 14027366541)) (node (lf 9445818464107209818288) (lf 972878686393663536) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48930482233367) (lf 8412535036313332006936) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232775720983) (lf 1103503965637296166) (lf 52232775720983) (lf 52232775720983)) (lf 17248952545)) (node (node (lf 2617548835) (lf 7379517379178834346028) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 1080990369036763238) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668568) (lf 1130534362313244752) (lf 140752589668568) (lf 140752589668568)) (lf 3227943))) (node (node (node (lf 73735) (lf 3539307) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 1080983769416859700) (lf 58827831877675) (lf 58827831877675)) (node (lf 126458200178882) (lf 134702523580428) (lf 126458200178882) (lf 126458200178882)) (node (lf 16175177963) (lf 972867685371379734) (lf 16175177963) (lf 16175177963))) (node (node (lf 5436088337) (lf 1026926274868150283) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446959) (lf 128655075131446) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712335) (lf 138000118136864) (lf 1712335) (lf 1712335)) (node (lf 2056419) (lf 999917876880851032) (lf 2056419) (lf 2056419))) (node (node (lf 118759605084296) (lf 8486367048604578218008) (lf 118759605084296) (lf 118759605084296)) (node (lf 855785096552530086) (lf 9150611986836148224064) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426882073) (lf 134702523875376) (lf 66526426882073) (lf 66526426882073)) (lf 3449251)) (node (node (lf 1351717) (lf 8633941012189639344172) (lf 1351717) (lf 1351717)) (node (lf 106115691405495) (lf 1117024664016584816) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007363) (lf 6125012661583527231496) (lf 15504007363) (lf 15504007363)) (lf 3244337))) (node (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 8633859947400709554314) (lf 136351522422836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1777865) (lf 1130496974890811412) (lf 1777865) (lf 1777865)) (node (lf 61030076833871) (lf 972874282441244704) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013707411) (lf 15301959780) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 8855401027962940342330) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448521) (lf 138004682096672) (lf 14027448521) (lf 14027448521)) (lf 7986667575)) (node (node (lf 10403094669) (lf 9150548914451132366872) (lf 10403094669) (lf 10403094669)) (node (lf 12953526453) (lf 1117015866312949832) (lf 12953526453) (lf 12953526453)) (node (lf 1117012018962432152) (lf 134703329247300) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3326221)) (node (node (lf 12148121765) (lf 14631141420) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028256) (lf 9150666053121420951658) (lf 175926223028256) (lf 175926223028256)) (node (lf 1612353545167495266) (lf 855785093397463048) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3244351))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 15033794604) (lf 15369281669) (lf 15369281669)) (node (lf 141300197744825) (lf 1130480481410842632) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 7969849198544423469064) (lf 16577847527) (lf 16577847527))) (node (node (lf 1663115) (lf 3416479) (lf 1663115) (lf 1663115)) (node (lf 26941055131685) (lf 8633913996089433210934) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564270277) (lf 1130507970007253012) (lf 14564270277) (lf 14564270277)) (node (lf 13503516619794991923246) (lf 828753601907441700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 16643981323) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 14631256122) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948553) (lf 1130500274499485732) (lf 16174948553) (lf 16174948553)) (lf 16577781943)) (node (node (lf 12617728148) (lf 1117012564556840984) (lf 12617728148) (lf 12617728148)) (node (lf 136901614280857) (lf 128656283091016) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245001371) (lf 134704671424600) (lf 122610245001371) (lf 122610245001371)) (lf 3293455))) (node (node (node (lf 1335435) (lf 3293521) (lf 1335435) (lf 1335435)) (node (lf 12282355879) (lf 8855256909476329340980) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 138001058430984) (lf 1663171) (lf 1663171)) (node (lf 1892553) (lf 7969660049559096819724) (lf 1892553) (lf 1892553))) (node (node (lf 647185) (lf 1053936877918584843) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 1008923976489680950) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246211) (lf 134703328296982) (lf 15772246211) (lf 15772246211)) (node (lf 16175194349) (lf 1071957877524906022) (lf 16175194349) (lf 16175194349))) (node (node (lf 47830836387863) (lf 7896017195049270280216) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 134702523793446) (lf 14698569923) (lf 14698569923)) (lf 2056381)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 136353804124246) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245099679) (lf 1103512763743715396) (lf 122610245099679) (lf 122610245099679)) (lf 3178785))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 12416491657) (lf 981894682009731124) (lf 12416491657) (lf 12416491657)) (node (lf 1026930679425286276) (lf 137998104707084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1630361895557480490) (lf 101165002047508) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695919) (lf 119859250151435) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 1053965470321688630) (lf 12819243183) (lf 12819243183)) (node (lf 129756332376204) (lf 138001058578458) (lf 129756332376204) (lf 129756332376204)) (node (lf 679987) (lf 8781623053369664536624) (lf 679987) (lf 679987))) (node (node (lf 10330573015638421454868) (lf 7379535382582227583000) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499191) (lf 1080983770222166080) (lf 1499191) (lf 1499191)) (node (lf 14967054551) (lf 134702523826218) (lf 14967054551) (lf 14967054551)) (lf 3187075)) (node (node (lf 3422904355) (lf 8486322023603420708908) (lf 3422904355) (lf 3422904355)) (node (lf 1564735) (lf 16107913328) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939)) (lf 3195179))) (node (node (node (lf 79791760533807327459983364) (lf 3441009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218878664867) (lf 1053965470187470900) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933703852041) (lf 1103500665357533196) (lf 48933703852041) (lf 48933703852041)) (node (lf 1974509) (lf 118759604551702) (lf 1974509) (lf 1974509))) (node (node (lf 11879456905) (lf 1080981565829988363) (lf 11879456905) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 981890284365807674) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 138001460477984) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 8781623061066245931070) (lf 1728691) (lf 1728691))) (node (node (lf 1270046982769172490) (lf 7896107267041817853976) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 1107989974220161190) (lf 128655746220096) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509769) (lf 1130514568956166192) (lf 123709622509769) (lf 123709622509769)) (lf 3178761)) (node (node (lf 55528894341157) (lf 1008923975818592300) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309487) (lf 9150621013826612281444) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 101164196823048) (lf 1876069) (lf 1876069)) (lf 3391797)))) (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 125906229436549) (lf 125355869110316) (lf 125906229436549) (lf 125906229436549)) (node (lf 869299194305118384) (lf 1130488177992351752) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892519) (lf 666609712141336588) (lf 1892519) (lf 1892519))) (node (node (lf 9887652990688889487364) (lf 864774695634010119) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351106279510458404) (lf 7896071254737473241142) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311039013001) (lf 16441933846) (lf 119311039013001) (lf 119311039013001)) (node (lf 131407411994799) (lf 1071957877390688292) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3556941829) (lf 6862963498122637312024) (lf 3556941829) (lf 3556941829)) (node (lf 3959857203) (lf 1117015865373425722) (lf 3959857203) (lf 3959857203)) (node (lf 16174948497) (lf 1130507971080994852) (lf 16174948497) (lf 16174948497)) (lf 206716307161176)) (node (node (lf 1302559) (lf 1080987066072694808) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 14631485526) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967331803290) (lf 134706147819630) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3211543))) (node (node (node (lf 1597603) (lf 3490133) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 981886985428222004) (lf 11879637157) (lf 11879637157)) (node (lf 15235375299) (lf 1103492968507588616) (lf 15235375299) (lf 15235375299)) (node (lf 2040037) (lf 972854491231813644) (lf 2040037) (lf 2040037))) (node (node (lf 647199) (lf 119858847449099) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 8855401025763917086774) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478159274122) (lf 134704670638102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 141303419363537) (lf 8781559997477323096102) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517546404981246148614) (lf 8855247886883911794712) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 1008916280579260480) (lf 1482805) (lf 1482805)) (node (lf 679957) (lf 1103489671985922086) (lf 679957) (lf 679957)) (lf 2007277)) (node (node (lf 35736342700049) (lf 6715425585324827770924) (lf 35736342700049) (lf 35736342700049)) (node (lf 9224227824150619963546) (lf 1835226) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008928926440472734) (lf 1130522267282505802) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3326241))) (node (node (node (lf 10000375941) (lf 3408231) (lf 10000375941) (lf 10000375941)) (node (lf 1515697) (lf 981902378591240244) (lf 1515697) (lf 1515697)) (node (lf 15503909065) (lf 1103472078054785036) (lf 15503909065) (lf 15503909065)) (node (lf 131407411765419) (lf 828753600833699860) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731789) (lf 1080966172666970123) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 8486529194683838267446) (lf 16040452267) (lf 16040452267)) (node (lf 5436465227) (lf 1130525562596212762) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 936856486981271620) (lf 2007267) (lf 2007267))) (node (node (lf 119307280490633) (lf 8486340027006813945880) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544503578646) (lf 1053965470992777280) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716439) (lf 1130514568553513002) (lf 16577716439) (lf 16577716439)) (lf 3252619)) (node (node (lf 15235063971) (lf 7896044227642150830124) (lf 15235063971) (lf 15235063971)) (node (lf 35738356211759) (lf 1117018066946818148) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459523) (lf 738665108095549448) (lf 7181459523) (lf 7181459523)) (lf 3375405))) (node (node (node (lf 10268844169) (lf 3359091) (lf 10268844169) (lf 10268844169)) (node (lf 129204227498147) (lf 8486529193584326639668) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101460473106039078920) (lf 134700106694676) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1941677) (lf 828753601236353050) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 131956025982987) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 8633941019886220738618) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 138002265882656) (lf 1712209) (lf 1712209)) (lf 2007221)) (node (node (lf 14698143899) (lf 9150485864056349065240) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297269) (lf 8412679177889687191624) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043033) (lf 1130522265537675312) (lf 136903762043033) (lf 136903762043033)) (lf 3293449)) (node (node (lf 10773348923200854310916) (lf 9150548925446248644652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 864796144299327646) (lf 128658162139236) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 195719848296484) (lf 7010501413119470108680) (lf 195719848296484) (lf 195719848296484)) (lf 3522869)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 56628540203047) (lf 9150666019036560490540) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231119024) (lf 1130493675550572552) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577781927) (lf 6124985642184786214924) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187981) (lf 1053925882802143243) (lf 1187981) (lf 1187981)) (node (lf 97318390292645) (lf 8855301946572114755638) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486230763019452426) (lf 134701314785302) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1080995317913600174) (lf 828755801064947750) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 12147925139) (lf 8412490000317058220056) (lf 12147925139) (lf 12147925139)) (node (lf 3691405331) (lf 8855464078357723643962) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353681) (lf 1103500666968145956) (lf 132506252353681) (lf 132506252353681)) (lf 16712130777)) (node (node (lf 6375612447) (lf 8634103130781108699160) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 15034138710) (lf 32439015923739) (lf 32439015923739)) (node (lf 192420910841886) (lf 1130517868430622782) (lf 192420910841886) (lf 192420910841886)) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 102266661453876) (lf 11879637129) (lf 11879637129)) (node (lf 6778593349) (lf 1103500665089097736) (lf 6778593349) (lf 6778593349)) (node (lf 2040009) (lf 828755799320117260) (lf 2040009) (lf 2040009))) (node (node (lf 1302673) (lf 12080734260) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1026940574022533174) (lf 3154468903) (lf 3154468903)) (node (lf 13624713357) (lf 134706147213334) (lf 13624713357) (lf 13624713357)) (node (lf 132507057660081) (lf 7969849217236121141290) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619768341) (lf 7896026202248525037592) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347742228) (lf 8412679173491640680512) (lf 169328347742228) (lf 169328347742228)) (node (lf 565269) (lf 1130517866820010022) (lf 565269) (lf 565269)) (lf 17249018097)) (node (node (lf 10625612834976808763408) (lf 8855247897879028072492) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685107373) (lf 1117018066544164964) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 1130534361910591562) (lf 141302345441489) (lf 141302345441489)) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3391851) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 117659824472116) (lf 1400875) (lf 1400875)) (node (lf 126457663258818) (lf 1130496974353940492) (lf 126457663258818) (lf 126457663258818)) (node (lf 9224444023324234301610) (lf 12348293142) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3288473609) (lf 900825483422728203) (lf 3288473609) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 8855473083357955145782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449731147) (lf 134701314785312) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 1071967774337515594) (lf 2023651) (lf 2023651))) (node (node (lf 118757524668552) (lf 981890282084106264) (lf 118757524668552) (lf 118757524668552)) (node (lf 135802505339063) (lf 8486529200181396406336) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120901719) (lf 1103503965905731626) (lf 8120901719) (lf 8120901719)) (lf 3318163)) (node (node (lf 12013887651) (lf 8855274919476792344620) (lf 12013887651) (lf 12013887651)) (node (lf 96111964126363120197550110) (lf 1080992568462671978) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789635) (lf 972852292208476168) (lf 15369789635) (lf 15369789635)) (lf 3522861))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 129205167055019) (lf 128654940913716) (lf 129205167055019) (lf 129205167055019)) (node (lf 13490495625) (lf 1103472078591655956) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929839) (lf 972867685371379744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3422740499) (lf 1053967664244621323) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 109963645616186) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226540187664) (lf 134705073340448) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 8121147447)) (node (node (lf 120409073901723) (lf 8412679151501408124952) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639129) (lf 1117012567778066504) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570696) (lf 1130534360165761072) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3244301)) (node (node (lf 99517413499043) (lf 1053962171115716652) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 128658296356966) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 7674593206973476683784) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 981884786404933684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1614019) (lf 1130496974085505032) (lf 1614019) (lf 1614019)) (node (lf 16712081639) (lf 7010429357724455305228) (lf 16712081639) (lf 16712081639))) (node (node (lf 11610988677) (lf 837764092583575563) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 8633977046484216512566) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198019) (lf 138000520839190) (lf 13893198019) (lf 13893198019)) (node (lf 62129856716849) (lf 909828290939273254) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147925125) (lf 9150359763266782461976) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 8855473085556978401338) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 1130534359360454692) (lf 5839151171) (lf 5839151171)) (lf 2056411)) (node (node (lf 4228112407) (lf 8634112137980363456536) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 126458199326806) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195679) (lf 1130534361105285182) (lf 123710025195679) (lf 123710025195679)) (lf 3244315))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 1368201) (lf 8412580087702768582708) (lf 1368201) (lf 1368201)) (node (lf 15369543875) (lf 1130534357481406472) (lf 15369543875) (lf 15369543875)) (node (lf 61030076604459) (lf 972878683977744396) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 1080963973643681803) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1117012566570106934) (lf 7449468967) (lf 7449468967)) (node (lf 15906513037) (lf 1103473178505953306) (lf 15906513037) (lf 15906513037)) (node (lf 974947) (lf 1071957878195994672) (lf 974947) (lf 974947))) (node (node (lf 48929945346057) (lf 8633895965198249279512) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759972) (lf 123159933616192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856315822162) (lf 1130525563401519142) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 17248952513)) (node (node (lf 2885984291) (lf 7896026213243641315372) (lf 2885984291) (lf 2885984291)) (node (lf 1581245) (lf 15436824678) (lf 1581245) (lf 1581245)) (node (lf 140752589668560) (lf 1103512765085892696) (lf 140752589668560) (lf 140752589668560)) (lf 3260711))) (node (node (node (lf 188423) (lf 3285391) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 1117012566435889204) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 1130507969470382092) (lf 1646665) (lf 1646665)) (node (lf 15906726117) (lf 101166210138134) (lf 15906726117) (lf 15906726117))) (node (node (lf 5436219409) (lf 12885426187) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 9150666024534118629430) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966989007) (lf 134701985955872) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 1071975470918910040) (lf 2056403) (lf 2056403))) (node (node (lf 972878684850651272) (lf 8633941001194523066392) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653869361651925158) (lf 125357211287616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 138001058758704) (lf 8120901705) (lf 8120901705)) (lf 3482023)) (node (node (lf 29140078338083) (lf 105564659515436) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691405487) (lf 16107962480) (lf 106115691405487) (lf 106115691405487)) (node (lf 15504007331) (lf 7010456377123196321800) (lf 15504007331) (lf 15504007331)) (lf 3260721))) (node (node (node (lf 614411) (lf 3506553) (lf 614411) (lf 614411)) (node (lf 8633913991695816810634) (lf 7896044233139708969014) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14564270217) (lf 1103478675661520916) (lf 14564270217) (lf 14564270217)) (node (lf 61030076833839) (lf 114361557975072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 117660227125306) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206735) (lf 1103473179177041956) (lf 15101206735) (lf 15101206735)) (lf 16712130791)) (node (node (lf 12684845205) (lf 117657945423896) (lf 12684845205) (lf 12684845205)) (node (lf 106115288703129) (lf 15034024008) (lf 106115288703129) (lf 106115288703129)) (node (lf 9150593986187843141784) (lf 134703731900490) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162383)) (node (node (lf 11611185285) (lf 1026943871886327852) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047604256) (lf 131957099724906) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219110) (lf 936849886690279432) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277119))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 8634103141776224976940) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 1103463281693196296) (lf 141300197744817) (lf 141300197744817)) (node (lf 1958119) (lf 8781505937789120135176) (lf 1958119) (lf 1958119))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 8855274924974350483510) (lf 26941055131661) (lf 26941055131661)) (node (lf 119310502109321) (lf 1130514567077117972) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192090831) (lf 8781397866791225835556) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 29138736029715) (lf 16644137080) (lf 29138736029715) (lf 29138736029715)) (node (lf 8855301943827497320592) (lf 1026943872825851962) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027399313) (lf 134702523777060) (lf 14027399313) (lf 14027399313)) (lf 16577650871)) (node (node (lf 12617728140) (lf 14630977560) (lf 12617728140) (lf 12617728140)) (node (lf 12953526425) (lf 131954818023496) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 138003206307928) (lf 120410684874907) (lf 120410684874907)) (lf 3326223))) (node (node (node (lf 1597579) (lf 3342673) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 100067638165556) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 1103486371437723656) (lf 1728707) (lf 1728707)) (node (lf 16712081637) (lf 8191020978444014092300) (lf 16712081637) (lf 16712081637))) (node (node (lf 253963) (lf 1053936880133685292) (lf 253963) (lf 253963)) (node (lf 8707709974640019669132) (lf 8412679167994082541622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772377291) (lf 138002265882646) (lf 15772377291) (lf 15772377291)) (node (lf 17248952559) (lf 7969849215037097885734) (lf 17248952559) (lf 17248952559))) (node (node (lf 47832447000599) (lf 1008905282778464280) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 138001058676774) (lf 14698569875) (lf 14698569875)) (lf 2105589)) (node (node (lf 14966841503) (lf 9150666008041444212760) (lf 14966841503) (lf 14966841503)) (node (lf 102816351084699) (lf 125359359737956) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708973774) (lf 1130534361507938372) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211553))) (node (node (node (lf 10000343173) (lf 3506533) (lf 10000343173) (lf 10000343173)) (node (lf 1515685) (lf 1008916279773954100) (lf 1515685) (lf 1515685)) (node (lf 13893181635) (lf 1130488178260787212) (lf 13893181635) (lf 13893181635)) (node (lf 131407546245347) (lf 972858889278242836) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 927837191354318986) (lf 119859250815034) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040468655) (lf 1080987068085960758) (lf 16040468655) (lf 16040468655)) (node (lf 129755929673868) (lf 1130507970409906202) (lf 129755929673868) (lf 129755929673868)) (node (lf 1666396739890462770) (lf 936853188446388286) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10330573011789929414664) (lf 7896044216647034552344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 30239992635415) (lf 14631305280) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653084887) (lf 138001058709546) (lf 135804653084887) (lf 135804653084887)) (lf 3195139)) (node (node (lf 11208532131) (lf 8633895976193365557292) (lf 11208532131) (lf 11208532131)) (node (lf 35738356244535) (lf 16644784248) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 7969624018563054534664) (lf 6778806339) (lf 6778806339)) (lf 3244331))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816082665643) (lf 1080987067951743028) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477229061658452036) (lf 1103503963892465676) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16175177901) (lf 130854232637462) (lf 16175177901) (lf 16175177901))) (node (node (lf 14026940553) (lf 125358956118027) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 1008911882130030650) (lf 11879702701) (lf 11879702701)) (node (lf 1827023) (lf 134703328296992) (lf 1827023) (lf 1827023)) (node (lf 9224480056518695862450) (lf 7969930296323065118788) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404224882845061103626) (lf 981894680130682904) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 131954281152576) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930391) (lf 1103496269726875696) (lf 136904298930391) (lf 136904298930391)) (lf 3211529)) (node (node (lf 55528357404677) (lf 8412679162496524402732) (lf 55528357404677) (lf 55528357404677)) (node (lf 105015911309471) (lf 126459138850916) (lf 105015911309471) (lf 105015911309471)) (node (lf 195719848542276) (lf 855758700152094728) (lf 195719848542276) (lf 195719848542276)) (lf 3424565)))) (node (node (node (node (lf 155659) (lf 3195205) (lf 155659) (lf 155659)) (node (lf 8412526040113556504708) (lf 126455380754476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545776) (lf 134699301470216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911075) (lf 5682263784414951669772) (lf 16040911075) (lf 16040911075))) (node (node (lf 1206988890464952330) (lf 864774695634010123) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1351106279510458380) (lf 1008911881861595190) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399305) (lf 16844587030) (lf 14027399305) (lf 14027399305)) (node (lf 1080995317913796814) (lf 7969849213937586257956) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10182836929063844724740) (lf 7379472332187444281368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3557187619) (lf 15033909306) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353737) (lf 1103489671851704356) (lf 132506252353737) (lf 132506252353737)) (lf 25233924214)) (node (node (lf 2214846491) (lf 1117015863091724312) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594008) (lf 1026943874704900182) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1126020317460381850) (lf 138004682702958) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227927))) (node (node (node (lf 873787397950750852) (lf 3539285) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12416508069) (lf 1008908583192444980) (lf 12416508069) (lf 12416508069)) (node (lf 1613893) (lf 1130514566271811592) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 828753600296828940) (lf 1876169) (lf 1876169))) (node (node (lf 647215) (lf 1026919677798285323) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 9150548930943806783542) (lf 3288719399) (lf 3288719399)) (node (lf 14027415749) (lf 138003205521430) (lf 14027415749) (lf 14027415749)) (node (lf 141303419363505) (lf 936849888971980842) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 84023517546408279848181766) (lf 98966247473176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 109964048269376) (lf 169328347856932) (lf 169328347856932)) (node (lf 729157) (lf 1103492970520854566) (lf 729157) (lf 729157)) (lf 2007229)) (node (node (lf 10625612834976808763408) (lf 6862999537914772619308) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9224218816401005428890) (lf 1035953273251348580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1004422578034032798) (lf 1103503968053215306) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 1450121) (lf 1008923976355463220) (lf 1450121) (lf 1450121)) (node (lf 15503909059) (lf 1130493675819008012) (lf 15503909059) (lf 15503909059)) (node (lf 129207851638955) (lf 855785094202769428) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473613) (lf 12482723847) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 8634103147273783115830) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 1130534358689366042) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 972885284000301124) (lf 2007251) (lf 2007251))) (node (node (lf 119309428007061) (lf 8633913979596758794264) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437512780695877238806) (lf 1080987068757049408) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568621101266) (lf 1130517867088445482) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3260675)) (node (node (lf 11476983971) (lf 981886984891351084) (lf 11476983971) (lf 11476983971)) (node (lf 35738356211743) (lf 15302656100) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181459491) (lf 792708304429301768) (lf 7181459491) (lf 7181459491)) (lf 3391789))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (node (lf 129205167038635) (lf 8855464075059188760628) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399365) (lf 137998641578004) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 828755800259641370) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1785863) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 8855301948771138011194) (lf 16174686383) (lf 16174686383)) (node (lf 62127843434569) (lf 134704133701664) (lf 62127843434569) (lf 62127843434569)) (lf 2023543)) (node (node (lf 12550627475) (lf 109961363914776) (lf 12550627475) (lf 12550627475)) (node (lf 12953526455) (lf 8634040106774604464200) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930377) (lf 1103503966308384816) (lf 136904298930377) (lf 136904298930377)) (lf 3326217)) (node (node (lf 11611185315) (lf 117659287601196) (lf 11611185315) (lf 11611185315)) (node (lf 864796144299262110) (lf 9150666049822886068324) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789637) (lf 7969732104954111623176) (lf 15369789637) (lf 15369789637)) (lf 3359031)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 131952938975276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620096901296) (lf 1103473177297993736) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16711999717) (lf 6272559594774731063308) (lf 16711999717) (lf 16711999717))) (node (node (lf 11611021453) (lf 1080947480969019403) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292621) (lf 105565330604086) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175328513094792527882) (lf 137999849668630) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1080995317645164718) (lf 828759099599880230) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268876933) (lf 8486276976612030644248) (lf 10268876933) (lf 10268876933)) (node (lf 3959840787) (lf 9150611983537613340730) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609906933904) (lf 1103503965503078436) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16711884985)) (node (node (lf 2080595991) (lf 8855464059666025971736) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 8486529212276024311894) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1576312102153994270) (lf 1103500668712976446) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3490073))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 1450151) (lf 7896071253637961613364) (lf 1450151) (lf 1450151)) (node (lf 6778560517) (lf 1130522262853320712) (lf 6778560517) (lf 6778560517)) (node (lf 1117024664420122824) (lf 7969786150348663422988) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1433745) (lf 1026920777309929479) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1035947773277290550) (lf 4228243499) (lf 4228243499)) (node (lf 15906463885) (lf 138004682096662) (lf 15906463885) (lf 15906463885)) (node (lf 17248952529) (lf 855785096081817648) (lf 17248952529) (lf 17248952529))) (node (node (lf 13745439023113) (lf 981884784525885464) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973740181) (lf 8486466149786613104704) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257321074708) (lf 1103500667102363686) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 17249018081)) (node (node (lf 1297071879269580816) (lf 98967589650476) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 1548475) (lf 15302606948) (lf 1548475) (lf 1548475)) (node (lf 1153045214564909264) (lf 1103500669920936016) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3441003) (lf 13221798021) (lf 13221798021)) (node (lf 32438747504683) (lf 1026940573888315444) (lf 32438747504683) (lf 32438747504683)) (node (lf 126458200129730) (lf 1103478675124649996) (lf 126458200129730) (lf 126458200129730)) (node (lf 9224435015574619766954) (lf 118753161642006) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5435957257) (lf 963875879145439243) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 137999849668640) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 972891881070067792) (lf 2023635) (lf 2023635))) (node (node (lf 118759605084308) (lf 1008911879848329240) (lf 118759605084308) (lf 118759605084308)) (node (lf 135802102669479) (lf 8634103152771341254720) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973401625) (lf 1130525563669954602) (lf 5973401625) (lf 5973401625)) (lf 3326211)) (node (node (lf 15235113123) (lf 102266124582956) (lf 15235113123) (lf 15235113123)) (node (lf 11732417495893935505438) (lf 1117021365481701482) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15369789603) (lf 693629111553441800) (lf 15369789603) (lf 15369789603)) (lf 3178801))) (node (node (node (lf 106507) (lf 3424633) (lf 106507) (lf 106507)) (node (lf 129205167022243) (lf 9150666023434607001652) (lf 129205167022243) (lf 129205167022243)) (node (lf 14564335817) (lf 1103473178103300116) (lf 14564335817) (lf 14564335817)) (node (lf 62129856897103) (lf 101166210138144) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5570224147) (lf 1080989262411497483) (lf 5570224147) (lf 5570224147)) (node (lf 16174686381) (lf 8412679170193105797178) (lf 16174686381) (lf 16174686381)) (node (lf 1513271052884099088) (lf 138003608223776) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 7986798679)) (node (node (lf 120409073868947) (lf 8634040080386325397528) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622839) (lf 14631370824) (lf 16711622839) (lf 16711622839)) (node (lf 1008925627905540248) (lf 134702926594110) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260685)) (node (node (lf 125905692565667) (lf 1080983768879988780) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 131956831289446) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 8781397851398063046664) (lf 1892455) (lf 1892455)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1008906384169156660) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713411) (lf 1103478674856214536) (lf 13624713411) (lf 13624713411)) (node (lf 1974503) (lf 7231790286609372577804) (lf 1974503) (lf 1974503))) (node (node (lf 1417357) (lf 837764098019508268) (lf 1417357) (lf 1417357)) (node (lf 6936768500368374268044) (lf 8855337975369133785142) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 16443179030) (lf 14698537163) (lf 14698537163)) (node (lf 202317723713616) (lf 936849888703545382) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 810731505810817156) (lf 94568200896536) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148170899) (lf 126456320278586) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1130496976098770982) (lf 14698602707) (lf 14698602707)) (lf 2056379)) (node (node (lf 6375596055) (lf 8855473066865280729112) (lf 6375596055) (lf 6375596055)) (node (lf 103916399583387) (lf 128657222615126) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025162959) (lf 1130514570298343492) (lf 123710025162959) (lf 123710025162959)) (lf 3277083))) (node (node (node (lf 4630618117) (lf 3375461) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 8486367063997741006900) (lf 12416589989) (lf 12416589989)) (node (lf 15369576645) (lf 1103463281961631756) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098570) (lf 1071957875780075532) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 12214255623) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 14631223350) (lf 7449600047) (lf 7449600047)) (node (lf 15906414733) (lf 1130494776270176282) (lf 15906414733) (lf 15906414733)) (node (lf 974899) (lf 7969849220534656024624) (lf 974899) (lf 974899))) (node (node (lf 18143619751945) (lf 8855256894083166552088) (lf 18143619751945) (lf 18143619751945)) (node (lf 9002857885867424759956) (lf 1026940574693621824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1103512761730449446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248821441)) (node (node (lf 3422855203) (lf 981884785868062764) (lf 3422855203) (lf 3422855203)) (node (lf 12685058221) (lf 1080992568060018794) (lf 12685058221) (lf 12685058221)) (node (lf 140752589619408) (lf 1130534362850115672) (lf 140752589619408) (lf 140752589619408)) (lf 3309863))) (node (node (node (lf 319495) (lf 3309935) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 14631206964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1103489670241091596) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941739) (lf 972874282441244694) (lf 1941739) (lf 1941739))) (node (node (lf 9731940489) (lf 13422362631) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040730831) (lf 138000520839200) (lf 16040730831) (lf 16040730831)) (node (lf 2056371) (lf 7969876249829001691198) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 8855301930079440338968) (lf 1269787) (lf 1269787)) (node (lf 1107989974287311026) (lf 8634112159970596012096) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 5973286937) (lf 1103486374122078256) (lf 5973286937) (lf 5973286937)) (lf 3514795)) (node (node (lf 55528357404707) (lf 7896107278036934131756) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115691405471) (lf 16644833400) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442819) (lf 7674539163777948139528) (lf 15772442819) (lf 15772442819)) (lf 3309873))) (node (node (node (lf 1155211) (lf 3539321) (lf 1155211) (lf 1155211)) (node (lf 8633913990596238000266) (lf 981886985562439734) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646729) (lf 1130500273425743892) (lf 1646729) (lf 1646729)) (node (lf 110620845065368920025317422) (lf 118759604551712) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 1080992560946429963) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 123159933567034) (lf 12953460881) (lf 12953460881)) (node (lf 16174948559) (lf 1130494776941264932) (lf 16174948559) (lf 16174948559)) (lf 16712130775)) (node (node (lf 12684845197) (lf 1026940572009267224) (lf 12684845197) (lf 12684845197)) (node (lf 136902151184565) (lf 125357748158536) (lf 136902151184565) (lf 136902151184565)) (node (lf 1117015867454455960) (lf 138002266783818) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3211535)) (node (node (lf 15369347237) (lf 1053965469650599980) (lf 15369347237) (lf 15369347237)) (node (lf 175926222913568) (lf 136355146301546) (lf 175926222913568) (lf 175926222913568)) (node (lf 1612353544697692198) (lf 972878683709308936) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3309887))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 8855464070661142249516) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 134699301388296) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 8781532959386884407304) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652990688889487364) (lf 774702701744422923) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 24741897609229) (lf 102266795671606) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490495625) (lf 1130534358286712852) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090799) (lf 936849888569327652) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3556941843) (lf 6641602569237720039448) (lf 3556941843) (lf 3556941843)) (node (lf 1466419) (lf 1053965470590124090) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 138001058660388) (lf 16175079633) (lf 16175079633)) (lf 1117028512710705334)) (node (node (lf 103364428988556) (lf 1026943870544150552) (lf 103364428988556) (lf 103364428988556)) (node (lf 16711688377) (lf 136352864600136) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331868874) (lf 134705074077790) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 7084387492795500675124) (lf 127005875298467) (lf 127005875298467)) (node (lf 1859779) (lf 1130507969201946632) (lf 1859779) (lf 1859779)) (node (lf 16175112393) (lf 8781316788803793485836) (lf 16175112393) (lf 16175112393))) (node (node (lf 385035) (lf 11543085063) (lf 385035) (lf 385035)) (node (lf 8707709976289488437388) (lf 8486466144289054965814) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 129207314800843) (lf 134704133701654) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 8781505954281794551846) (lf 16175194321) (lf 16175194321))) (node (node (lf 84022336846697872777953286) (lf 8486313005409049673752) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 7896107289032050409536) (lf 12550824083) (lf 12550824083)) (node (lf 981902380672499858) (lf 1103486373450989606) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105581)) (node (node (lf 122058542669978) (lf 131951596797976) (lf 122058542669978) (lf 122058542669978)) (node (lf 9224227824150620029098) (lf 128657894621290) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1008928926708973726) (lf 1130517869235929162) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 1351817) (lf 8486403092794760036404) (lf 1351817) (lf 1351817)) (node (lf 14430052547) (lf 134699569905676) (lf 14430052547) (lf 14430052547)) (node (lf 131407411962059) (lf 101165002129428) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187857) (lf 1026922976333217803) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1117015865104990262) (lf 11745452199) (lf 11745452199)) (node (lf 129756332327052) (lf 1130514567479771162) (lf 129756332327052) (lf 129756332327052)) (node (lf 2023669) (lf 972881985465417790) (lf 2023669) (lf 2023669))) (node (node (lf 10330573015638421454856) (lf 1008908581313396760) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638307581975) (lf 1026943873228505152) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577667287) (lf 1130507971483648042) (lf 16577667287) (lf 16577667287)) (lf 3219847)) (node (node (lf 11476967587) (lf 8855256905078282829868) (lf 11476967587) (lf 11476967587)) (node (lf 35738356244527) (lf 1053967672163516516) (lf 35738356244527) (lf 35738356244527)) (node (lf 6778806307) (lf 828743704423596040) (lf 6778806307) (lf 6778806307)) (lf 3260715))) (node (node (node (lf 9740205143287027277830) (lf 3482023) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 129204361732267) (lf 1117015864970772532) (lf 129204361732267) (lf 129204361732267)) (node (lf 1477229061188648968) (lf 1103512759985618956) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1941733) (lf 972881979022753814) (lf 1941733) (lf 1941733))) (node (node (lf 14027202705) (lf 128657491050507) (lf 14027202705) (lf 14027202705)) (node (lf 106114751783085) (lf 8412580091001303466042) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958095) (lf 138001863180320) (lf 1958095) (lf 1958095)) (node (lf 2040053) (lf 8781623064364780814404) (lf 2040053) (lf 2040053))) (node (node (lf 10671579283) (lf 1008916277894905880) (lf 10671579283) (lf 10671579283)) (node (lf 12416639157) (lf 136352327729216) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509721) (lf 1130517867491098672) (lf 123709622509721) (lf 123709622509721)) (lf 3227913)) (node (node (lf 55528894275589) (lf 8634040091381441675308) (lf 55528894275589) (lf 55528894275589)) (node (lf 7084410014100092207262) (lf 8855491123045232099428) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 195719848542244) (lf 972852292208558088) (lf 195719848542244) (lf 195719848542244)) (lf 3473717)))) (node (node (node (node (lf 286731) (lf 3457353) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 9150638997438796218412) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 137997836353544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15504007335) (lf 666609712812425228) (lf 15504007335) (lf 15504007335))) (node (node (lf 9731940485) (lf 1026904284635267083) (lf 9731940485) (lf 9731940485)) (node (lf 1351104630041640972) (lf 8412580088802280210486) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14564270217) (lf 134701180551190) (lf 14564270217) (lf 14564270217)) (node (lf 1080995317913796782) (lf 8781505953182282924068) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10268876947) (lf 7895981166252251250712) (lf 10268876947) (lf 10268876947)) (node (lf 3557187603) (lf 8486529196882861523002) (lf 3557187603) (lf 3557187603)) (node (lf 123709085524113) (lf 1130514568150859812) (lf 123709085524113) (lf 123709085524113)) (lf 206716307161176)) (node (node (lf 2214846487) (lf 15033630744) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 1053965472469172310) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1130511271360757822) (lf 1826911) (lf 1826911)) (lf 3277079))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 1368229) (lf 8486340042399976734772) (lf 1368229) (lf 1368229)) (node (lf 4899512387) (lf 1103496267042521096) (lf 4899512387) (lf 4899512387)) (node (lf 2040049) (lf 7453232280287582666764) (lf 2040049) (lf 2040049))) (node (node (lf 81605370723245044590002182) (lf 12080021511) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 117659958689846) (lf 4228259887) (lf 4228259887)) (node (lf 15906513099) (lf 134705073340438) (lf 15906513099) (lf 15906513099)) (node (lf 132507191877809) (lf 972878685991010346) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279781031942) (lf 7084369463003828371480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 981902379396546624) (lf 169328347856916) (lf 169328347856916)) (node (lf 729109) (lf 1130514568285077542) (lf 729109) (lf 729109)) (lf 1941693)) (node (node (lf 1297054836638023696) (lf 7896017206044386557996) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12953559227) (lf 1053967671760863332) (lf 12953559227) (lf 12953559227)) (node (lf 123710025179345) (lf 1130525565817438282) (lf 123710025179345) (lf 123710025179345)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3457383) (lf 13221601413) (lf 13221601413)) (node (lf 1515657) (lf 8412679166894570913844) (lf 1515657) (lf 1515657)) (node (lf 15503909071) (lf 1103473177566429196) (lf 15503909071) (lf 15503909071)) (node (lf 9224444023324234498250) (lf 936849887495585812) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 5435957261) (lf 12482723851) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 8855464076158700388406) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 134701180551200) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 1071964475802632260) (lf 2007219) (lf 2007219))) (node (node (lf 119309428007049) (lf 8855274908481676066840) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107957927) (lf 1117015865776078912) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1103500667370799146) (lf 1777753) (lf 1777753)) (lf 3285391)) (node (node (lf 12013854883) (lf 8486340038001930223660) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148527) (lf 1053968771675144294) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 101164196741128) (lf 15504023779) (lf 15504023779)) (lf 3440941))) (node (node (node (lf 13490135177) (lf 3252619) (lf 13490135177) (lf 13490135177)) (node (lf 102816082649251) (lf 125356405981236) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564270277) (lf 134700106776596) (lf 14564270277) (lf 14564270277)) (node (lf 62129856929895) (lf 909828290133966874) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 1785867) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607919) (lf 105565599039546) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 138002668584992) (lf 62127843385361) (lf 62127843385361)) (lf 8121147495)) (node (node (lf 14698111123) (lf 981902376712192024) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 117661166649416) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622395033) (lf 1130525564072607792) (lf 123709622395033) (lf 123709622395033)) (lf 3178765)) (node (node (lf 12148056227) (lf 123159933452332) (lf 12148056227) (lf 12148056227)) (node (lf 864796144030826654) (lf 131956697071716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789605) (lf 8781388844198808289288) (lf 15369789605) (lf 15369789605)) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 136350985551916) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 1130494775062216712) (lf 1597507) (lf 1597507)) (node (lf 15504023753) (lf 6493920523659648335884) (lf 15504023753) (lf 15504023753))) (node (node (lf 11610988677) (lf 10200743947) (lf 11610988677) (lf 11610988677)) (node (lf 103915460059301) (lf 8412616117599299239990) (lf 103915460059301) (lf 103915460059301)) (node (lf 1486246156383641610) (lf 138000118136854) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1076488969238724782) (lf 855785095410728998) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12147957909) (lf 8633850929201975492632) (lf 12147957909) (lf 12147957909)) (node (lf 12282405043) (lf 125356808634426) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1130525563267301412) (lf 1728595) (lf 1728595)) (lf 9445854497302812229816)) (node (node (lf 4228112411) (lf 9150611964845915668504) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 8855464093750886432854) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 1130522266477199422) (lf 123710025195735) (lf 123710025195735)) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 12416508041) (lf 981890283963154484) (lf 12416508041) (lf 12416508041)) (node (lf 11953940559313576148996) (lf 1103503963624030216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 909828289194442764) (lf 1925227) (lf 1925227))) (node (node (lf 1695889) (lf 1026920777309929483) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1053962171786805302) (lf 7449468971) (lf 7449468971)) (node (lf 15906513093) (lf 137999044313114) (lf 15906513093) (lf 15906513093)) (node (lf 141303419117745) (lf 936849889374634032) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 18143619768329) (lf 1008906382290108440) (lf 18143619768329) (lf 18143619768329)) (node (lf 99517816152213) (lf 8855401031261475225664) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1130522264866586662) (lf 1761367) (lf 1761367)) (lf 17249018049)) (node (node (lf 1335331) (lf 6863008545114027376684) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 1053968771272491110) (lf 12953559221) (lf 12953559221)) (node (lf 123709958062288) (lf 1130525566220091472) (lf 123709958062288) (lf 123709958062288)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3457387) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827026571307) (lf 1053962171652587572) (lf 58827026571307) (lf 58827026571307)) (node (lf 126458200178888) (lf 1130500272888872972) (lf 126458200178888) (lf 126458200178888)) (node (lf 9224444022773874507946) (lf 122052099178518) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 3288604689) (lf 123158187737095) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 8855491097756464660534) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448523) (lf 134701583253536) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 1071971072872398928) (lf 2023603) (lf 2023603))) (node (node (lf 972878684850651272) (lf 8412580072309605793816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 105015642841255) (lf 8855464081656258527296) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882121) (lf 1130534359763107882) (lf 66526426882121) (lf 66526426882121)) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 7896071249239915102252) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11732412989545260630046) (lf 15705309290) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15772475619) (lf 6051225685288554807304) (lf 15772475619) (lf 15772475619)) (lf 3211569))) (node (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 6862972516324592599178) (lf 131953475846196) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712329) (lf 1130494775867523092) (lf 1712329) (lf 1712329)) (node (lf 62129856897071) (lf 936839987327189024) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 15301640203) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 8486466146488078221370) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716465226540187664) (lf 134706147213344) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7986798647)) (node (node (lf 8043618172539877081226) (lf 8855401009271242670104) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614297241) (lf 1053965471529648200) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570648) (lf 138001461477438) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3293453)) (node (node (lf 125906229436579) (lf 1117012565899018284) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926223028272) (lf 136354877866086) (lf 175926223028272) (lf 175926223028272)) (node (lf 65428391780391) (lf 7969786148149640167432) (lf 65428391780391) (lf 65428391780391)) (lf 3473723)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 8412535051706494795828) (lf 11745419427) (lf 11745419427)) (node (lf 14161584323) (lf 1130500272620437512) (lf 14161584323) (lf 14161584323)) (node (lf 16711999689) (lf 7453151215494289850380) (lf 16711999689) (lf 16711999689))) (node (node (lf 253969) (lf 119858310512651) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 109963377180726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772278987) (lf 16845832214) (lf 15772278987) (lf 15772278987)) (node (lf 202317723713584) (lf 972878685722574886) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47830433718291) (lf 6715425574329711493144) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550856883) (lf 8855491099955487916090) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 1103478676869480486) (lf 14430134467) (lf 14430134467)) (lf 2105595)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (node (lf 105015911276715) (lf 9150666042126304673878) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025162911) (lf 1103500669115629636) (lf 123710025162911) (lf 123710025162911)) (lf 3293467))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 8855301945472603127860) (lf 11879620745) (lf 11879620745)) (node (lf 13490495621) (lf 1130484879725854732) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545429098538) (lf 7969849200743446724620) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433759) (lf 900822184887795723) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 1026943872557416502) (lf 11879702699) (lf 11879702699)) (node (lf 129756332376260) (lf 1130496975293464602) (lf 129756332376260) (lf 129756332376260)) (node (lf 811091) (lf 8781505959779352690736) (lf 811091) (lf 811091))) (node (node (lf 48929945329673) (lf 9150404799263056248856) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002857884217955877012) (lf 1035947773948379200) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419557713788950) (lf 1130534359494672422) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1157561459784024256)) (node (node (lf 2886000675) (lf 1008906383632285740) (lf 2886000675) (lf 2886000675)) (node (lf 1548469) (lf 1117021365079048298) (lf 1548469) (lf 1548469)) (node (lf 1859683) (lf 1103512765488545886) (lf 1859683) (lf 1859683)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1026943872423198772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120437257) (lf 1130514566540247052) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 104465953177622) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456909) (lf 13422362635) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 136351656640566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695947) (lf 16443179040) (lf 1695947) (lf 1695947)) (node (lf 1859795) (lf 7969903271426765963326) (lf 1859795) (lf 1859795))) (node (node (lf 10404224882845061103626) (lf 9150449835259330035736) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107986675685277862) (lf 126456722931776) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8120901657) (lf 1130507971886301232) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 55528894275619) (lf 8633977040986658373676) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691372719) (lf 8634112179761805312100) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 738665108095631368) (lf 15772442787) (lf 15772442787)) (lf 3326257))) (node (node (node (lf 1269899) (lf 3187075) (lf 1269899) (lf 1269899)) (node (lf 8633913991695749628042) (lf 1008908583326662710) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027399365) (lf 134702523645972) (lf 14027399365) (lf 14027399365)) (node (lf 13503521126143666798638) (lf 130854232637472) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14161240211) (lf 15704342539) (lf 14161240211) (lf 14161240211)) (node (lf 16174817457) (lf 1053962172055240762) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573321) (lf 1130496975964553252) (lf 123709085573321) (lf 123709085573321)) (lf 16712130743)) (node (node (lf 12684796045) (lf 1035947771264024600) (lf 12684796045) (lf 12684796045)) (node (lf 12416622745) (lf 8634112164368642523208) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 134704134553680) (lf 122610245066955) (lf 122610245066955)) (lf 3244303)) (node (node (lf 12148056197) (lf 1080987067414872108) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421873) (lf 136355548954736) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911075) (lf 1071957875511640072) (lf 16040911075) (lf 16040911075)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p35642 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c46754fbd856e01e47de87d50e861dec7e3cc9f1b12016c26a80ae9f7b0adc170869b1b023e5c2588d7c9f3708e46a2479d90b61e727cbc71b0e3218ec4f94f81856e01e46b18d0f19d636bc14180d709aa3df2634c71d0e323ef214dc7230e421c7438c8f9b18d201f414d8f81059a3e5c14f8fbd839a09fa7cbcf811b1a3e4e38e840106a20fa27c0cf810536346c69f81b900ba31a403e8fbd1f361c747c98d7305860a546ab807905663f1c7cb83f1068608543dc886f0efe031426480ae9f2f3e6c63482951aae0acc03c805d0e3a06946e08f75015e1dfc3a587b91f060d0c7cb4fc79f2635cc67c871d01a230ec7e38f979f2e0fa27e3c6dd0da209241af4f938536346c69f81b918d201f47cd82810e461c8438e871905aa0a7c164827f004e3eac66680771f260fac06b8cf89f270b24634807d1f7a13247ba80c5034a37021f5c2ad00ba1c740578f7d0efe0fcc3a583e90f720d0c10a429b98d23e6c140871d05320a6c6ab8d7300f20aac7c9818b034a370465a8cf91eea016c06b80af0efe1d2c3dc83eb1a7e3df47d4cf8307e60d0c1f443eb9f26062c6348f9b0532355c03c829b1ae60aac0d28dc11eea32d402d8cf901ae02bc3bd87430faa0a0416f871d07e60fac1f44f9d9f3a1ed27d2c195024d3e4e67c8f931f8e30ea7c9cc691f360a646ab8f93059a34fc0df829b1ae60aac03c871d1f4a0fa41f98fa89f4b31a47cd829b1ae60a646ab81bf05560d0c7d28cb49f8f090c6c64fc390fe1ed27c9cc691f360a6c7bfc7230e3e1c741f88f9307d931a663480b91f8d31a66348f9b1f8233e406580750e461c847e18d57054a3f1c0d28dc1196a3dfc09b8fc89eff016c7ba8f7f1f6202bc159822b1a7d3f1e7cd8fc105861c747e34fc9847e30ea7e3cf9707d93f1644087989f8731a47cd8fc119f2032c7bf82c300ea0a0438e8719052609fc68d802700763eac66680870ede1d0c3cb8cb501e205827e0c7230e421c7438c82a3054e02041648fbe9f7b3e6c39187210e3a1c6405880b3016a0fb417b8fbd05460a9c7dfc1c704fd3ef604a8f9a9f7722043be4f9b9f3636327dcc7b510fe1e8a7dbc71d07da03141f984c91f6b06b40578f790f453eb61f882c308293e6e7c88d570e3a33e47cd8d7308020fa41a18351196a34fc02d81bf056608f412482151a3630ec3da803501a204dc7d3c7430ec601827cdcf911aae3e6c1418d1b1f4e33e41218c3b00b2035c7bf82ab00f23eb40d28dc1196a3dd409b8fb3815e3ec63bd8faf8e861e8c0d74fad855601e438e83f107da0d441f98cb51a7e04dc0df874e9f5706847b64fa79f363e446ab80790e3a0aa416682c31a7e35cc0df82831a363e9c1f483f319f23ea41218c3a9f531d3c09b8cb48e9f035c7bf805d035a1e8c3d387a90e861d2c3a7877b0f6a1d9c3ed80af042e019c03082e30bea13b401b8db91e2236927d3cf911aae3e6c1618d730506346c1668d3f037e0aa41a18cb5048630ec67c8fa580ba08543da87430ec6034c7bf8fa5026e00140304fa580ba04dc09382151f471e3c42d87ba9f43049c0308f9f8f123e7643f87629f371c6c4fc4f99910a21aa7cbc4011b193e56391871f07e23e4e1b684149f231c7438c8f8581023e127c7c07d00fe0612791c0831e453e363c881bf042a3e2e3a987bc90a7220c4294f8981b206b27c3c7bd015e1d4c3c14f85859209ea7c1c1bf04293e0667c8f7f831e32d27bec2df1ef702bc3ea8f7990fe1dea7bbc24108293dd638d871909a236ce79c8db29ee702cc432c0b507e11d6e3ad88649ee310541f64f6f84023cda7b6c71d0e36212603f81768fdf13942d6476190e21d8442485f887d70d446c643e987d602fc1f4475f8e3a1c64168869701820fb20e8c75f0fdd073e0e781d10dc93dae1dd8f468ebb1d7443d4f698126131a7b3c6ef0e153d267a487f09ecb0c2c7b1c70f1ec30cbc7afc8731ebb220c3f14f558dd63d523acc8750eb220141fb4f5b85aa0fda7acc3bf0e613d5e37a853a9eab0c5c19e4f538dfe1b9c39b83710e2d3d460e5802c90031d844004383876a045c1c14f4f87f20d2c40087ed910a1fb21c1c6e706320e0c19e4f4d86120cba7a5c12506951e563ae87949e932214438482f910a20ba3f2c71d07520eac1928278860721dc3f242ef86060bbc06246a38d461cc27a3c09303093d1636c86cb1e093d0e16482769e830b740d583fc9e7f0b1c13c4f3d8cba129425f4f3b87523ccc04081c7059209e214bc1c7052e09da79cc08309be108c2554f378dd60de41db833a9e6b1ed443f87d4875b1c741d983ac9e671c741d64f3188a61c042284f2f90b61e3a796c4df1e57114c30086090dc93ca61d8831906753c9e05e802c839707240e586e49e4b137c2284f2389c212aa790c4e901893c7e07d85269e3b1b4c36f854c9e37132c27a4f1989b6145278bc7190e3a2c8278ac87f10353c4e2d887309e23136423685a78836114a2d2c5a701821692787c0e5090201c2786c20b03ee00b2785c66b0db61b34784c3c10e613c1e36d86cd1e0b0eec3984f03839a09da780c70d0bce3bfe439883f910620fa77ec22506bd3bee07d80ff030513fe27f850f01893be637885590e1d3bde379870e9deb1af41964ef38ce219cc0574ef185b61a82777c311078a0e52776c1cd058e08a2775c2db0515) (ReplayFast.packedGroup 6 0x4112824c7230e3e103a823c3c314414116125841094431b74368871915b20d7411c83628d931c8c36486dd0da21c641cb831106162b645398367067a0cec510902da0560d72510c6dd0da23314510835f205a08ac00550438492090c6608283197104360bc810d19054106018803318b605e46414a218e32330c1b68379144140fe16882c30bed02a60d087230e3e02a4168874b08293dc60d087230e3e1c7416a85f705a21d2c7b8503d826e04d4638503b8e320b4426e902f8d4e1a4a3c3c78711021d92814ccbf0c76331a7c0d02905aa1c8c38f871d1f0240a481786dd20731b441af50378e32409a81ac4dd018940ce15582ad1a3940c627485a8a05f0b542fb87230e3e1054816c71d07d208943af4fa989a23ea2815c0f71f5540a681282d10e321d2c06090278d2e1874349474b8e3a1d2a812c2d50bed408e675818f194940168028c89031a3232810ccd9031e325a3e0c87f0f81407e38d87191e72352a1f5c08105921c7438c827b04fe0a040db83eaa03b00c4044501b90de1ee280ccc9718f2306c80bc135024d40563d3901390de1d9a7fec05d1ff9404609b81ac9f2b1c6c38c84d31f511d0e02d80af1fa204ba2fbc743001617dc7e08d2e8e87002c7ca82450e85403e44287f08e970fb43a3c36d07e11d0e02e87470bee0a6c05482b10e361c641278f39194a343c61681b901a600d4808874b05c219bc3a1474b80ba1f643a58767201d404614082831f22352a3a1c2170f6a1d0c3b1900f80c204dc6755003883a131a7ffc0750512022a3a3c00b0da202a42fb871d1ffe0fa436e835f0e8e0a6c38e87191f82352c6978081059209ec13f83ed050206dc675818b034a068406b8daf198e135403b83ea9fff17dc005871d0e361c647ff9003194a325c041900ea0073ffc2fb80a900160a6c38d87191e72400a807c2c904fe00ac7ca84ab06da401e06083f0a0071c7438c8d4b1a5e0204164827b04fe0a0401381b71f2a33ac7d5836d01ae063c66383f100ee06941f584d51b5d3ffe00587471f293f0638d87191e711d1e2fb800b0e361c643a38fa99e7234ba3a3c0a9049e3fb412280790bee0a6c158871b0e321d1c1418cfd9e72343a2fbc0a91ffe401c14d8fc10c76400c7ff8cfd09a601ec05482b10bee063c3a382831f51403638c8b629f5309146684747837e017438e825f0f821f0c3a187470faa1edc7d482dea0171c741c2837307d117de0df805d05621c7438c83eb015e0a0c3bf874b0f723f947c185f706860d141f4838706f229cc5fe832d20133d7c3864fc1a0063ffc14d84d300f602a41588fc11f223364804824f183540260c78fc9048a33fa7e0cfff0e461c847e08245053d3f067e0807d0502400c7ff8cfd0536134c03d80a90e3a1c64164827f004e06dc7d5900507d6401e06b80d3049e303a802c18f032a32da801cfff19fa0a6c269807b01521c7438c9003192e0204164827b04fe0a0401381b7191a3eac06b8c89031a0faa801c7230e421c64129863b048a324414f8283142140063eb82e09fff002c7ca4cfd801633f46924ffd8066018267ec00b19fa33527b0cf610e1933f614d800b01523254269807b0562063c1278245182e3f2467e4ffb91021dc27bdcf7b05c13fe61a18f829f331b147cc883c9fef00542494ff580f201740df8fe504be1edc44087c29f9f3f3c3dc4ff380ba3f927f8c18d015e02247f7c77b10fe1dba7f6c0d701a6303a3abc0af0eae1e127f5c77f015d3fa60db827e9fcb06fc10b4fc781a233727cac7230e3e1c7436e86d106be3e0620a83e881530a6c626800b1a420aec054818b0342330403b8f8081533e5403e800b1a420a6c7f280a91f8d3f9e31884529fcb1c7438c807700f233046a08f6d05923f8e013827e9f8f313415d8f819ab609141278f809f2b0a6c626800b1a420aec02e8fc118ae3e4403a8d411f2a3f1c05480ae9f8f06fc03a82bb0e361c643be87470f863ce46b1863b04be0a1c68182451ab53e5662b80cb19b9313638d871909a61f7679c8d628153326c0c78cdc80171c74166800b03163e541f6400b85363f8c3ee82cd0e461c7c38e800b082a0fa41f68343034a06846ad8079193e08ec7e3400b856e01e47e08f91059a1c741168351046e0fa41f883f3034a02a47c0800b1892310c6268fc918053e0666e8d03183e3f2464d400b80f20a14066800a81531c6c38c80a909a63ce47c04fe38fba3f047c88f9a9fc31e340934fdf9e72331a7eec061000a049a7edc08705be3f663b887d791021f5a7ebc08309ae03127eacfd1015d3e5e7cb80ae9fa721bc3c64fd18f1a3f3e437877e9f8f308c02d82b101a633846618fc7026e03c47cbc7811e5e049a3eec22f1f2d1d4e3a987dc99973f3c665819d19113f3e0ca81991961002e158871b0e320b7c7be87d50016016c3a18c970f823ce412f863b19493f3603b8079197d3e5e16687230e3e1c747cb83ed07e20d4420a4fcb90fe1e227cbc2cd00fa31a414d818b034a3e6c03c82b71f2e340c6488cd11a2e035c26a8fcd026e341c11b8c129f2f0a6c166807d18d23e6c15b8079034a062c7cb8cdd193635bc26a8fc91f96307a7e6c05b1f653f2e11b8d5a9f93016c01a80d1026e3ef60308f79815e3de43b14f9785360b3403e8c691f3606940c587230e420a7c14182391f7a035c06d8f9719de)) (q (ReplayFast.packedGroup 6 0xa0401584ab1a5e01ec85788810ee2021c628907f1a420fd41578f7ca15f1df43d280af079606b2856cc6d21563ea48518cd5026e068469490730316016403c82b51f7942ae018803318a205e463b4fa98e361c647d441c5838a3dd626a90a11ee942a615e8d56a14f08c466e4d8d8c7631a467c4cfd87ea0b8a0e2c1c51b1a08bc38d871919f936360d081c5209a41bc6c68f9aa14b3ce46c84d8d80f2428c0c582b51f9208e467041c5a0de428c0ae80a90342062c03d81c50c76351c66c82bd1a8a08b47e48cfe838b0d0c85281c50c22346c1168d8c838b030405f871904521a5c0e28d1aa14b01ec83790a30342062c06080bf0e3242746cd8cf91aae0ad47e450a398da05740548c9520de325c7e08ca50c7632d4850c0c1017e427e38c909d8c0e1a5a7f4c0bf01721c6438e8f83042a3fa464b509b81a23fb466e5099817e02e438c871d1f0608547eecfe919b13e8602c8fdd10721ef410a8011000e3e827eec0590ed61e447ee509789aa3dd27e7cfcf0435425683d8cf898db31b40d086dd0da2083c849c363211f1c6c55e50879e7233aa3fdc78110b61fea80ec18b202131b6843815d0152068402c87230e3e323465080d1057231b4208908507ea236c64681a119420fd40d18cb12116062c38e8f7d0502090c64b825915dd31b60d18cb12116068465082b9191a03440c580bf00b2423c057877b10fe1dbc636901d188542466548c6919693e9e7d3877a98db068c658908b0342328415c8c8d01a2062c02c80bf211e02bc3bd887f0ec605e46368033027a0182847c07900ea325c846d07f1885422e38d871909a23ce46525087834202fc02c83472082338c068813700c21d8c3b2887f11021dec3b89087014e0ab41598d5f1a8e090c83f90898502021c62d50878342338c06881a31b32062c02c871b0e323ce46c8807b09a202ba842cd5f068e326a841c71d1f7f0b0c8244fbb802e02bc7dd87448f9320e43e44d038e321c746818d4101023efa840d08119990a4e0e38292a1030e446ab507f80fa1c6438e829504f541f6162907b8d521a4a83ccfef015d41de3be80ae9e2b02bc78a84f0a0eb02bc27b8f159e2a1dea839c0d119a941c66a083911abd41be040904aa0db41541fe42938e321c74040829304f9416e09a905aa0d740540d64cad99e232b2834c0590192021c03190130ee5419e078812684bb0e4412e50658e3a418e0d082c307d9418603c825ca0971c6438e904aa05b1b74368902d02a11fce44187f2a0bf0164068818f035a049c82ecfd30f4d40f67b680f7207a31b482dc13d1919416641287ff0ef1415e3e488390eed415643a88048eaf1d5c412504b839a0b1c13f50378f92005c78bc8390ea133c66788c8d02823022678c13b0272303a656ccad19e204dc61a4c698d5e1a4a3aec75d1055229638e840107d121d643b8874904f1e0c05748019106209a169c133065d0436185832e81531c6c38c871d0152200408688a520963c5c6af8ca100b6338c0c782d3017e03040d18d99206e351c13f8c690056071c69484ab1a160ab46c8807b09a23f246bb9045849e309a81bc719055640dc6cd86970bea3fd43088d28a06f135482a42d39e2e3284671818f00b6357c45287230e361c6438e8177005203dc0c490451a8e0b4c81b8d9b20aa132426984ab1b214156155807901ae02bc3be8d7711021f0c11c825f037e34a281bc4e7206d400630e869685a7357c6a382ab00f2035c38c80c305a60b3c6948ff5037e17d412f868d0f861a6480042d385a6414e11c8d76a08b02741214f7184fe351a78bc7230e3e3c5c82988a50e461b74368872106c60d741118c69045a0a7c7b84f17914a1c8c36e86d10e423dc478b836306ba088c63490449e2f0fcc510ca211e2d414e20890518e321c745108aeaa097200408687230e3e104482548a58e461c8438c808100fa0a8c452504b996e04344008cc1198a1c641fa8b62821b20040868f8119814116116829e900302a440050438802330a400c8010dba1b4438c871d14220bc41f4824b046a0d7a7b8c7191421288638c8a21078a2d8a510c71915b120061258a208fe30fdc40087f094431c6451082f11421288638c8b630dba1b441ae8f170e3235dc1e28ad8815302a478b49299ebe0cb2364c5070d71043681f81a11ee21d2c6ad40a98dba1b4438e810d207e1b24494904b03423dc41af83ed046a02a2494ccc30d93043481f82811f221c643a5900b034232dc6448cbf2086302c09b89a2821b0434510425586160cb2086d0450d921fc444287e105020d0c18889292096090c6a38255021a34a4823cd77045a08c468582831abd04361a1904b0502090c6a38079194235dc0868283050e357c62d8249184e411c0c581a31b32338c7e4904f89a241367e08d90a08f037c650807f0e361c6438e81770052338c0c78fc90992031425582c50f0f36442698d9a848701fc38c871d208d04366bb807f05021c6438e8d0b065a090c11e8c271abe043462d82851a8e071c13e410d81a641046508179190603b409a8ffd0f0e0432825c71d207e41260d083f092530c441a190450d921fc444287e105021c6438e8cc51f220fa465f8c89196e330c80583790802410c6608c0b050604dc1968928a08f09f413d8027017e3db2364c6c9208b0f0c38c9047078a2d8c82487230e3e) (q (ReplayFast.packedGroup 6 0x34436e86d106c6062c06080bf00b21c6c38c83cf042e17d43da8697193632d479c8ca509a602bc3bd877d10fe22043b787c307a6325c1c8863b04c11ed61ea81c5191201dc64680d11942062c02c87230e3e0b5420890511b1232d433c8d9687ab02fc05c87190e3a06dc0df827f192d0f3e02c81a7034a32840e28c89192a323406883cf00ee0ae436e86d106c6062c06080bf0e461c7c38c87bd0f6a20e443f87830faa0f54842841105c6414434c8ef30d2632d21eac1a7038a322464a81a519420ae40c587bd10721ee443787f90eee0f4c64b839107a90f4e0e28c8900ee323406880bf01721c6438e827b20fe0a047ba8c42879f01dc15c818b018202fc05c871b0e321c747f487bd0f6a1ee441c887f10de1e0c3ea87f9015e0f4c1c88c9704fe09ec015828109560b7c6528c9b09a6132c84841a7831602fc02c81a719aa340c68382b9068e3ec482f80c91fba426462487b920fe21bc66c87f9079d417e0c5834705723ec403b80c1017e016438c8fdd21321ef441c8783015e42547f0c71b0e32134c8434fdd87861c8c38f8fd588221d3a3fdc7fb015d3ec60e28cb69a0f341c0d38ce29ee3030438c80bf20f53cd631d8d469b2f0aec02c80d3015e1dec3bf887f10de1f543dc82e3042e19bc8064d89855a030405f87190d2e1a4c2fa8699042e3cd41714d07817e069c6818cd5038a030438c8cb71a0e362415682b30576337466c8cf91f220be43494d89818202fc05c80590e321c74670840119ba034c6c48cf90d2e1a4c2fa869905c61f6443787b9042e3f947ee4d898cda17da681c1a7038a32dc0d38d0307e6341c6714d1788a6116c032486d910621b43624d0799aa069c06080bf0e321c741f483431a0e0ab415982bb19ba336467c8f9105ea1a4a683c05901e201dc0c590990f7a20e43cf81609a07335436e86d107860d1c8494cd5834e33523edc71b0e3a423c1e28b028e9f1c6c5a241a79ee2069c3a787db1a2e0d0c4528d2498db04dc82f47db834e030405f8719204e17da3a7c13701a201646368d071b121e9c3d4886f10b61d9c3c687b90f021f6c03081370316016400281290a6e04dc06880c1017e0164033845b0e9e340c1598fe50bea115a3a7c007000603440c580c1017e016438c82ad05c602bc10b86990cea1a4c3a74d89826e03440c581ac9a0f04dc068818b1f6131b66368343034a04dc068818b114a36246cb8d071f6341ac3b84d97838a330c03b813701a2062c02c82931a8a3ec415980af09a23f046be477180b23f520d3cf71026e07140d387711b2e33123b8c18b034e1dc409b80d105723e823b8c1a70ee1365e078905e879f0e441e941a79ee2069c1e78d2898a3404c3ec43cf9b2e31440e28cbd1ee204dc068818b017e02e438c871d035a057c3d483cf0722216c68e87db04f641fc14082df1a41365e0e28cbd00ee3dc409b80d1031602fc05c87190e3a06b40af87a90722216c68e8775047b09ec1408f7482bf03c403b815e834f071409b80d10316030402c87230e3e0d1c6628d771b2e01dc07881a7035a10443d3886f0e921d9c3c681290a6e08f4031801708b6105c228423d806a08f46854f7187e6345c0d38fe09b2f02fc05c87190e3a06dc0df8f70834f071438e834307d20d1c66280f1034e04dc068818b0182016438d81af0f4e21bc3b3878d20d204a422d85370b4a428c6c985af1b2e118484d50a388b6030422f909b9b1e106c2285069826e416e0688fed80b2019a7f0c3f30e3a345c1a183e9026e03440e2818b197a34a403b80f1078a057e0af879911021e940d74fd5806a01827bac031010d363609b80d1055a3e8268dcd570526346a68bc77118db1c8c0e2818500b204dc0c58c6d20ce1e2443f87630f1e216c3dd813701a2062c06080bf00b21c647d08061055a0acc15d8007006a340c10c907f0bea1a5c6ab4c6d826e03440e2818b017e3e8415682b3198241fc65f4771838a04dc0c58059197a01dc07890670f1a21bc3cd8160838b1b7436881a1038a424c8378c6d1a2e3dd43b84d1780f201ec80f4771a0de071485181a1031601643b88d4719b2034409b8d8d015e1dfc68b886f000a3f826c6d06f018202fc38c82bd213a355a68bd0a320de336409b80d11f4d1dc685181a10316016468b877120b604dc6708ce31b1a0ad401880af0ef621fc3b78087050a429a3b8cd17038a428c0d0818b00b21dc40029041024e0ad47ea4d1780be03447f680c91a2e33723b8c05f0ee2426c0d087711f52062c80ec0591f793ea615a82ab1abd1dc60d0818b018202fc02c87190ee2345c7d380af056a0adc84e8d9a9f4f01647d34d8d989205e46384d1782ba02a406080bf0e32034406a8cef189212c46c68cea8ee30574054818b00b203243b882571f791dc606481c5214606840c580c100b2021c83487730ee2116c43788810f1a1df409680af0a6e0ad415b8d9b0c22115a636d06f2146068c0d0818b00b2366467a8d5501a201e415a8c6d015e1dec43f87a3203a0fd46c482311add31b60d1871b0e323ea20e2d0a318da068c0d0818b0e361c640e28d3b1b3233d48378d551b1201e415a822d1a2e3f247d4cfa920e73ce46d74fa9818202fc38c84d3213a37020e2d0a318da06840c580c1017e02e402c871b0e321c740e290731a52335409b8fa9215642b468e824304fe) (ReplayFast.packedGroup 6 0x164057871d07a63e6c863877d1102205403b90c29f37116c03b819700b2105c00a81c5838a114a1e9c77d11021e640cb8077218a0f4c68dc39102c50f4e38c871b1e721df44408815032e01dc68d8f9b057e124c1e9508980b202bc3bd887f0ec60194003878285f70bec062444980ee016438d8719017a030c26484491b32066479c84e71b221abc68380af0ef61df443f88810ede2054249800921123bce7798d46a1131c6438e8fe9211209ea224c4c900ee016438d87190e3a065c27386af015e1df444088151e72112486190c787222c0a861c4eb0e42124c861901e8893016427384c900ee065c35780af0f02216c41b90c70892116c3bf886f0f72105c00a90c90a6e11542fa8216a193065c264900d0b2a32c2863c197099234ee2c98d3a88931c6438d90c5218e2f045ba8449177619bc3188bc2a18f1df44408815099201dc2498d88a18b1dec43f87632101430e7f484c2a18317d4354868ea17f136c06250bd8f4606ca85dc0f11a1542ce0af90b2a173031403e81848f0f3ce43c350b79a0e3dfe168815f1efd3ebe7d78788a16b150c2de50b38dba1b4438e90b185860fb41f890af88020d7a856c0af1fa204a2854c719204f0b4481350a780fa130a851c15d2009428638d87192137020c2555099868e18ec541509585820312624ccd91fd23122630cc611fd2353283dc719099e41ec6c4509388be13c26cdc0830e361c64255841d0e420b046878d9b0189019e8358066a1231c6483d508d8e36057c27285ad0a6e016465a854301e204a409d8dbca11701640e2500d832e01dc80650878d3613ca840c059001201926dcc4db09d236e283fc4b1030934de0af80590e36139464a85ad01e214dc2a18129027634da6b5c059210a35ac64d813b025941f638d871f09ca16b42d480c50a86039c2de4d1b8efe21bc3dc8d570102412c69f83c30d5e016468d81b9042a0d1c65a50478e3213a4823907b859e4272823c71b02be13a42d68197208e41442a1904d1a3a354464b813b20bf0d1c7d05051855e0ae4690504d8e320b2c813504789d240de38c907ca01b03c41a387429fd30afc83f4d0f8106343a7e6c41d1b37037c2634d0f89ae039c0624d078536366a675c0d119d50f4e02c87190e3a0204825827f1a5e00ac0db81c70576343c05780350ef61e0c43f85f507a533be80987c498af034c0648c568f6b1c8c39087190e3a020413d827f018a071c3da4ce78d320b8a668d079010d1ed607082a6838b17d43c141a789ba1c64165902e82bf1c6405f80c1038a057c06980c901aa069c6608c45199212c46348d0684c3182c22b41a782be034c06881a719ba09847c98ce084c3057c06880c91892035467784b119d6098420c84b919cd09860af80d10192312406a8cef096233ac0d3906f19b21ed467c863b01a6337405081c51f9a338c1c88c8d01e209841158cd084c3016401a81bb206e09827eec01309313ec68378d449f37124c80f4f879e723644779c63b092d1e163c280ae9b6732d42698ca49b2f41bc84f8d96856b36cc15a82b7213e366a6d9d06f1a8e427c66a4d97a03e134c6ab4d5b99aa356a6c4c71b0e3236ca6adcd47056e366a68bc0af0ef621fc3b180649a17016409b812882bf069c11a815e9a0f069c83781c519ff02a48148ccc893318ec24c4cd5856a42a23b3d013103d004e1c8801302c9057e0af81a70472356a0afc1a7214207140d3815f001641bc6718cd9196e0e440af81a720de1c8c390871d19c208b4668829f050627520afc1a7018202fc38c815f0d26002c3b383f520a51d9e0af81a701821c6405f869300161c7c39184110ece335483787f9038a1c6c38e8d0719fe42045714cff838a069c8378fcd0316016467f4d07838a069c8378fcd031601646cd8cff9efa1c643388b6299ab0b6c80682db0e3a2bbc0d3906f04b23e6a3b3c71f0e46069c0608719017e057c349800b08221d9c5b2906f07ea411c6a34767834e41bc0608719017e057c349800b0ff21c7c391841116ca0fd46cd876709a641323b3c1c5034e41bc7e6818b00b23dea0afc1a720de1c8c38f87210f6a002c20887f902be08bc14f415f834e41bc0af81371942325c67f828319a9057e34c81a720de1d9c0af4cff87ea276a3b3c059006a01843b3886f0fb20b8467e82831a8d057e0d3906f038a062c6838c911a1632e467f839102bd341e11781a69a071dec0574cd5834e04dc648822d193d1fe67d482af1a8d1ed685081a68d5f1abc15d82bd1a511abe69f82b91b350f561fa8b4487a71d8c68b43cf8c762bfa0d3c3cf034e07140c580bf0172016438c871d19123254658807707aa422c1e98c9704fe00ac3578cb505761ed43c180d30192423464d47b581821b4436d85f508b2114c23c854c8d5f069c0e28c89079e32c405c80c10e321c7405f83d3192e325413d908b07aa01dc0c580590d2e1a4c2fa86af0f060ab417a8c9a8f073e1c10b43d3834e0f3c658908b192a0f540e28c8900ee062c06080bf00b21c6415983d3196a1a5c34985f5042e1ef441c8783015e1abe06980d519361abc65443d3834e325415983cf1962422c0e28c8900ee062c02c8fc1194a18ec64680d1015e1df44408799102a12640098160879f069c0d28ca1191a0f3c64f83f50496326a1e7c1a7192a0f540e28c8900ee069465082b9191a)))) (q (q (ReplayFast.packedGroup 6 0x6fc7c1908b06861a343ed8ce68fbb139c3ee904d1a8d1f763ee8d4909ce069c157904d203e3474353807700b202bc3be8881102a139c38c868d1fee422a474c6a70d191f760d380130e321c746998d4d1b260ae404082cb04fe09ec0cb8593836e0a046de41a7838a069c2fb81a70026071481d8d66834f004c0e28d6700ee01646af8197034e35cc15e80af0efa1dfc3c0888110de216c3cc88150f1a20dc3ee859320de3f746a0459389b2357c0cb8d211ad6164c6b741a7838a004c6b3871909ba069c167902e834f07146af819700ee016482880af0efa22043cc81c51abe065c0098d6700ee069c838816280271c6c36e86d10e321c7400984c9099e132c7cd8d8920f642a479c8d911a5e411c1b18ca5118b0e441a38a7c8fbb1c6c38c87dc8027071464f85f709d6071438f8721193e1ae467088c5193e23a48378d5b00ee016427581c50e3e1c8435c8ce119e2065c057877d110220543cc801291d3352464f8ce109d6071438f87210d72366c64f8ce109d6071438f87210d721c6c4748c9f0d5e01dc02c80af0ef621fc3b18d971b1234fc004806508b6117c6d2841b08a23e4e29b900d1969002603b8059015e1df444088150012124a6cbcce109d6071438f8721193e1ae46cb906f1ab633c40cb8f9299e31c6c38c8d071a8e1a6c79c8cf09f2701dc02c80af0f02216c41b906f193e13942c983ce9b2f13947e787190e36327c27581c50e3e1c8435c8ce11e721abc06180bd00ee016438e8d971a0e364434d8bbd1ef618ec140827b1a8d365e64f84eb038a1c7c39086b9018602f438c871d1b2e09fc13d81b7050236f44628d3e9b7b01dc02c80af0efe21bc3dc8f7d042a0d0c3ed4d9780ee0164057877d110220543cc84eb038a1c7c3908c9f0d722314009cd890026355a670c4eb038a1c7c3908c9f0d7201dc02c8d5f1ae633840cb82bd0102412c0578d210efe21bc3c68d971ad636f46b74d6b82be1c6c2d685370a8635aa6dec19700ee016415e90b09b2f0714040904b1a420af40cb807700b21c6c38c871d018609fc0db8783178219bc5e14c9f993e139c8544c9f993e139c8484c9f993e35260cb81951941327e64f84e700ee016438d87191a9234a479c904d055a36446a380af037e1df484588810d1a1e6440a86991ef6125c12c81629a931c6c38e90c7193e0abc273904d1b2e181422d845f08a6106c6a44c9f838a1c6c38e84e7209a327a6cdcd07118b1a6c4624d9780ee0164057877f10de1ee43be88810f321dec43f87d50ec61c6468e8d47211201942fa8005000e1a340b282150d320f141714cf19b2218ec5de4ce18e361c7464fd071160523a634d8bc2918b1c6c5e142b5a0660acc69041c582be1c6c0e2906f05820ad42648c9f1b2e427c4628d0709a623a467048c5a12e057c38d871d118a0f3a670cd9b1b4d327e26484cf099642446c448e981ce23c406248a191423e5467848a189b2353215ad0a3056a3ec40e2815f05821c741f8834307da3e4c1e18ce120de1c6c38c8c9f1a0e41cc34982ef05f223a412c88a0856b33840e282c100ee057c02c871b0e320ad4057877f10de1e3485d9091217a341c6cc8f3920fa36f46c850bd858241bc0af871b0e3a0f3c2d68d51118b0e44462907c9aa314dc02c8543192e3544078813b02510f3e38d87190e3a35546e08f3907220f3c6d750bb80ee016467081c505820ad4858c0af0f023cd642d88370b25351603e8083098533860e282c120de057c38e8f3507e23e4c851834309ce0a6c64fc07700b2351415b80af0efe21bc3c68c9f20ce04dc670508da0ba06ca7d8c1c51f263ec2839c71b0e3a2c0a7c3cf871a0d3f3e0cb81991b313cd679a81c520de35146bb8f958e361c748634f35846207160af86dd0da21c7485881c49de7057c161871d07da10046704db39f9e02ba11ec2b31f05071638d8719038a08f46c98db3099231a43c34db3838a08f46c9807702be016438d8db31b32338c26d818d18d216b43578537015e1dfc4378ca10f1a42ea6d9c1c5047a364c073807702be016438d8719033236cc63486af1a0e02bc3be8881102a3ce46c88dbd018a0afc7794dbd8e361c640408f3511d131a638c82c518d136ce0e2823d19e313646c9423d82be1c6c36e86d10e32065c11e84c920e616b481b8f390a860d8c6d987db19e23e541a38abc99e3017c8468dbd0f1233c467c887f217941ce38d87192182425c6e084d320e543062649036847b065c03b8059047a139481b86af015e1dfc437878d1a6e08f40e284e5032e01dc02c815f206e1abc057877b10fe1e8c38d85a90b5a14dc02f86dd0da2403465485af06c6323465687db036536de0a081ae847b065c03b8059038a08f481b86af015e1e0442d88370e361c74863815f218236dc6aa80e7089143060cb8592a16b037c0c2423d832e071403b80590e361c6438e80bd0186139c35780af0ef621fc3b784d916060e446a6823d18c1004e0098492a1031c6486043d3910220520e2c1c509d6057c38d871f07a616b485a85a88893020415f80c487a713940e2c07700b21c6c38c84491f360f4c6cc8d2903323ce46c890370d5e02bc3bd877d10fe22043b188150926105c00a908108b607127cdc71b0e321334265907287a7065c224807700b240dc35780af0f02216c41b8d3b0e321c6c79c8077032e) (ReplayFast.packedGroup 6 0x1c7403f815f02ee03dc0758c6118991e3e0048ccd189233046638cbd00f6134c3c780d30102002405480590e321c74057877f10de1ee464483471b66085433781b711d121a61fa81ac902b205465a47f99ac6350431d8d728f1f064465b459389ce424436e86d106c6027c391871f0b251e1e6978ca5190a0d1c09a8fa08957066c0c88c8c82c703440698cdc81433ea43fc8d40813f0024054871b0e321e1c04f8d07014218ec85240a1813e028415f8d46813f1e1c0af871b0e421c640b1809f20de0b040e28869189213ac04184ab1f9a425204fc71b0e323ce43c386af02c60024054815f00b21c6c36e86d10e3a316c03f8177038a0d8c01480eb01ee0afc04f85ad0a6e3134634863b1a5e329464281bf0a860d1c09a8dab02561e3c42d87bb043a14c42fa8d9d193f11c42294c699a96325c0cd8c60989b016465a8d571a7e066c1a38f8d1141027e15f871b0e3a01fc0af817701ee03ac00480a900b2027c6268c61203e34bc6528c85037e0d1c09a8a87024e09643c789c910b60ba43dd8add0cde0872630c71b0e3a01fc0af817701ee03ac00480a900b201ec269863b1a3a31e464b8135068e049c3c7885b0f0202bc0688cd8989b027c38d871d00fe057c0bb80f701d601646ab8dc1114201e484b878f10b61e0462680ae98b7057c38c871d1892020415f827b18af0bcc0624c4d81a233e20e2c7230e361c740e24c49801233fa0b1c23502c52b8e64b8c6d19b121a600480a902be33246668d0f2051058e004886915c6027c06180bd0f0e057c38d87190e3a1abc6248177004e03ac07b827f1e72058c26c8012989313646644ae3818602f400480a902be1c6c38c871d09b636e42708cc91b4e05dc31d802704fe3532434c23509ca027c3c386af01aa030c05e815f0e361c6438e886902ee009c07580f704fe3ce40b1c4c9001202a402c816300f202bc3bf886f0f1a228431d8d2f194a1f6c64248a180b232d464387db1a7d058e26480c3017a016402f81631a3a325c03d8347015e3f4480c486981aa132406180bd001202a402c871b0e321c746668f392052331c1498fe904f601ec65c8c45050202bc01a8fef011520de0cd8cb5194a205631d8c968fb70d1c80b47b58e4235120e2c07f02ee03dc0e280c48f0f139c81b43fb80660f3e09a8060838b037c0c441a789ba31a2050c00902be1c6c38c871d198a351c03f80a082c700240af871b0e321c746638d4b01433f8c0bb409f8336067c6584009801203440698cdd013e00240688ef2813f002406980d119ba058c0af800901a6032406a809f01420344063871b0e32069c62d8d0700fa12c46c8863b09b2031417282ed05d627cc5de8b4107f6202440588691de1069e7ca81638012034c7e380090192034462440a18e361c746b38d93218e318204fc1c509ba31a400480d302be031c62b807d0e3a1c6c06a81a71abe0e4406282cf1a42027c8428a7c813f057c0e284dd18d2002406a80d3034e357c1c880c718ae01f406282cf1a42027c0508162838b0024009c0d501a6359c1258d808013071400985f70012004c38c84c9204d004e38d871d079e431c00943d587ea2b8a009c00900261c6c38c878680270024264909100260f3c00480ab015a13240af805900be1c6c3da904f1a5236642d68ce30a8614dc6508cad01e2342c3c4878f10fe216c3b187bb00c23f9401b85f507a91ed60e2879882c701dc02c83431f061ef441c879f02c5004e1e780090992004c38d86dd0da21c746c99091072234cc654834706c629f23ccc7230dba1b4438f841106c61d3e3ed874e879f00240e287230e361c7c38c83cf09321df426984111fc23ce42ca8d908efb1c8c38f8d07082233e42cac3f50e9d12666268d72879f00241e78d47203e13448238d54879f132482641a79ace350416587b48013071400485f7001207147bf4009834e071403b80590e361c646a4800920de1fe4057877d11021e6440a8499079e3e1c6a487dc879f12640098d4900ee01640d381c5001241bc3fc80af0f02216c41b877f10de1e346a38d4d11420f3c130c47704c10f3e29b8d510b2a0f3a2c9c7db1fa912660098d4900ee01640d381c5001241bc3fc80af0efa22043cc8719059e164c3ee84991b251f7603b8d1a8b270b3c83787191a9a126626e909c8013004c6a4807700b21c6c38c87dd0d5e02bc3be877f110221bc40a87b900123e546c98d291a0e3ce46c88fe5093217d420c83d59e22363a004c0131a9201dc02c87dd0d5e02bc3be8881102a1c6c38c80091b2634a479c8d9107aa3c446c7841909250f56057877d110220542fa8ff70f0500266a4807700b21f7435780af0f02216c41b877f10de1e340048d371a7500266a4807700b21f7435781a70e361c6438e83d50102164c64f80c30bea00245e0866f17863dec318828108a600ac13e400980ee0164057877b10fe1d8c6c4800900ca116c7c9845687ab069c0e287230e361c7c20883d519b1327e04080af0ef621fc3ea87190e3a36cc3c18343036e1f6c13e828105bd164e04081a70e321c742c948e984fa0a047bd459384fe164c13d47dd9a92071403b871909ce1f747d48c9f19c234a40df908b11d1338603b8059015e1df444087991a35327e0098d4900ee01640e287dd1f5202bc3bf886f0f721dec43f87d509ce069c38c8d331b26)) (q (ReplayFast.packedGroup 6 0x21fc3cb401380161c74161840107da02e480282490012305c60d82b30c76004c61d43fb80120924604423389ba130a005c2331aee002c11986dd0da20d7438f8723081a1d3a1eac075019a0a2401d80868467002c1278232846f005c78b87bc84670024391871f184e307c2088595181d069e0768133024d002e004800b046208cc611415f80fe068c0bb40af849a022e0048c2280170024005808b049a0574054807f0012305c6168c0f1812017415c807b03220d1c0098c3b09a618ec60d824305263fa41408c131806032c01d8cd0802701ec02e80090e321c7416281a71862004c26580af0efe21bc3dc815f043a06dc0df827f1835057e162908081170024045815f181608dc661415f82be414c04542b58836110a0afc08b056a1c7c3918411047641bc0af42b58116002415a8233184d0ad6045823305690f3e0248f0e8117022c17cc29b1aed0bb6165869685370024822408b81161e6210bc05d042d058e3c080ae82bf002438d871d1836307c607839107a9022e38c871d011602e405f818b02be33146638cbd00f6017415c8f7119fe33341498fe904f6134c65c8c45050200ec66880cb196d057e0b1815f001230b41248d7c82bf0a6c357815f05263fa412680770012305c61d8c0f1826300c02e84d30076032c7f8415f8dba1b441b1829b02bd0ad600487231f2a306c7f4818485373dc4045425b80ba0d1c6d942578ade16f20b1c0090015057e126800918360e440b1408b8116020415f8fe902be071607384d9018905de07390be82bf1c84261408b8012022c67f815f00161b7436883630e3a0e440bb8d2f194a0d1c543417787221b7436883630e361c6438e817715fe205431d83471a7d05de1c8871b0e3a29f20b1c0090e321c7460b8c09213230ea0afc6dd0da20d8c6a38d1d192e0d1c847408b80120b140d3815f1816038c273808a82bf058c27381a7058a1c840bb80e302bd05de36e86d106c6002438d871d182e30244628c2682c7069c16280090e42306c07184e702bf429c06240a185d6031204fc2ed0189022e3da80c48027002460780d91861002e1268c2680131c740af808b0026027c16683ed07e20fcc1a180090016401405084e10389002e004809f0016022a004c08b013e057c38e82cd07e20d441f687230e3e10540b1808b013e057c38e82cd07e20d0c1f683f320de071400480a109d20a6a0b1c09f20de004c66584ab1891027e04f808b02c617da004c013001202a4810863b2045058e045809f1efd028638d871d00fe057c0bb80eb00260284636819d19e9028664681931961002e1e7800a80273f0404580090152057c38d871d014241bc16683ed07e20fcc1a18257002633ac15a807f02ee058c07581a715c618ec14d4257811602840af871d059a0fc41a8906f07f61c6c38e82f900fe057c0bb80eb011640ac1f8834307da0fcc00480a900be1c8c81e902d15c6062412d8257013a242a17cc71d0116057c1f6800901521c646248cbf0556096c12b8cc109ce1a4c17782f911390fee04580a102be1c7416683f106a20fb4391871f07f6105438d871d00fe057c0bb80eb011640ac16683f106860fb41f9906f00b2071481e8ae3016e132403c8fb7015e31c40198fa687f7022c050815f0e3a0b341f883510012330a050c08b0dba1b4405082b502c60fae83290af21050ad60688009196d0286045815f0e361b7436887190e3a028415483ed07e20fcc1a183eb00fe05dc1af802701d6100413f82b515c50fae38e808b02be0aa41f68009197a0ab48218cc08143027c04585f701421324854808a8143022c050903f0e361c7403f815f02ee03ac013808b00b21c641f683f104fe0fcc1a1903d15c601e4057877b0efe21fc43787a30f1a06b40938c8c8143027c04583c3001233046638cbd0142134c85b40a18012331c03d808b02be016438e80af07d61dfc6248cbf10de0b443dc8ff907e1027e859808b8e361c6404590a50012022c6508cc50e361c7403f815f02ee03dc6418135013e058c82080a900f60fec694906f1a8e028431d8d07093240740ce8d99095713a48484499899242421fdc08b19420fec0c78ce287f7027c0458d5f00123284662871b0e3a01fc0af817701ee320c09a81631ffa1d8c43f87890ef60ab403d80eb00b202bc09484c909a214dc2d68d98879f138c848408b8e321c6c79c80090152164c045906f106e164c045906f18921c6c38e807f02be05dc07b809f02c6002405487f919aa016402f87230e3e0f3c6c48ca5190a352c019813500f23e9c05784c9212e36bc2d684111fc2150c1fa815312c10f3e2c9808b20de312438d871d00fe057c0bb80f7013e058c00480a90ff2335402c805f0e461c7c03d8815079e02bc26484d109a6321c6e081350b5a150c2088cf902a60fd44a943cf801202a4837881500b21dec43f8763079e18ec1fd8c78879f1dec43f876300b20fec643408b8956027c2c986af0f1e1c6c38e807f02be05dc07b81630f0e164c357809f0f1e23a4045849909a61df2045c24300f61c6c38e807f02be05dc07b80eb02c60164057877b0efe21fc43787630f1a22843ed808b215632541e78c76811701ec02c80af0efe21bc3dc877b10fe1f543b78281001202a4170866f0f06086c00381b9068e022c648829918851f6e02c8c9b18fa1f6c69048e98e36) (q (ReplayFast.packedGroup 6 0x3dc61ec831f074d3d0e04e81889e7f0b0c1f84f3b882a3cb664385bc9e5317042f34f258ae216e2790c2f108293c5e08b833c9e1f07e419d4f038e6e1cc2779c51d0b11370616483ee990b1b9c3998c849b7b19643984db98846114a6d9c81110a936be39987309b570cc436085e89b4f1fac1964da58dc217ca6cec38b0e2d366e2528cc69b331b042f24d9786323cca6c9c42d1e79364603a80791a5d363e103833e9b1b0c6419f4d8986f60d026bec09d02e2061a6bbc7390e6135ce037815a8a1b1ce428685bc9adf0edc3984d6b82e2359e252858c9ac71fd4181810c9abf09b41d64d5b812a130a6abc5d10c9d35561df8d518e7a103a6a6c4a50b0d35260b885889a8f1cec17f84149a8b0b241f64d418dd21dfa69fc73b0e6134ee21685e48c8317542e9802c85f701ec03c864085d30ba417d4d3787661cc2699d05507f134be16d828c9a531f4c1474d2184da194268ec14d0305346e13683a69a170c2c1cc4d03838e09e267fc07b00f233ba67ec87510a933e6178840c99eb21d43874cf189b6144c0624cef8b86190a675c2c907464122673c07b09a6203a671cf6b077642e2670c41b08de114266ed003213533662eb864e99ab1684668c51d0b0d333633584c4999715bc2db4c5b810e316c0d74cc983360d1c0934cc78a3a165c2c34c438cb6310a662c09d0309330e01a80648ef7177c3bd4cc18cba31f2212c427084a1b9265fc3bf067532f67ce821687f70d1c1fd8fa3042932e61258e36996f13642294cb588ea115a658c1b90ee23e7410a4cad862e0cea654c47b00e132962728458994313344074407880e1cc264dc03108be325e42b806289ef1f5c27b4c8d8cba195235bc3ed07de0ed464646b38d6e1acc3984c958b8217a2648c0c900620182646c31f1e6532261ee80c4990f0b0c0d28176990b198c3984c83834a3112435c1bb04be21ac0f54c7d8d2a1a4c63cc5d70ca931de34280c498e317d42294c69835e31860448c5b9ff61e92626c877088531262748c08988b0b447904c438ba2195261dc6590ca930d63b384f0986317c4452477781ae00e43bb4c2d86160e523bbc2850eed309e26c845098470cb47ae880307ed1ac635a86b10e61307e2c685ac98371da460bc7a9035d304e29c81af20ba04a2607c0270419302e08981ef005930261688694980719542e885df04192d06069828510492bfe29b85f508b1072e0e5820c95c7404c0324a7d89ce169a4c0c6eb0dce0e32474c6c50fc10a8632f829e853b0a84397829c918b0b441f648a5883611c422148a18cba1cc244ec38f07e60f9a442c0071107404c03048818cbe0a8a43fccef00c91dde12f87c90eee021a43bc421083e1b92437c2d107dd21ae3d887c490cf0ab4428c0cd00760a24428485d8672216e028811c90af1d947fd80888f870334156803b03720a2410a87b71ff6021a1b0c1370f850d661ac86d706c1019e02c806690a301d47ed478380ba1e0a427c05d1b6521360c78fc89087108c796425d80f20972420c0d5212520ee26684f690730abc67e48378e3a3cea0d3c18f034d20ce0c78d0a9057063c6c6482580ea3dd240cc2b31fe9019602c806480c30164030406380b2018a10ac05d0429097e03c825e82c301dc0b0416580ee0592043c075010d125603d84948433017410c421d80ba087210dc05d043504be02d812e8253016c094412b80b604aa096c05b0259049e02d8126892701ec249449780f6125a044c0750111023603a808c902b21dc426481390ee20ca408c87710811f3644187cc8e9321bc3a447b190de1ec2407c87f1a051d0643f8740901721fc4094809901620223f5c80b0fd51f4e40587d2901b20ec41547ff907620423fec86710ad1fee433884e8ff3219c40747e390ce210a362c8850d891f6e44288508faf1ffc41247d1907221723d9c8390f651ea642d87a88e8b22043a247af910220323aac8810f5d1b1643586c4802f1d5400b47518ea2005a3a6c74d002d1d263a480168e8b1d1400b47418e82005a3bec0d100b21df211ec05d04791f0e078805b1f49098626c82608e9740fc3a547bd81023cfa3dcc0811e850a5e0408296867f1bac19f46518e32194213fc08104fd09de040827684f3020413c427b810209ea3dac0811e0509f6040827c87531c741d445898e36162232ac7190ca9162e38d858a8b1b1c6c2c645878e36161a2f9c6e90be5194e38c86528caf1c6432b464f8e32193a19ec6eb06790d06375834086771bac19d47178dce1c5a1d5c71d07550e9e38e83a68027124400947998dd63ca23cbc4231e4900260048c348f1f0024616478d8012307a3c4c00918351e1e0048c268f0312ec398477f8cce1cc23bed06b00c1019e23180668ef71774016474f8e7e1cc2357c7e70b2b219c3e84593877a19ac14f44ab855e035c1fa82de88271f5c3e1440b832e42341fdc19700ba0d1c83343eb8ff60f5a1c9c5a90b5614742c642d390721ff2057c4130e52102a009c00b0dba1b441f5800b0026229405742938ffe2062009c24d0116002c03d900507f60a4c1248343002602a41fd800b0e3a100416a83c300121c6c38c8c0f18362d0457f839307ee200c44187e320160d9c4c082d314ad004e1fd800b200a01ec009829385263fa47c88281049200246058c0f1826300c078803b0196021c0b0876f0933) (ReplayFast.packedGroup 6 0x69e02d81a69fbf01dc38c871b00f63f7a8b6c31922d9355e32d8d56852f0b2414b5097877a425a841c73521050da608b8368a0530e2481447b5858e1ed2026c04d04193f9e30e8fe6a30345ec463517f82e2162a8bec1710b121b8c799517b80ee01e4685517989d245de16580c4a2eb13942a18ce0a2e7078c1474d2999fe078c6948858a2e30c7c1ad516f90b21f4c146516d87620e9a8b5c01b0052110a8b4c13721f9459e3508fe90e2145967cf8062a2c70c641d883a889570a0c255516189c60b2c3258690a2bf13a40d285a8a18b06fc862515d8aa6146429f515b9c8637f28acc6f50de22fda8abce431b9e390c09c8de2a2ab2e043378b82a2a71c141af4825806220923f7c5490fdd42762f5909d0d3d311606e8c44a2a33e8c096514f83720ae410a514d8dca21dc8a5c5db0059452620d8c26a28f1cec35c51458c0a0e423dec1cd0f7920960648824a1e7138487951118cba1774251864e9f9f0f0439c91108d1f00cc7e7468d8d1a030c347514384da0a7a8a0c7550f6d121e024848700e142de37785c1216e1c3289fd0ff0e1944f63948188807300e4634513b8f6e085289cc7590e210a5e1cd8296a26f16cc3985135a0c21f24810513386860f9a717c07500f638ba7ffc6d50dc60d8a428c6290e7d1ec614481b9055a21447ff83f30ee61ec480d81e9042a0cac1a1838c9b1b0ed46c65113855a034c889513185b60ff2897c19b21f944b61da81828efb063c3be512b8b06130a894c18f1835449e25d81889107220c3d351258072032c04447ff8e161ffc23347818b661e0260dc0d11835448e1a3882a983704dc60d440990f21c42203c409080d1d5e3ab84f4a24306e410a511f84b23bba3aec75d0e21447639c85b8a2371cf42dc5119837e1e0a60dcc1b00c1445e0f18333222b41942f54ff385663fca889c19b20bd44463328730a21f406c10b510d8de6442e8048f4ca213004c3c7510782e20c7c1d4510590e63d747a651038c32110a880c70b21ff1b1443847ff8ffe21ea87ec2b920bd42ce39d90b2a1f73d7419950f980623ef287bd0b70e2143d6252864ea1e7160c2d450f18cd6027426350ef83724352876c3b507d9407e0ca901ea1d717042f2507ba0f61c42874c1e30bd5439e28c8f56a1cb19a439850e38ee21d8c109880e98470c2461150e191d20cb2739cda71e51396662882e09bdb39646f681371ce5437e6fe81391b9d391e0998dce9c87391c09b813d1c85391e72381351ca5437610e8fa3025d3d0e1e08f42a1b70ed40b88182a1b33d7419750d787621cc26d2cda50675435615687829e9f06540cb8f4ea1a70ecc1d450d183720aec10b4ae395c6207a7f1c04301ba01c23cfcf2708a50e46273845284bb0e44142825d02ca00140088fe284bb1e7c3ce87c90eea09740038086a19f0ed43984fe385563f8a866c19501e204ba865c05b033a209a864c51f218f10ac37250c585660872861c19b025d430624e8cd4a17f0db420750bd8fb61f827b8c3af1ee142ee28485baa1731ce428385bca16f21cc41f85e4a1671c741d787309b571c14372482d8dfe0dd438b4829886620a429a86bf0d8617a4832832e905320a441687e30fd636aa858c433215f170c2f2436986d23dfa856d0ad0fc6179c35d86c10e1a3d7c19850ad8fce21e419886bd0e1942ae25284c49b33366419750a98e4e127c26150a58cde172431e50a3878219ac04e82a298f3020c0408c78a13f3a4c74d863b1d4542764088862a133170c2f38da79b4e211a84bc07d010219a410382a4a12707e414e509183f20d0265eccbd00c9422e1db833aa10b020c03f858aa1071594816508180de0562837c0830102310c03e802500321974837507d8cc21cc232bc6550cae196434a507b90e641ce7ae810ca0e3157c0848f62a09f198c827506f898a130c2808442a0cf179c832c7e30fcd417603e807f030d415e1dd8f8ea0ab02f405c808300fe40fc2d5858aa0a71a043e88826a0a30c0c12a504f810601f428384c2a09b096431f4f4b8df23d2a825c7eb105917fe2ff86e4a0870ef48215049871640b2823c259073218fc3fec7fd0fed07461a581d10e1941162e185e6a08707e415241d183a221f26b7c6eb1add410628a84c2a07f020c03f903d8a3a163281dc3bb030940de1dd840ea0671cbc0c24f598dd63d62817c5010b7940b637e87169e430ee479050298dfa15ac39b8716a04f074c0ea86e4a0471b940ea8f32a04301e41558826993f106c64f501f81e23ec280cc07b09a2203a0f4c1b903d1405e766845f1da940362738456a017071c13b4047808e01c2802c5eb20073bfc3864ffd8a3a35227fcc5c30bd13fde02a8c4c9feb3f64062807f1e653fc667e863e9fdf1a7c7f4c75b10f13f96711813b1c15005e14980169fc70a14043905720c13f8630882289fbb18ec24a4fdb883613027c9c0cf0d3600ec7c94fd981020b240624fd59e723f4632e86509f9f034c0304fcd87420fa27e4c0ed01e238327e3c0fd10913ede3a28764904b01843b28ffb10493ec602d90ac9f5301540164fa78bb21c0c3724fa5816e02d4349441385560b7c20990609f37199c2f94f95855606ec141825e9f270a247c8c0871fb20b827c6c69b05c53e1e2a18f8389ca115a6dcc4df1b713dfe18b83bf06790f9e0d083a305920f9a7bac3a30f71))))) (q (q (q (ReplayFast.packedGroup 6 0x199c00f80990882475292ac17117552de62ae8b78a4970904057523b8ab62dea3aec75d0a6947be1da83a9249a0c9491d4f1f823a44b2522ca670ab629121d0c3a11e3e0ed40b8904109ca16aa8a6cb391eae2d7a820c0b90fc93c7e33391ef22fd17b627085aa8b4b01f404180b1017a41021d0c5a5087a15cc220843b10a249548a68f1f0742492c78f85ed0dd21c743728327070a0472926c07f247d0e86220843b076a49341d09249a48e48ea1d0c327023a3c9c1d080af049a05621d0c3db07ba0e84671514d8b4a49548a6522ba4720e9a8a6c3b520ba110421d8183249205b491586092299495e0eb826f01894536374914ca4571c1c915923aa4ab2144928cf710f7a0db49294b6997ba154c2ad8b6890a32144913524780fe008c90d45a58c5a16928cfc48902b14646184913e8ba71bcc3778ad48b4b1694923919f0cce4944014801f0ba604742f98245048e4642929c3d906b146462b9919122b6263a928c66723aa01f404c923b249f17540f885f2a33f15cc333919f0ba617cc122824702b1467e913873f076a49248cf4157848e055a8cfc66723aa467c04c807d24764936915924b8c321c1a924cefb0a4d491e33383b50dd21c744df86b1097d48b605c922ca48b1724337863ea4871bcc3788a18a4830d64383519f86de467a91fc3a90756020491c523d80fe02041d5523b876a48e4016856182da486a2abc5570ab215845b4455792ce155c4b85239864a0c9c01652378de61bc45454bf997f20b6c507523585b626ea8ead1d5098948ce26280e10a2948c616d83f6a45f0afc13c522d83461f92915c6e90e3a0c942ea86e4a33f3dc41ec919f057e02ba914c4e708a11f9605f81a50fc9489e3748667219d20161da87cf100a0fdc1e183a70312094c042828ca36346c43e752258b2a201c1fb52238206060a856c1e3244214cc856514d8e3a00b4192914c98470b6c0f18c22a3af475c199522183c64014874921f8d7a369a90ec6651a6d27de4fb91e91575176e38185db0dc9486e79983a9059209e290cc6e1074d485e77f870aa42b1c043725213a3e63fe2908c0d721dd467e8cf8278a41f0ebc062827907ba0e9a3acc7590e1948361f783a6a417400c8575209821246ba8cfc5d5233d26fe4df91a98a0e46a2903c309220145c61129170a40b140c87849bf9756198c4df5203863e3dc41ec86ff06e21ef41ad520187ca3f628ffc6ff06e20d6a3b0c5570ec21c3a8fec1e30b82419e83391e6a3f7078c8fcc5c10dde3c027adc3c31eb547de4398f5d065a1b0478051f585fe10328f9d065066526fe31489bea3df0ed40b885890dbe1b8c41b8b8f8be612cc0c24a638e060d7a4dfd1ef137e1c7453183b51b5e2f52531c9bf093a468438e849114c60ed40b8917d1b5e162412986e319de0ea442a83031e8e3f641f28a79158e47a45004a638e3a0ed46d78bca937f12748d08a63137e47bc5f583b502e23ff48be85890dc60ea47a38fd907ca47cc2a98b8ea3e727f456191f183c624a64948ef6937f298c8d089bf23df1ce48f2c71d23c926fe24e8083092247bc1da817122fa162412986e319de0ea442a82c906063d1c0c180c502060f94199832f03c60c244df51ef82e23ff48be85890dc62e341da83a905923d1c06283e50306040c8828abe94c71c748f783b502e2162436687310e72298a8f7c49d0e3a12448f791f123e61ce48f2c3b502e247928f9ca1d1ffa45f452682530aa633bc67e8ef6a3e31c741da81710b121b34398873914bd47be18f83b502e245f41d482c907ca3fd67a38ff4a28f0bfc8a3409f8602027a8f6c1e30b820c246d385e8a3d71bbc38651e983c6479e184832ca2fb0ed48be50c78852431a5c6c553171947962c486cd0e61478e1d7831f07b20ea28b8c70322e10cc68328330a3c30b5414f442b885617828efc52502ea1622494c309125147761fa88da9a6f1c7469b44d789ae14528edc10d065e0c24540519d877246728ecc71110e63d74086832f06122a0a8d7d1af0e1d475e7af8710a3ab426c26b84c6a3a703041f751d186da0d628e7c3b91e054736013802904fe030c84d51b5817e03048da51cb82ba342a8e4c029003e04728e3c027109147161848330a387141406251c1a1e20b542759166a37f1b9c39a8730a37b147c016506da0da1c2a8ddc2f5054d217e3ed885ea27f1724377913ea37313ac2dd51b7901a21128dac27f0056426a8d9c9290e2146c61818332a35f43ec43951ad805a0c9c8d5c5210dc936ce2e18db32161405e80b8dfc9b5f1b9c6d751a98e7216ea8d3c6c70e61469617b82a6a34711242084f038dce3c0a6d9cdb30c85468604e83c102e206128cfc1c70be5467617882a6a33701542635199887e131a8cbc7eb065d44168828ef6a32b110410485f2a32711042635191a2ae259c2a88970a31f10cc802518d80de054a0e6c1cd058e09fa8c5c2f3054d40061659000a3130b2c34951878de6289212ec2af04b9433e38e90ce98b7032c62d4c0b83fe302a609c1931825019e06a80668073032c01c4f8d81b63e326dbc0d11b6d0fee15c83fa8eef0aac3bb515d8de24572622c07d1889450e32f9142a30b06640b241e9806a07a2067c0cf011135f61da8d7c9937033c64d483b81b220ea41cc0d7107143ce0d190f29e2f0efc78b5183859e3f82437c1a510dd) (ReplayFast.packedGroup 6 0x2ca625d85ba90530ed44144a4b863e0c6453c832711d2170c5fe432786320c9c37183b502e2163404192a091d32e2428c88e89427006408e905c8df30cc437c881117820cc44088319060e18cc5258a5c8df31be45948bc08df30cc418f8319060e284c37c925f149727e40f18bf916e91be692f85c31496286c52185190df23e648584c858cde17e2594c33114270ed438e91bf0dc620a60b892830b1920462cb8ffc8acb416427a402f902200bc2b245a19426078c53a45658aca495c5e245658b422f122b0c433213900be2b083b5248e0cc438e91bf0e6a15940178f772052498c2dc85bd02d2167428484bb0312047400e920f07b6468c1d3402f8b420cc439a85650e3a0ed46429083237e15846d3925f0b7a13ac25d818913f2040c125838b049e04740178829178649f416d8e5d1bee39e40cd8c1a905328dc4148b289b4f0cc41c0908297f310cc6d34b6186ce0cea408c81116c12efe1da922c96c32d8442c8bc496c33fd45b08bbf23ca2fe450783b502e20ea479983c304a6061404292250519480e9468290a3cb198c198873922dd3fd61988ff50e72198c5e2916f876a05c48f283a91e663d1c2cc859b1fb13fd650b8b6717fe0b6c5e28331076a05c41d48f3304a60b2455d859b22fe0614248808522de33ba408c3311022480c42c8bc124be0ed455e8b75171627e437c8433216214644228ff5101a297429a837d24cd204619883b50e3a46fc95a8c8517162f044fc8b451786146416d925f16ea10cc85888451022203429a810310094ad61da8171250a0ea4959c3e3255b0f9455d529d8e6a3c942b885ad251313ec2de526386621cd41da871d237e498c0c29273097615c42de525f8e6a488e2b6902ea43f02dc2d64859876a05c442c4abb876a491c19881711e8e031424e859922fd27de7cc8f2891d32aec47489f68743140412b43838a1213ec062433187422f5c5d5921f24460e0c183925f0a5a14bc198525f87061b8c0b8858d251240fc911929d1e3e2442911d21f253a0e0c18f8a0303c624a4564521f87060c645344ff9956e47c44f9433183c60cc47fc514b8e760bbc20a50b5a43e179a28bc7010dca12d62ec914a87072f5c5d585170a9e12d494e838324ae25c45b483852101145e5d584b524ae4a2428b929d02e2478c2e192ad240e2b2225acbab07064a74956832b076a05c42d0883707523ccc92f84b507c61ef49118b6906e601bc128863121692e4e2a98b92a447280c5c981e30de2488a958c5db00594abe0b883a88b4316843a749118abe2442956d2ad253a29a42af8f6f131d4ab695683b514d22eac37581710a3a495c41b83a920461d3c1a9833aa55b4a741da8a6917562e4c0b886f1106e0cfc19d811706ce263c3878ac9255721c409292a9905e4572204c4090bcd47d61b690e18e7647d27fac1e30b8643822d0c3b502e23ff41d485a30b420f8c7fa5223a44646ba3a7c3b502e24aa47fe44b587060ed438e81712512370436690410b1606144df84b50e9d369e6d38ff8a4af0ed49238171106e486c79987bd24ad4aa62d18dc0a54f07bc0ff802ca54b2af43798f0103b23cda92bc3b502e23ccc0ea83a907ba3ff42d08f6b24ad4a8e1c28d46a5433c7c939529f8cc6131a94ec38317b93dc67b883650f7a494a94dc3b502e220dc79b529990161dba204c7e3081144d61559134a40f1bcc90352138a5a14bc9094eff8e163bfc82249718abe154c4b852958cc6433a85ad0b506090e0e1c183a187422f321c1c38317ad438618490e08ac30ed40138560a51708bc1af438387062eaa474c6f9061223a292ec09903110e0e1c18ffd076a1b9c28e81710dfa408c19383190b42168c38e839324e60ed4373851d02e21bf4811903f1e3f05c41da84a1251648e242ccf6b248e0ea41ee83db252a03121c1c171076a4a2436f86e3248e3ccc90d88370f7a3d1c1c1929524ad1f9692e8bda870705c41da92890dc63ccc129924707061f940c2858b010a124467788590fa645cc50143839e3e0e0c5345297861204241975295893a13948bf4f778e6e0ed418c837d1eee0cea607c051181d41262b59048a52710b42f445278056009c29351b18b8618fa147c1e323620a3a93ac0990309408e38e902324353c7e1da817125121b8c90d801d106e149493a8f1ea5231b8c36a8727250a0ddc38b528f83c643a4147928d8fa6211a945c1150132061a942c171076a4a12944c171076a16346a4849d208216aa943c171076a0c64942d2471b821f942c59283896a0612940c30924ff078c84c527d85b63bc440383f6a4bf0ed492f921aa4f70074013811ca38713e48e1482983c620a293bc02724ed49e62128458a4ef00ac2939026a4eb0e043cc526386320df4931527383060614938c04b023949be05b85aa900f1d6c403526d86323dbe1bf8f1690a30dec78b43a18c560e8418c8f6f10a149ae28f86e4a4d305e419f48518c562142933c10306794996248842d097d498e41b833a9b833ccc6e083a8a4c30b6c34f525f803a009c78f525d8cde2f4292dc8790ff617ea92ac15d030547be16d8758a32710ec2f94b7996f226324b3c55b0abe259a7f8cff10e1943fe37785c921fe3d9a1d0c62d10a249547b586e90cce42cc1d085a517563ff428e90c10b46163428a84a1232647bc1ed80c4a327199c04c9192a4b3)) (q (ReplayFast.packedGroup 6 0x4af435c428b84b20a2a723c5530ab62c9a721c5971de5371e7218de31c8e371a85ed0bd0c7d4b5638e83b51aed4b4e14183f6a5a3159c967c5970b7146ae38091aaa59b01fc01651c7a38e09da965ceaf1d720a1471d4e4581063912964c1a507514b1e38d922d1b553e063c68f8100154b1681e858b2587136c2d552c1878a2892644c16f19114afe15f827a9b5714746d552bd857e0b1432852bb857e09da067c03d019d3eae18c833c9cab06844244e49830a062403f8fab01ee40ac029800b1c8b10740164af18ab62bc26e4cdd31c92372409b8e449bcf03b40944dd39bce374c09e8e549bcf04cc09a8de6a5730b2413f4fab8056009c38d88491f560304850800aa43f02cc90f4f0d877e3c322f6c5ed0b19056e0bc815a8d2f0b4434b52b789ca114a931d263142d4ad659283c515bd4a9625084bea54305ac2c4529d862228ca94dce631bfa3ae474f882b1cf93c36786924702260cf2948c3c516414a363ed863ea50f03b40c78fb0a50b106c923528395de09645b152679d7a3a341418eb2a4c72ff412c8b24a4bf1c148d552578caa1a1c13b5251822600b2923c31b063a00b2916c321064600b2912c16f0b194886382852106461b92909d23b17b9483e04e84c2a40337f44128e3aa3cb045c1a051a38dc60d6a595cb4f0ab62caa8b7cec71d720fd473e5115878a2542820c16b0b193fd607c80fb0dc9369e07b8184991314942c44bf98dde2e6a55dc65f04da0f0404e81fd054927761ed8c88905b26142ae8b74864f00bc19383310a9e1cf42dc8bbf0b7a415c1da882d08220bac0e2482d87b60e0a193c327005e20b455d854f13ba27e25cfc37321012aee2a789dd1576297429692209577153c4ee836914b520b6193802f105a153c5e289dd863e0cc41da817113ba3d1c79983a909f6480250dc5530abe25ea4eec3b502e23ccc90d8a1b04de2aea416c02f0a9e20b41934829934a15545cf4327805e20a44fc854f064d20a64ee8829005e153c1938bf91781340e2808cca97f32fe42ad8a4925022a7a193c331076a1c740b88185064e12ec258905922fe1b347894bf98662153c2808327157a4a0452e4b6d8a5a482a52dc55f130924362ad855f1219277618c8829005e27747b78a138ab6157c4b649dd866200bc41489dd10220c641da854f0a0216dc7bb8bbf0e4e37047b78a130abe268a509c5010abe24d437985c31e02482c0ec842d067e05e426349dd86620c642a78d030a023dbc4b1c55b0aa6157c4b1490f8042284a474c5530abe243a414c02f1b4e20a41988bf90a9e0cc41da871d11d227743938725064e3c4c8f286e31a91277647483b50e3a277452d86e30d9e4164257873094b70cc495a916e91d32ff42e188e914b50c9e1da817114360c9c6e04a1b86620ed482085b693bb153c2de83309053286c0178331105220444fc482986621cd4414863313ba3c945df929c90530cc41da871d237e4a14371882894370cc46d3802f143620445e08331102229740f1921294370cc439a83b50e3a46fc6d3802f0a9e286c3198b6d1e4a2efc94e92911051286e3198a1b060e49fc524855114a5286e31983310e6a0ed438e91bf0dce286c95a8169253a2dd42a8855d12dd2db65b689750aa225a26d3c02f222a468c6d38ff4a3470c642a791a31ede25e28f2c331076a1c740b89285030a3c4c258917ea3470cc468184fb06321bac1da871d237e1cd49438a1b0b7205a42d64979a34625e24eec9dd121e154448649dd8aba15544ee4b6d8aba15545b651a38aba15545b7497992d615444bc5115805e153c19885011a06369c5fc4d0386320cc41da85bd0b6e1c9c5df8dc102e216b406184e11a0649a42614d0387de340c8b649eb93d6155448d50bfa22a0cb284ec6f315b92e261298b88a0b305c42c6502f8d361d5a416c3310e6a20b25c4c4910c85295e05a80b307dd286e19883b50e3a37048208b8890b308841af46f98836115231ec5c30c790c4e37c8330805f0c4c9288a1b06620c4c39e802f076a1c7481788590dc61b3c398882914ad216642c8a56a05f286c189831910b22f027fcc5d30e15286e38e833106261cf41da8a1b0d9e1cc418f83190dc600bc4148ff913f1286e1898a1b10b200bc4fc885924a23fe655e91f114b93dc61da83d9217d2d861bc8d469437286c189802f1ee2170c9524a1ba5360c4e017831306320c7c50d832714ad286e189831f06320c1c0178b61143649fc2e189bd0de6481c294920a9437170c50d86f31dee482c439852910d92d86193831293e704947314313862600bc5b08ffd23ca27ca5b0c31323ca27e4017831323ca3ff45b04a579ff2295a7fec33114971ce437592948627292c017831313e627e45b0c5c316c229724f9ca57215a27ca5b0c1e308110c4e0178a4b168a0c4c5e14805a54e0cea189cbc113f2170c1da831316c22af2189c2db0b861bcc77b8eff11da23bc439887910fa21d49059167100a07940ee875b101210c429481170d3e44c443689850ce219cc06c81a906263eea597c519165d2d8620481d916c12e265c48184949700bc1da817107523ccc164825306622aec2cd917f030a1244042871110e6214c6778a110f9a0a345fd82db16c51be639c92948a1b15bc286402f805e1be45254ff597f20cc27bbc563205d292e1988a4b17f320445e24b898e62) (q (ReplayFast.packedGroup 6 0x150c711861b0bae3f4230dc44b1e72165c78c861b24254f8e200886e98a304dc705489d85560a0c628889d20c141d62669074a7c305047f64c1f834a192c60f53df9c3208b470853dd8022085a9edc0e301894d768b0935d0d4e03a27cecf9d04354f6626584cf1c3e389c3029334a7af11dc61353d5842a3e747f64fa990ee3ea29e9c01104294f4606a8064a79f385c1248e18a137138484d53cd86a2386288cc07922314f2e70a93c987ce38320a7c14f1c313dd61418818852f0ab402e8783104e43bc7bd81b7037e1f4470882811c2a19f414b8f750f7218dc1cf921a997b000c0078cbca0bf382c7f2905ea78f08b470c53c584723862301c24f1c3117fe30185fea78711c48a24b79878202440c4496792ce2de29e0cb5f163a0f1456a454795a22d6c1e28b168a83151c2a086e4a22b276c4e483c513a9073e2a4854b039d394e4a0911512c1378e73e8de30276394a9dbcef715a140460689010a65b0ecc9db491192222802571c0d515c64cb29dfc13702594ef6996863b103a0f4c24a528da51a0a929ddc1950f3a05821fdc1b907f54dd60279374a773107422153b7875a06841d345a98b5241540624b3981ca4bd257dcafb155e0f1459c53b58106020461d53b385b6437a9d8cef71e923bba821c07d0102410a448c55f11214ebe2eb8c8ca51b006401182f5041934de3358d368f970a2c12c928d0f954eb663e86529c9b04d472645a58cce169421e92eca757020403f831f075935be39d8d6e8caf02f405d80830102195a9d4c3d30925365e040807f0762365a9d3d04f18f932de6dc8cb709854e960fc91e4a32f42bc90588470d7a465a9d1c2a508920a9a90bd217215d4e8624e85990b0d4e7e040808318854e761de81f9053d4e6e39285670b794dc6168865094eb1b9c375937114e94e6637486e7044a18d29cbc0ed033a04a29cac0d501a635929c9c1b903820cb2804c6f32012479a9c8c6c10659478e0b891e29f333e642f2538f83c639ca9c6c23508194e2e15d82ad1ae14e260dc9387855a085a9c2cffb22494e0e1228c20a70308a4128537f8336379a9bec0d526014dee39281a50b7134ce3798d32a6f3054c1278154a6ef012415a53758dd20ad24c5c55f13154dce2af8972a6e304244d2536f8e060d8a7f8c5c90cde3fc267cc38719f147861e28eef07ee094c8f0536d8a861e5a84dc4290afe426a9b5c3bf19594da60698770a5d34ba40165367894a45fa9b2c4e909c23362964c1a32591395e0ca818d0332395a186c30d065d31466288770a6c71c6c3985361a162156c90b535f882646c29aec6a922c14d6e2679086a6b31edc7fd83d4a6af0d9c65653558a0e12fa9a9c2b90435468e36a91a2a6a303240324785832203643c2534f89b2115a86fceef078a1fc27f4cfe90d41397616886929bef437c0a081371cc537366e68141026e39726e6cdcd027237da9a6c0f102514d2e07881609107409c13b41b5910606d29a4c7d709e106b60c781370359314662882dea68f11b48a453458062018a9a1c311072d104e0dd828308254d06331865d1f4942360c7908d024d4cfe0998e189efb01e415582831ef94cf62fa81b9042d4cee1e0865f237d4ce639a85bca66f03640d7411d808a047299ac4df08461162999c05b00ba0d32998cfe304a14cbe7e987490a36379a8fbc10921b142d68fb86bb216947de8fb870c9cb3034c72c8064a5470eec951532d899613ca995c05504194ca67fa811c9f4f491c0168111067936be38d8dae93d723a44f548358dd63e9a2c8c59102c23f1441a53278e321974781532587c202ba98ec3b726394c8e2548586a6430dbc057531f86ca3d5298ec36519594c6e02a8e44a63309cc1328330a10f036c8434d178a96152481347df80b2345a13dc0db05c213cc3eb87de81df03bc0c6816083ab09ec13b81d50c9d4c5e0c98db6a313192c8c453159d3e0d1c763531381a60192988c6f11ec90f1e1e383f6a61f1da4031530d842617ea985c171076a0ea2984c30b072d405631b86908a77146429d41ad81a206b480a8062a60f07647944fe99fd21c32982c30b0d893ede7db806486930c441e283489a370ecc68d4d218cbe3482356c6650e521ab41534237837208dc8a74f8d85623e32981c1332605333604e8ccca3cb0efc8f24b61876e2d82978c73d0b7546563359194988b069462251438766450a855c65d21553c9639a8f249f570ec47d543778dfe1cd41bb92f08f6303243d850e380ba438a7cbc05b1f2d3d3e0c68f4ea607063c6f3530188be00dc03152ff8f761da40308007042d407e03b901ea5fb4b5419852fb85ee0b9c06252f9878246fa97bc3bb08214bd602280709e1f0ef478752f3877a1cc2978c5710e2d3c263358f089a6734cc38651a581224692977c0bf01821a4a433ceb91d1238ec4338e9ea5db01f404184c4a5d701fc041858c86bb0d741168362a5d348b492f524d876a01fc04080b901761adc92652e78776351a972cba30aa22e1a12ec0cd04b94b8e5af85c916c54b8637086d306b94b7e2ea81f125bb08840eb52db8776062266ac5870b1a33540d180c490b706240c280f710b54b66029811ca56b4ad45b3526b805a05b491f5159863e454a786c70524d52fe68ac8bf88417082c786504d8b92413296bc3bf0312061408992cc9f4f0c5c7d34ef38d0e) (ReplayFast.packedGroup 6 0x13647128e1f1c42067403d836101fe3ec40988aff00e204aea028dc281ff136471083611c16016c26484e51c4a067417484df1c3e01ec407876301fa00a429b81250a721154711846f08f638749808dc281fb382c17480eb005203f426484e509be13647128e1f1c42067403d83610e8614dc29c8e2301fe11e422a40ff81fa13947128e0b0992067426c8e2106c20ba426f8e1f00f6016c4138f8b0bea182c10d8e1281fb4fdc07f8e170052184c22885210a6e114c70580eb0256150c712819d025e3cbca0293f90bea382c1748c3f187a4bfc709860f0c2203f47138e0d09aa407a095c0ff1c2e4fe4014861308a617d422885211e620ba42a68fe50256087679792ff038b182c70940ff843a3884014861308a61144010800d01fe039c0e281630892186a10ec0290c26114c2fa845105d20d847cb8e250a86388c3018dc31fc204ac7f284631c2e1e4479782c11f161da47098063000e08727f0c0290c2611447cb8e250a86388c0958f2f1fca118c3b482f69f2f0d84014861308a617d422885210a6e382c17480eb187e30f40ce84cd0e8601dc86e8e0d1c2603f4307461388b63e5c79787690c06370c7f08e130582385c30982f7a7f23fb2160c021001a30fc61e80ff058242540e2824905ee38827f0c6031b863e5c79787690f223e2c22d82e9206a3f8470b80a301fd3f8622d82e91fc2019281ad3131fc3001c10a4f979f923e5a7edc4771c4104ae70580eb0a6e150c7f2812a9f2f382c075812715ff180c6e1861388f23f9207fce0b00b60ba4075802901fe0b0416182bf1c26386c70a819b00f22bfc7f583611c4211dc22884530a6e17d48618fa3218903fe70582e901d600a4010800d187e30f406293db018e370c7078137031e049c7cb8f2f00ee000c3b48e0d00c603f407f86129f93382c323c18f1c1d0bde2658e271c3e184432382f695ff3f4c80d812f15fe4312687c22908b20d0c29b90cc983f0d1c10a4c1388fa114a309c45b1e5509e613f90d304f1183e30786130dc90ba61548c1f1c4e009c1748c131fc115fe2d6857f0b06359a609c2e90462385c15793cc8c8f00a401391830c22191c1918c12983f4fac1744c13a4be4fba3dcc65d19b10bde180869085d30aa40108027001a384c15d82ad0566389c70b8e151826031417b827905d23e9217bce130566385415c8e1b05ee0e8c0148021003648e460982bb1c4e00343dc8e25183e14840804c1f983e14942d647b99c260acc70a82bb1c4e192c70f86370572386c17b83a31c1a0e3c05680eb230a1e84149849685ef384c1568e17001a00841548c130572386c06282b31c2a009c3dc82f71a89304e70982bb09ce389a12dc19320e9092626784d31c42343c70f4213899e0af47f54163858a40d20a7c0d10282018a053c34722a24d4a006d3f7001a116c0b18e2106c24f1470980c108c6117c7118e1d193e33848ba85f50c0a14dc7128e271c16501c62882bb27ca407c70d81a11c1900360b18e2106c200342668e25014e4ff46e140a782c6388400684cb1c3e133471280a71c4611ec9b640a7a78a384c0b18e21001a133471281a51c36382c1a38e0f03463f241b081391fb64232006c1631c420d841098e0f001a370c12d8e1b034206947058fc91c4a09240538c131c45029e0068dc3029e00346e1847b02c638841b08213014e4f14709818b0166011c70890ef279d092605381631c420d849e28e13031602cc0988139267e388c23d8047049238448778e1684b7058c7108361042600346e1825b1c15459600f80709fb70fd49e7425ba78a384c0b18e2106c2029c0c582b904b5029e0b18e2106c24f1470980c100f601dc0538e1f1c1a108c0d081a31c16386c71293e50a6e14e4228847b1c45003670781631c420d849e28e131fb601dc001800d1c1a06847058e1b026e45946644fdb82c638841b08213278a384c0c590890572386c0d08c511c1638347e48fed27761da21b0c0d527ed084e2fa82131b8611f40b180c108a636e47ed42138bea062c060821327f6114c6dc841b1c3e387403d940084274f1470982b90426386c6288f9f06c14fee2fa80c108f24fec64f8e1ca7f700dc9fd5401806e1f7a0b1d3f7278a384c02e818b2806386c0d081a518a2383c7058e0d1f923894068807708ee501c0b18f2f1066386429b824b2292385c70e82ad006e3ef20b1d4031c3606947128c510342383c0688477280e383403b93c51c2601740c587690ee23844a008162a80f13542688e27280e387aa00d3c51c260ab4a00540788464512a01ce0b2806501609b8e0ea8074f1470983470572383c068912319623844a00c2411c2d3e7e7cf8feca7f73f949e28e1300ba062c7de80771c1a06849fd53ffa04e09fa9fed3c51c26062c0d28e0b22d2386a9fdd05f1c3545a68b48e0ea7f3034c9fb43618342383c1b08e0aa79b4f3470d53f78c06370a628cc511c1d4fd611c8e12a7e7135426784d31c4a388470f847526d94fae15893ea86c30d847064231846238629f8c0d50fbd4fbe2738458a7db132c20c8494a7d708d470b53e99c2e4f9e1258e188d03389c34d84cf01b617d415485371c16016c0cd93e51c260b1c70a90210fa21a029f2c19b00b60d1c86e8feb0e86406c008821ca1bb003400790dc9e7301e40df90d48c37389c05a84cf09aa134c7108e251c3e)))) (q (q (ReplayFast.packedGroup 6 0x3f641638e1a8023058c70a808101fa388401093e9278a384c15686031b864fe402c800d083600447f5807b1c3e137c7ec80c51c360b2c09785f50d0232f422d8796825f01ec70f84df193d00460b18e15010203f471093e9001a04bc00884531fb203142288e1b05961a02008d01b0c06370c02c93e927f200849e28e13055a137c70f807b20ee3f142728e2520321f5407e8e2109ce389c34d82e307e6030c0b18e15001a08f470d83ef1a8a0d0c1c783a3042a38340088164847b4fa49e28e13055a4fe43018dc300b2137c70f84e51c4a40643ea80fd1c42139c713869b1072383a0b1c0fd1c4200849f493c51c260ab43018dc327f2016403c911920423fac2fa87d12026048470e841b025e36e41c88e1f1c4e18ec34d867e825f180c6e193e901fa388480981211c3a116c2378510824300dc22f93d081fb058c26c86031b864fa49e28e1327f2003409782c11fb2385417485f51e22387401b80fd102e404c80d8061024208f207ec47709b20ba42fa8453082e03f470f8e27001a04bc1608fd91c2a18ec010849485d303f470f8e2709b2003409782c11fb2385431d93c51c2600847f987b707a6125a097c0fd1c3e01ec26c802127d24f1470982ad27f200341a7911905d204ba1a7d3e9278a384c15693f901fa387c03d86031b86016401085f51e22387401b8c511f790ba601093e9278a384c15693f9058e213a160c34f1c3503f616085f508ee03f470d879700424fa49fc93c51c260ab429b93e51c1503f626c80210c06370c9f493c51c264fe40068fd91c2a11dc6dc85f5095a3fcc79c8e1d1f8600dc3b1931308c2388c9b68e0b033a3892010c0fd1c4200841a88e2709a6387c160c4771b7103f61748e2527d24f1470982ad27f2180c6e180fd0582386c26784cb1c4e387c0418c8286a300340108e2709a6387c7eb84c927d24f1470982ad27f2180c6e180fd0582386c7ec861b08ee1e5a010c2e91c4a4fa49e28e13055a4fe43018dc301fa0b0470d802119050ba69f493c51c260ab49fc86031b8603f41608e1b001a133426a84d11c42389c70f82d11fad03f670593e90c06370c00693f31c4e0ba471284cd09a2388470f8fd701fa383a174d3f31c4e45d42a18e1d05d2388423a82f78c0a4032174c6031b8600dc05593e9278a384c265845f27a2387c3b182e9266904860908e0a858f0d1c70542978f661daa118c0c5004a114a116c2b11fd5073e11883511c46118c2728059001a30fc61e8e17052e11640e78e0b1fca0bdc3b190131f960b1c6878e0d00fe08b406242c786c20b3416382cf1c363854713819b00f2084a14bc41b1c3a00dc2118e1f06a2388c23184e506c20194571869b1c4e0b3c14b435188f23e1a116c60f0a9e385c70c8fe5045a382a1a7c1911c1d08b63b187c106a2386c1168e110ed61d4c7e580b7187e30f40cd861306860d541a7812d0a6e49e2309ceed1c2a12ac7074351816a08b470880c7001a0d441148eed036e227470a460fa7be00d406380648a234fe48098fe51fd90ba615693f900b217d465e880f099e181471342c19c16066c82f42978eda1f5c3b1880b0996327c70e803715c6106484384950d324054713421d8ba217ca0b1c4dd0d4e4f9c70b93f91c32383c16080b501ca370c02c82391c260ab41228e1105d2388c0a0821d0c0a3fb434887630ed218dc3e087a91f2a0a5c70a8e1b26ba312470f81631c490ba605a86a709ba122438a82c58c0a327c8a286910c6a109c32d85f2858338649fa93e71c2e386470793f90d4e003402e82ad049e09146e18e1103720b14711814119621dc41a187630ed21f047e187a9042e0b0414b85f51c36312444e8e251c2a058c8b08e1e858b00d470786a709ba122428a85af1c4a064c60d8e0a852f050414b42c1a7f20b4470d8297832221a210ec4611c3a181464f41c588364f0a0bbc65f054d058e0c990188253039c0b140ff8042003407f82c502ed008601080230032009430284770f3d03fe7078dc31c2e03f4264800d018a03fc709812919e2181c34a41299c1e370c07e84c9001a16ac30885430d2a388c0a985110c5e259a07fc82b22460d0c70d92db10dd03f616782d11c26448c70d40a3a78a384a010c0ff038a382c3238e0b01fa0d1c70d82e901fe17d4051821d0686003470c80211c2e10041f740219c16180c6e180a301fe17d417480eb00524fe401084e71c1e04dc97f8f2f025214dc228845b197a4222010c2e927f2028c07f85f52232385470580fd068e386c10e83431c4e008414b82c100ee0fcc9e4402181fe18243008e2701fa0d0c014801b0042009c0068c3f187a1a6c71093d7235a0fc2160d3f9052e0b8c007910f0fb1087616182c91c2e38549fc911881474fdc70594050582028c05584c901fe17d470582e901d600a47f6845b08a214dc10e8128858302ac70580eb0ec63f2c094853705824f6471042c18052132407580ab1c161d8c7e581290a6e11dc228412f9c363f6470a40ff805203fc2298fdb1c16191c01480ff08b204bc71285430582370c7f2836108a6116c29b8e0b01d614867cf8128858300a407f8c12825f0d8401480ff08a6382c0ce84cd025e11f46e1412f805203fc229845b08b214dc70582e901d604bc0948fb11e5e000c987412f805203fc57f845281ff382c17480eb003602dc26484e509be) (q (ReplayFast.packedGroup 6 0x414a7dec6d30dc21b6461e47178e6e1c5a7d1c2d90cee1a7a7d0c2d509d61a827cfc17d09853e5e1e28f389ef734dc1984143824a050a7bbc3bb0d453cee374907c9e730c447a54ef98e7a0eec79d86029cff140425f4e659fde1c3272ec10324a9389e1b686029b3b08948e846fb90b60a9a091c6fb1b39047e091811f1f75389637490e493e715644f94e2382ba390a710c443009e130a70fcbf717fe19bc5fe4e1d9cfe399409b8dfe9c37199c250843b0989386603a8059019243e270bc5a32541385632a864f1c270b2c34a4e1180a6110a707c27503ad382e1da8171243532b673a8e5b026e37c21b5c36b19591c5e1db837d06761b5c38b4cf18cba433a10ec65b043930ee188886c90cf078c41f8f5d2722179a3a3c2c10dbe359a35bc56b20591a5e3bd8c3a85df45bc433422789d20b440d28e0b00fe089c1dd818901ee1adc34b86eb0e4a383c177914b0e8e33c42de80e9029a04723a3c4e905a2069470582270776383c03f914b206205c43a34e0f8d2e1c9439586eb0d6e0b440d28e0b044e0eec0c480f700fe13a47078e1121e631f426284c319d64b64073836f0829384637487250e561bac1c18f77273636f42634e0f80fe06941a7921f070644aa351c2fd08291a5e16881a51c16089c1dd818920561a5c39d86a28d2f1814624422785a2069470583ed02e2457c27485ad076a06240b6807f044e312434b873919e21f2c32c86eb27364b6426342278d6e4d041134301826e04e46e2422785a2069470583ed02e2457c43784e90b5a0ed40c483a302da0c7c03f83010bae19541c184c700a6391411381d722b20dcc42e4e0d831e06ba180c2d1034a382c1f6817122be1c741da86b709d216b40c4816d00fe39746bb8cf10dd64e6c08e830101d1382e0c2903b21d91ade0d282d109d2320c7ec807f20761ada3bec1370ef9378e18590be814b134c0524dc3877e46fa6dec0532392110a6c7c42508a1362608d8113096934fe0278c4c9a1f0f145964cbd89a2124a658c059055a3ef2650c22122a531de12c924481f703ec8de47fd86e6088c1ef83588c7f18fc3fe839498a30c5c41a92b0987f19041038400987b109422a4c1b8e721f2a609c65509660a925c8c59b25412bfe32e90f495c700ac13b827d059644424c6c5df058125c60a58b38913b0dfc8f2484fa406179a40bc65f04da0ecc152480f8cc635da102c11b04091f7e33281fb23751f5608d8d8c8f971c646de47c18d0e31da3cfc3bd248e0cfa3c8c3b71b111d0e1db931d00a24c7a357c1031e851a4637886ef0de62eac5c58abd177623c434889850ace08941b99153089a48b403481588d23157c3778bbb0c461a445da86bb16ea10cc87b41438e22050c3ca887a8d231bbc30c8bba88b319ac22c4681877a07e49ab4205840a3632323c55f0c8d19fe393872f0819191e2aa8b908c371404263461392e22632308c1a31091183e8ab915a8c071cf481b4511a1c218d226fc737271a47fa142c07505560a147bd44ab8566446224bcdf71bc50c761de831d0226363a24ac71b08b111be357832c88b31bac97944038cde1a72200c6690be50d86216920486ab043c7a143538b86481a1a8c30923ee21cc77c434f834a16aa174c65f04da1952163c35308060fba160c4a51919098632e866b06610926335920e847b19bc2e487ca845b0eec69f41cf81ae08b20b2c347034e3e8c9a94163808a32a2097c667237d04ae06c8ca081ff0edc98f40a588323f72051c68d0d2a138c32a4011893e1ee2006c0a31c320034156824b1c2d00360528603025e004407480ff1c3e383c7058dc3001a384c09587631f963f0c23b87971b7214dc2fa93dd106503fe705860309a6134407f412b9c1e00347098e0b0c06370c09b812f002203a4063806102c611dc0028e1d1e2245242fa853725fe3cbc419400da7be382c3018dc3026e04bc70b81650022031c05a800d0ee21d8c3b587c10ea6073c70a84ab0256386a0e7c1650c163bb2097c165014a02ac7058011018e02d43018dc3001a039c1248e211c1e389c266812f026e38947098e1927c643f470d4165814a0d0c0b28e13039e133471280ab1c16004406386031b864f647d085431fc9073e70580110c06370c71080e71c1e20ac70b4165868602ac7058011018e180c6e193c71c2204bc7108e0f026e1dc43b18fcb025a14dc130412f8c06370c26684cf1c4a389c30881ce81ff389c07f8e24814b0294051412b83762272052ce0b0c06370c11e87690f5202941f98e0f01fb063c80840a58c06370c00681651c2206e400880c7016a04bc11e87631f8608541a1812b0f8203f470b889d1c2a085c70580a507ce438c0ca8e0c847b059470886031b8600d47058011018e50140304165848a3862052ce0b0022031c3018dc300f201dc0528e151c1a44cc7d040fd825e382c00880c70c06370c707818f1f4238641a1840101fa01e403b93ca81fb382c0088e0f031e039c71080c7016e180c6e18059101e3ef43b18005006e03f47d88e1d1c4614dc67041638c06370c01b8011018e180c6e18c5100c104be0518e0b1c36066c00880c70c0645a46e1412b9c16180c09540fd88c64f82010c2d501d100467e480fd1c4200849f493c51c260ab43018dc327f200340b18e150022387401b845f02421f7c3b1807b001e3f0c70f821509be) (ReplayFast.packedGroup 6 0xc6479b81ef03fe1bac38e8d8901f703ec90a451f8a3e145a9ebc3850af94f4e1c28ef8a79f0e149a2518987864622894c37b26222df454f86f32252292418490ad13c242d47b081d905e2450c5c18533241544a698886eb16fa0dec5bd873d26a935f60fc91bc86f72a7c9888b7d225221cc7ae837b149242b47a689e1020635f45ba437b97f20ed418c8b7502e24624102874f1b820dec0d29367005d08160b883b50632462410281a51b814c460ab8b86a1e7165c87951f18922331a0abca9f23e2055a968c11724f30dfc0aa51f195e62df48f88b7aa41f0f0466251f18e72483c52486f3251225b45ba91f125a22dba8f8c553262247c493c52898abe4a22907c73916ea1c6c90752f78e7a4bda0abc157170d4d1639e841482af055c5798b7d153e292437983111ec242b493cc1031e8627820abc157170d0dee1df93d312c5055e5ba93450a9e49e49e78967022e0dec0ab8790a4f34d14579927916e94f4e08b8182a4f32a7c59692130aa644a45b788731c861fcc93c534595e62dd49e98b7d077e1bac38d8a9f0de61c2c4398b7b0e7a22849a28b82a7a72bcc5708b85153e2cb41888ef710e621f43f98809072a0fdc12982d505b6428c4f053cf8a9e3be488d837b0b2e258a9e6c4b10b6d3be682b8ef922354f2e0fc9254a2531c343798a9e8d171a2434580c495c34f2c5708a889a1f00d48944ae1a796343c57053cb95e60f1454f53c9a04e09f28d8c2592361005e00b8492a78f09646774c5785ca315a9e2c30b24fd4f0e424903a9f433e848784e7983c6378a42fc2590cde491442f92609b9b373473c531f87824c7a9dfc0e300e14eee1238150a74b3f8c0c45033834216ec25d9032a73706840c149f78a3227da9c8cdbd0311028617e80a0a71b090435c535d894638429aacd3719e20c9a3e5c6eb077e1f2a9a9c1d9208927de2e086f513ed4d461fb934d84a60b5485153458b86485c9a1c52918754d060ec919ca67f15c499c533b87764c9a8e7c66b239d45468a89044a647076444e531f8cd602741525151a2a2211a1d1cd6702ea3534252865907461a5c3298c830a16023e04784c2a43309b490c82e8a62b4af406f8304a61f388479e5301a6020e8c6b3439389d20e4a980c65d094a0b0432985d718914bfe4309260a5e720d4991802ca5a71dec3724205840a4b4a899c1ef254e17748994807900e4982048c09121f94ba632f8730a5a745f46a4826910690fae0c88e651fd20af426780d907d5494608d9250a59f172464252c18906125a2acc73d0b79050e2ac81429f3710b47cd4d5586f63552958c207054d4abe39e83bb08294a260848f649adf198c6b7527982ba4252935c66f24c1441e1da9106a4bf3f0c3b19312a4b70b649015257848a495612591bca49b0f149698eeea41f198c7ac52038dde480a902c2f52379480e3378e64a3ff19b493051d18e1a21cc7ae91c78d5e3d328dec3c1013a19ac15351bb829a3d0a8d2d3151cc5462618c92ae9f33170428c86f508663e628c2c4eb1fd1460e2e0925aa2031464880517995fe1b7c6a65177885a14d28b4c6e3106a457e13a8f32a0fb193c32a82cb110541b6164907c8357030c1f84149835641b40698148a2b319c4276869c93c7154c4f14c0b80523dfc6059356a2af1c943968414a2a31f4c1454ee9899e13542698ee8a29702e46cb83eca2930ecc1d350758de241d2323cf0d25d1184e3238612a2671c6c37288358a4a148c0164429885220d2734c66b0c35395e0c78e57033a39a2895d0c31c29104e377866f23d63fc48fc8e6510f2104c3ad80db0d393fc63778ff0a2331bbc73241bf837e0acc12f510f8cbe177c13586508a4304ec2904e4d9c9a37e287ec3b304da2202848c3bd2121386609a8e18a1f31ed47c2835a820314940804c1f83360d1c8a88c1ea1ef02048bc50f58166030428a4cfd9ece33f49224f1da56e3c72879c51d0a99294e2a98a52a1cb129c8724aad955a24fc2a98932955b15542af8aaca1db0fa491c8dc0a1cb16642c550e388724a92073c0e70a293dfe1b38f7ea143068c2708f6d00524282870c42d21bb07f420050d984d6177c96e50d3894a1ee2866c66d15fd15a6037856902b11af635e90d89e93342c7a4870aa18b1ca494450c38d163362618c055186142fe0f681fb005942ee9608a32a12b0f149a140a78336029a75acec51d6a1a6c764508d86164262844c2e505e616a2843c2ab10d541f636b86cf0dba1b8c9ff50758de62aba7f9c18d1fe53dee6788f7a983f0ae460f505f831e4efa67cc3b919f11c8e1dd91a484bb1c743914197832e09727dec6cb1f791256335849482c7052c0b1505386fe4e9281bc66326a940d638c933aa06303249a2502b80624d42779c4e323112fe60128ef292e31c245fc448b891625c2810c3b524d5335628e8cd486bf0c8c1af4f1f8cb2495a724c0831e3d1d8637887608e471c8c724501f8e524b3a033c14100cd3bce00c924c9b571c6c6d549798cb23bca4b1c96312f1176e19085daa02b1cf485d50118f2e45242614f518c9e1954273917680a301447a84ff3819606ba7f7c38b21053f960ca934c9fc316f47eec727097d33267e9901b27a633227edc05b0336209a5bcc3a3016602d472a91c701ee2de27ebc1a11fb110161ff84050e613c8e2c18f229f2303347c84fc9833e))) (q (ReplayFast.packedGroup 6 0xb1627382c4836b03440da419983321642095c193025548ae0c981b0987f425c61f51d9a47a48aa8e0c6f5259d082e1059416a20b040430c93fd220945068fb895aa20b1c444398853107e29cc4708a6e93cf493458849d98e2221c43f690ad13ce27624e2c71112e721cc429883f11c3170c857851ba08a0d3621682fb83b22e22082cacd215a2712007c5f5001e076c184887d101221c43f688790eb621cc3e6810505f6266401f87ed06124ccca1842fb9b2223d2082c97311c22e5c8ac8f4124c244c433981a902661e0c1a6400f9226279401f88710fda0c24999887310a60414092851b069a003c17d90d1228207aa5c4d31f171233324f3c917005e27144f38f9713a12b5e539871110e63d7441f91d923ae441419781d9159a2b5c360802f0bca10b48e091bca3b34764539521d8e724872906c3b324194a9e0b692a6928b154c2af8944820304040fc92db26a749543cc518b8cd602548c5518585aa4612906d32d24194b6e08081f924aa3b9a84ec44d248d3b9e0fc8f0f06363b92760c2a71d820a92772d31f237a3b06172827e940f3b94760869b1dcd040630c861d0201176621f80578132015a080cd890a2e040438485d9213a281a8dcc241255d42765ed942f0c4615e2503c977140e00bc5f74a07a13a25dc56e870b10e21fb4503514b8b86482c77ec5290d89281e4d38b6517423e5c59145d98bb204043848a070662188c40891290ab600bc5d84a07a13a1c2477e8a07089644a49b08bfa9dfb157c29689a1241626526aac0bb2295155e2ad855316dd04060808517862e1c0c1b38efc896b1c6c81f851d0a2d040631187092252040425a907524da155c1db855b0e1621cc43c883f0eb64b6c39e93cf1aaa0b5479f86a1034a46e296dcbcd17ae47c69a9889c8aaf41d42ad940527764d8456c44b58202188c25a85570e1244a42ad8579285e50ca3c8c3eb07ed155e38491290af2156ca1792da896b040431187092252155c83a870b10e620fc5e690b117ad04063118709225204049f8855b0f2212d4a0293bb23e22b623c8c3b720ae1e442268fa6a7e30404311870922524fc46cb92150ab650cea19802f15a150ce01781e58de61c2c43e880903ca282a9f8c55b25b60de49f88ad915a247c654389c904b22af48f88db2a7e31bcc3858873107e1fcc71190b1255e180c5e08e171e7d388e5058b1717d609641888bb51c460e6296dd40527762b644a0843325b54eee379870b10e621f49dd880914224a445b153bb907e42c2080c1011b130dfc5d3c11727762272080c1010bb30de482b844d2829040619883bf0c461c244b3870122523e3c5d3851d02020c6c226925124ba491a080c71b077e3e3c37586e50bb2362419f8101254d46260ff805306812e9ea198ab10de61c2c439883f231242c45d35189968e4ec458244b59b2e12d27a5c06f155f045c7a541e5877e2d6c16d91891769077683a870b10fa202443d879510f21d6c43987cd05b636447789261099e19cc4a08a87117a2b44557828b242e44c41fb8f4103ca0774299843103224fc408f8144a5230b6c94883f6a86727bc5d3825915f927f616d89fca84f3fb42658c34a5b742bc3f188790abe1c427d3c37f248e3e9a536d2db01ee40ea4eec73d0ac6446c2de859f0b3a143c27f89dd05d64bda07cd42714d9009e0b890db24e6009c07c921aa863041428d4f4b870a054228dc7ed024a3d2c1a681b90572085c3db87450b96146c3625189a3120fda7d3cfa7004e2012a17c3791df150b60d28f3ea85705bc721479183fe04643c854298e7a0e824bbc5530abe25daa13cacf132a0d445cb4d738ade35ca526c553149950961dc82f1279d37e672f813b1bf11a4e26e8692a8470ab472c516da2c645b40b4931901892a0612a91e715012a8e2a98aa28fbf0f0404b87dea84305cca10858b0dc64b22a10c1730b1928a65398a35145226bc88f8a1897cf1bbc5f3541f8abe24daa0ec55f1331506e2af899ea833447c5865405a80a2b424c3c55f130d08b633086e904594a0e94189daa82b505c0ff81ef2829466604c9198a82f0efc65f83410236491aa0ac3bf24a2491c19e4fc989aa3f22a09c7090cc64bf4314815697cf1bc43798aa6962707f48de4a0797ce2b3c5038b1328062d5aa08d21f0b75503e100889ca81b068c2d552efa5de0fc24ffc33117a62d3456289ff28062c22a05c4b904ba3c12a04c6eb1ede0efc36e880ea80f0fa42a38ec6a80b2d6c5f58a0b162e500e12c93b0a803287c49c810923b54ff618486f30d5e3d8a838c6f3061241c2724d0591c921d3a25ac37f0dd61c7418c87991f5607bc0ff8111096a03ea6f3cf2f1bcd3c1639e8f04a7f720d42c353f984024d5a9fbc2f1255d4fd610181f100593cb62078f2d0b714ac633492b09aef0efc6bb53f3a4a23dfa910c6e90e32174491053ef86de0f841ac450b8aa62cc227ec50b09fa03129b9c55326e546de8db85e8a3eb0ebc1ec91f49c2f147470b41d583aa194a937c0b324dd4fae134829ea7d30f8c1f280c4a453106c91453e7812603129f2ce61026e37ea69fc4bf1a7e130a5b5c55316d524862af855b12414f8e2a9855f12454f8626c8d8ea7bf06940624b9f8ac62e7a9eec439097d04060b78100a2e30f641b69170a7b74a9c98e53d98a0e46f412490f100aa4ee290ac3791f56) (q (ReplayFast.packedGroup 6 0xb6c1f587588627003c0a2871110e63d7441f8709002e15e41c68d8303ba42c4189940083bb055c0178a96828b1c444398853107e1c2400b8579071a003c89490b1143e24e4552810923ee1bc48d78e510d8207646de8b88801f070c77b8879028a003c08081dd04020d4c1d68ba117361d6c93589ec875b3bdc438882f10f21fec4398801068a100c1d68b1c88073bdc43887ed28063e5c48a43ad8a32365c3ea8d8d0206044c29a86411f350d1628c86f306890d4e00781dd062b0c541009254862b080417dc7991dcd07760078101028a1c2400b8634801f1c2400b85790386003c30c814503ba0bec384838d14e23bdc43c87fb124627cc4d942fb9dee21cc7ae83091e9a4a5c29590ff133d077638480170af2070c1c6800f1dee21f4404828103fa02748de82d5049a0ff46fb9200801f1c2400b81c3028a3bdc4398f5d0de618d4894936103ba29bc8f3800f1e9907760a280170e12441431a41458c5207740a281010dd6070c77b8871105e1fb443c87fb10e61fcc37980170cc6504c97e9361161e14f44f241dd828605163798709002e15e41c68d830c52051433192fd26224d84a0341458e12005c2bc838d0c52360c6c287df07821ac487893b90491050e0fc9204802f18c40e182fb0202050c1a9862d17ce1c2c43c875b037a005c0a241bd95562a9c93589ba828b2b3c4e0926b1595005e5f3870b10f21d6c3fd887310a621c422d8eff0b86485c67f8431086a00bc8a581bd0a66051400b81dd15a5005e2fc926b11722a1412c8315002e190a0a2c70b10fa202443c87fb1212271c4e189b71e8217e492d83150f6205121a9c2fb0c6204045f3870b10e6214c0a181f90c5a4c7c0d48253159e4914565414590fa202443d87951e82047c0a242fb8286070c38888731002214c31882fb1266286455581090d7a3d8c8d78f6515421b04361830703b229ec29a930b085a0f0c5c492350eb10bee378814305f6247c1a9862d12710d4e388887310a606a4856890885f718b428c86f10c62070c388887d1012050c17d8353159e22dc45a89c1143e44c416d92890f210d4e22d832706a626ac0ee8a2286a74a2485689b685f71c444398853100202740d48a1f157e04248bb8e6883533bfc2e1834d242d050e0a1897b0386050c0d481010c6218b477b88790eb60bec5cb8b95265e4cc217dcef710f21d6c43988530fe621c43798eff0b86485c0ec842d171200bc4f4914b06222bdc93589ca84230c448a541a982863bdc4398f5d0de64a5c0d4862d149d06a642987f31dfe170c90b81d9085a2e240178a288287070c0a18101035218c428c862d1dee21cc42986f30422264477f85c3242e30ec216894b05f60c9a108c3bf1dee21e43ad88730de6172489f8c3b060e08444ca894924d63fc4901891304a60b540fc909324d20eb2108c5c91dee21e43ad887310a61bcc77f9217085a0bec017894f24d6242a0d4d2ab1ded050e0e185190c62050c311862d028e3bdc43c875b0422100c27581a88423249c1a9899083533bdc43c875b10e6214c2e4926b214a481c2488249120d051e4ce91911255050e3188709071a070c3118ef710e63d7494b88710fda3e5c22d862d13e6120c2448147028628bc6bb8a6a828f28c46bb80f88287049477b88710fda3e5c43d879510f21d6c3fd86f30b924c342fc926b1fe219bc90184030bf60b7402e8211226a41840d487c50286051c809803327a1070e91b870b10e620fc0e18413151242c45478619151648dc38588790ff62a448e086291525104e38492370e1621cc0e18579107e104c080838d0c3244a433c89f321622cca33cd0b112ad104e91b870b10e6070c43c87fb107e104c5938b352162172459986291699104e91b870b10e220bc43c87fb0826256429ec519068b172489f85fd068a4572209d23707a3049438592a910e1070e31183d11516146422d92370e1621e43ad87fb152217242fc913f0c622a4c7f8866f2406100c15581c30bf6036c10a93490f7d0f4631192370e1621e43fd863107a22cd49678b3687a32bd431892370c5a1c2c43983d116a614642e19217187610b4574850121e20c9a1e8c70b10e220bc43985c90cf204945ab8ff104a60f4428c853d1876163c573917d16790f4638588790ff6172433785fb00ba1d6c201920301b63fc42fc88710fda3bfc2098f7d07a23ce25abc70b10e62d5c28c9217187610b457685011aef43c40174af58c622bd45a44b4d990a2cda57ac5c9246e1c2c43c87fb190a2d3233cc5c912ba255c28c8678940b1bac6bb497392e61c2a4f2c9e5223e2bd24f3c9e7140919e661d84128bf3172433c85f8a61b172433d930ca69b48f454e4af9954a42b44dd4a51885a2e224f4c9e9223e2be24d9c75b0ff6294493589b2a66327949358b96a65f3fc49a69202961f26445ca8f97161d4b6e14f82a71dda4cc294fd1c714e5248e49591c1124526ce4d791c1136548f62e48ff10cde480c12985fb05aa0a741079330a4572b3c5658acd23822a92894c709225148566cb921482af1c240ab52198e362282605c3bf181546b606c922aa0db141c94f4cf98766486226fc73719f10e7e1cf906c823f016c08f40f581ea4cba1b8c37109bd3ede26593bc99631c748d6423780ba08da3d8c0591f6d0a1601887b0819b03341424c5181a632c22c8c6eb18a1) (ReplayFast.packedGroup 6 0x51c4a041bd90222af20a4cab90cde2ad20a1c0f902860cc449b8a7f143a051e084907a82871c241c680f90e2221e43fd8143028e07f430c862d15ba174c91e8ad4828f051c00780f90e2221cc7ae89c5143e24e408491db10222aca0a3c0f9028e1c4443983c105021c241c681490bc607f433486190c5a4b6c2be82d51d12093411a8dfd1d3e00d40dc81eb0f5a3f0c10c914f0dde1d620a4c853107e238455f414385ea18a40a1863127b1050e31483c102862afa0a3c0f91529050e2e18709028e102207cc1bd02860524379870b10fa202400780f905f22fec18a929114210c564088bc085f31bcc385887d10120cc45e98b07078a27f41fb41e586622c1a07cc1bd02861bcc385887d101221cc3f983c101f207e40f2866923c24d4c59041e581f207e4080800f078206f40a181490de61c2c43e880910e61fcc41f81e517d619ac8de91e105aa0be47f484eb21e210b48758bf285f32c7c4088bbc83cb07e41e086f30e1621f440488730fe619ac8f08b0703f24d4a07cc14301f106f60a18b62829318a400781430de61c2c43987f3037a05240f28bd705f2292c588909502ba390c5d742f9877e1bac017880f07d2288417c41e5829204040a18b5d037a18a4379870b10e620fc5aa802f0b8243ac9a18aea829306f437981430e1621f440488730fe63d745398309065a079418a91e9249a0524374866125fa4a5c4a64315a52e245a0f2ca73252e256a0dec2f51afa0f0437981430e1621cc7ae870914e6479c0a3c1d90c3a06f20a1c1430de6003c18a870b10e621e43f988530eb607940a38101063a0f441f584031022331c721849102ba429484a8b1c880727e49358bba87d70cc4a0c8a0287a3003c0a1831503ca051c080831d13fe0f44591940314290f464088bc2863b08041df86f30e1621f440488730fe619a482191e1063a4d4c9978b1c863b2c8c1028bc2828f079418a8143063a1864379870b10f21d6c4398f5d028e0f44538926b13690f461848f4d252e14ac89f899e828f29dc7a692970a56051a18ec709071a1bcc18a870b10f21fec4398f5d028607f430c862d238e1bcc53b923d14e1079618a8143001e0794080831d16a20d4c5b28b5f250633f21a9c81116890c7610083bf0de61c2c43988530e1219a48218353063a092c1e8431d863a19a41df92b1273a025c1298c3f0966331c5a19245167d0d4e33490430c5a08041df873f0afa0d4c1e8cda50836082a1a9c3bf049e002471241e5862a050c00781e50c321bcc385887310a63d741a98811198e12441e890a516bd0f464ae8a3f25122bb20f2c6f30e1621cc7ae81e486a728dc94b895283cb079451c43158c52050a0f2d29712a9050e0a183150de60f4438588730fe62d6c1a98a0b17de447c0f28b1687a3050c18a86f30b8600bc1e88ef7242e21cc43c87fb0eb60fac08085291876100c591926b1639100e4e78c8513a50fae77b88730de6485c189802f0b8614a461d8a3287a3050c01785c30de61c2c90b88730a5230ec577438f8622289a18ac143062a0e3c1e88a4b28090f461989404871f050c1c7431582861bcc38588731eba0c541c7c6f30e1621cc41f90b1005e18c40ab414383820e3c080814317de4cbc5f2414382860e3a1d6c7090c690e3e0e083539dee21cc7ae831594de4a5c4cc43139dee21c43798312837b0e3431881bc86270c248a542fb94a242ba0edc447248d070e489911f129107063798972837b0bd433292da802f46f412582fa801f005c0078ad8802f003c5ce800f002e04045f383d11345047e28085b6802f003c5398017023e06f449d8aa902121bc428c8ab71ec63d943ae8667060e2a0c21683b502e2493c90d41bd801e29cc08f80170de60c24385887310f221c443e8f5d22821d6c3f6882f10124ccc0de86290c324a5c4b4889312ea266c4d089171f4644c477892610a76064c26784ef1f6506f63168016823f003c08f8ad8820b1d540f54017801e29cc00b810514e61bcc38588731eba27640a4d2971325005e0078a73002e047c49d810915ad047e00780f98e2221cc7ae929e802f003c53986310c3a2f9c38588731002005c54d893b15522b340848519086614d200bc709071a18c430e866505ea003c5398309236607641a9400f8386005c00780f902022f9c38588790eb6047c0a4862906262f9c38588790eb606f456a85190e1621c441788790ff617242fc8761227e3d5c33d85fd22ba07040ce82151e6a1eea0a4c11f062a03e20a2c2532739047e07c810117ce1c2c438882f10f21fec439883f001e1c2400b8579023e050c0ee90b1154a2b2c28c8f570b1e447455f411f97ce44a49b0922a81f3003c384801703860e3438888790eb603e430c862917ce05140de83130292288c49e811f2411052638888790ff6470456a411f8a321c4443d879510e220bc43c87fb10e62004511893d11762b4c4e381090b9217e43b081db03c2052429a867b22ba10bc08f4313953226e49358a9c828b18645f386290bc61c4443c87fb03fa19a40a28aab247a2a9a0a2c71110f21fec5f381450e1215e4744828106260d4e1e092da8627093411a8dfd1d3e00d40dc81eb0f5a3f0c10c91210b9219ec3b04145a69a2a6207cc1c30e2221f440488731eba20fc0078017028a0c4c89490b101f2500445b8aa5116a27041c786f12262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22749838b1881eb047c0888051001e29cc09880f506121bcc7b0810321b60c9c5d740f5a0121bcc386887d101221cc3f989e70de61c3443987f310e21fb41848f61201200fc99990ad03be228c4e883c5212a3bbc1a4875906963d3c155825f10321f142e080f52609047e0288b6282331bcc386887d101221cc3f9900906123d8401f83c51dde421c1fb411180a21bcc0079053023e3d0a028c00f0222503c0de8315001e159c02881a90de6046438688730fe63d740988207203e0d141b08e430312057408190951e9a28ca103cbc313f20e3c52e4111837a003c0888117040e0c5608c86f30e1a21cc02887f307d504460de80510de60464386887110e61fcc08883151c46452c184929c862b046402881a9001e04c40de8361064e27c452a838f17610446379870d10e61fcc198834c80a30c541e0800f02221bcc38688731eba471c04e800f037a0c54374866b078206a429d871b1c2e430428e903f1c3614f42b3942b0b2e3d0c21885b70e02142402893a28a7b0f0438d8e250e121cfa29dc6f30e1a142e4398f5d238e297218ac00f20a61bcc38688731eba471c1a98a6e835318a429e83bf001e045c0de853b023206a418a86f30e1a21cc3f9850b0de61c344388873107e41140ec833f060e452a29ec00f037a04640d483150a761bcc38688730fe60d361a6850b960a447c4fd434d8de62db428543158a760cc20d4c1bd001e1bcc38688731eba14ec8e3835320a6297a08cc119080606a208cc1a9037a003c08b8119040f159c93c4119801e06a4379870d10e620fc8f88b468223425c1038119022230fc21d8fa6840f081c335833f062a1b848c94315840e425c19f879f0dc246520d4c1a90de61c344398f5d14823d34297852b240e186497141a9835229044ed90ad16b506a60de81a9013a0f040c481030de62d1440883151ec229020d4c70903520d3459d83c10e361cfc712434d869a02743798b5b26c2482c894842d1cd10d36379870d10e6214c1a68b468a37170c28d920a86c3147472441a98c5206a40de86f3001e14ec198870d062a21c48a58b46835318a40de800f0de614ec3868873168e214c41f8709035242bc1b08b2a8a77159c85c43458ace331c2cb93cc86271994040807d251a0a8a0e0c3190e9d06f600781bd0382153c96841c38aa62e620e0c1bd001e503c0de800f022e3d0c93681c32809051e8108147005906f60de8a530de61c344398f5d1e9a14bc0dec1c10de60d14386887d101221e43ad800f02620c4c314862d0a7629dc4da88af11622924898926105b63bc48ac867307ee03640de453b83820c4c3148619086329dc9978a708627003c0e085e30de60d1438688731eba04c41848f4d0626041c2959207227e172c2e686190de61c344398f5d1e9a040c804803f10e21fb4184933311f61d443d981eb28060e3c5dc90db16350e3e379870d10e21fb4184933310fa202443c875b10e61f346c8913124c20b6c77880d90ce619c40de8758862718a40e0c00f0382294c379870d10e63d741c78f4d171a040c218855b16d5070618981c114dd13be17a93d883830c4c379870d10e207040178211842228ca189c6f3068a1c344398f5d1e9a040c18988790eb61f3429d91c70a56481ca0283b521b606245d884ef13e114ee379870d10e63d747a6810306260c248e3852b227e501486d861d1759142e18986f30e1a21cc429887103520c9c1088a2c89df021493082db0c720a3221ac8531711104e04f86b887a300ac17a90bf0cca0ecc9f54345801e0f44a0783d10de618b4723870b10e63d741a28413062a10d489f861916bd10d629585191e9a28d2209d0db16890d16379870b10e220bc43c87fb10e63d740818f4d146a0d1430c8a3c87a3003c1e884130de610c4723870b10e620fc89490b116b5104e08181170de61c344398f5d086a3d342098a3b0aa614642e1802f062a21b221ac6f31eba214c7a68a3b146a154c0d444318ade46321e8c50b07a22cc4379870b10e220bc43c87fb068a18645a44403a81e003a1e8c6f30a161c2c4398853107e2cc45a385190b8642bc8228c3b085a07645728b89005d070e379870b10e620fc8f8400f801e0f444d1411f94e6040c885400f801e070c1e8855b1262507c3848aad0a9e24d42cb811e879b465c51241c387a20f34379800f086a1c3443987f3080610c40e1855b123a447c3168943102225920e1c00f079a0f4421a843108061bcc38688730fe620fc29690af12fa20440e144318de61c3443987f30e122444198911f128d100e007843108064dca218c00f086a1bcc38688730fe60f3438489eb223e10c221ac3d112c110c61938944882728d44eb92811665100e384862d12c50e3e379870d10e63d741c78f4c879b003c1e883cd0c5a156c4b643cd87a20f344cc43d18abe003a1e6c6f306a50e3e298920a86a71c344398853069b170c905834d1e010c7637991d0862b0c241c742f993a24a4458f41bd879a3eca0a4c8dd26921e120a3c16d273643b20a1d0f11c8a092207ccfa12379003e07c800f15b1005e21681031b31003e07c800f028604040a381bd002e3fe4439887910a61d6c0a48add150e272463b8ad4829320441a989bd157205249304017828607e400b41bd81f2050c0a383bf0dd6423c407414781f22b220a1c0f9001e050c0de8a25150e) (ReplayFast.packedGroup 6 0xede182938086f31b841e69246835706ac7a580e6869f17741e641db84ee14ea0d5c379035646e40ed433b8a0213020edc1ab076e0de43758f3726ae1e6436e873d0c064abc7828f3f0342069459481848357039c1bc81ab0c660cec0ed8577048e183c4c7434d8c1e24fa0edc3b706f206ac19e833b20ae07fc0ed80e683571e4419d8403035602f41a7908511e106ae19d81ab02261e441bc834d01ce100c1f083df27b610e48e19335088a4f9c260440386f2492a1eec6570c8d0d6e117835a87b717742188f270d290f362518c8c8603157c4c74261a3f2506a0d5c33b20ae07bc92881ab079a0c0419b83790f220f7407386eb015e18cc1ed871d0e0e21dc8638261238612fa0d5c7910676415c0f7925106020f7419b81ff06f21bac5d5871b106a02bc20181ab0e0e431c2c347958cde2f923c8c33b03de415c928844701cd17b62f6858888432fd47948bee87bb090419d43cd82d20f748b1433b81ce0de484586e3076e0d04311833b266a11c423b84c102f216345d5433b86f2039c82b8447282d0c0631180e6840f174c38640e781ce081c1db83790799011e0238071008a0d02073c37901cd0a7614e82a70cbe4ffa073c20701ce091c98e40e7840e039c12391e481cf415ca0a801f00522d8410380e7076e3f8c03880b501660bf420a80af0e4e10841f8818503f20cc490a817116f21dec29d422b8cba14ea103c379076e0c0495782070dba0cec1158fc12211081e18083790c061cf43758f0506fa0de418092af0c060b0c0739057076e081c06287618b3a0e0c978430186f21d8436e8851076e1a8c180833a8d4715f43514761a0ae0de43b0820b076e08041a947619ade1d823c2c6eb0c6a147ca0a47618f0a415c1bc80e7282a100c3b0478584821e123c6ce4d1cbd1e161bc80e720ae505c17582fd084633545d54761889a18d23a7c60b04a11c5e7308ec5068e3a7218ac7190e3a4bdc3c6831520491a8e4b380088cf71f2c19846019dc2117c76e45418c02150233cc5490b6d19ce2e8865b1ea118e638c85d72356147c01641f78aba246a073c0e703ee093420141f786f2039c0fb8ef9255e08fc8f2857883ef0de407383b70ae618e408b811302362ce47f18071016a02cc17e8415015e1c9c26384c303ee108231cc37901ce0edc1a0823f082a44f42f8c1551fc5108698e879907e10df60d2903281cf039c2108aaf06fa15d48dc837d0c064abc39b931d0f3232fc36e8dc31f7e40ec25d86210b4b3e1c2dd442181ce2abc2bc40e781ce1c5c180c2410805039e0738b6106f23be418085f108761694a0b430186f20edc073918911490a5e210841f005200ac3759111052e17fc18c8ae2820338a41808e2a81cf039c1bc8667076e08046d240e796c2039c393810106c31e5c25f41018c6a0de41a69057282a1cf45b490f50c7208bc0fc8673066204041b091a5158d19ce39384a322221314049868a8c731cf41bc8727076e1e6431c84c5012618f626c85148c7343d401484a1096221240c240e7a85e1bac7bd8aaf12c62d8431a8379069a4c4480b8379076e039a2fdd0d1042e0ab476145f98c0e09422e6c797201a355a1a6c2250699172e12c8ff081cf1364073459788861074261413b8276396a29ed12912d50a5e7228c8c83d30a5c0f4453b81461942165c2cb04ed10c6328865301061dea201c3b706fa1cdc20a43eb81963ed2143ce831c5a0a1c74943cd849a4d121c7c6091b1d0d860de90f510ca14521a9c66708763692080c709020218d21a6c31714c50d1630484251e4e363a0fbd31b083a07dc221431585a24bba17cc0330062003212fd155170906ce06881b2840f1cf435141dd83724d649c340e781ce10520dec0c3200d06ae0d281ab069d055e382856721e5047e90f85b6822320fc42990af24ca18f207ac4a102de00b2028d1bd214643c412481c70102015420e931b204232248e6400f801e014456c400f81ea1864088800f00a2055c09885d30e1a21cc43c887d0f9a1d6c40481bc8223047c007811107823d0c08a810f1f1e01442b3820701ea04c40ee42078c5a03d20eec641013a0a0486e843b005a07d48de824b049a48042ad8a9e8223044420180f4822303d4028800f0222055c83a870d10fa202443c875b10e61f340078051026206f654a8add1392364416d92611de244c41fb86730ce203640c888bd1f65055e31480f4822302747a183c1030a040c08781151f1e190483a870d10e63d740888a19154204340b88a7a8223154c28c90e10eb903d6007811f01ea04442b392d082230144568811101eb03d40288ad081eb003c028811f01ea06f455e83270ace165c80f83450b6e0624280810302ae10cc1e641bd8cd602747a18103079a10cc216861b153d03d608f8051001e06f407a8873107e42bc216852d086607742b785010c464cd47f041bda0ea0d4a088c00f0222170c9918f00835306447d9411f80a22b2208cc1d9216904460808be681eb1c343788af92485014600780f5281e03d4088805114e6047c2f1811906121bcc7b081030e1a21f4404862905f2436c5e041198de61c344398f5d23ce21f440487f3249a046207ac0f50de6047c38688730fe601440078117077e060c0ae9095035249b458841a9823e1bcc38688730fe603d40078117077e060c0ae9095107e044402883270202)) (q (ReplayFast.packedGroup 6 0x15c9238289224e44da144c5f51d1a3af47528eb30c0a108c3d68f74842f0efc19f905d00ae491c84e84230af23f82080c1130236002c19a81ab01f6003c1c0837f0dd6092c5c389a902020fa495a87870aba085c2a08578842f0ce47468e031cce343c74041018202003c4d4855d03ef00bc6e68bed16b20b6c5044101801e153c2bc802f096a2eca07dc0fb001609141df833f20ba015c1bc40fb8512002c19a833903560e041a2871906820dfc375824b047203ec080860927c1040638c85d70e021b941f484eb0bea18142a085490b721c9c66c84b10202085c1a681f70aba269493e895e8203394c3e5810122290d362ad8216868b44a45c3428980160cd41a086eb051218143cb87b885131c642eb87010dca150433c40fb8226046c2eb87190dd6365c70780fb0689085e7528ebd1d1a0ab40dc821726b238fc25884b30c0104060808ded051237321a0c00b049e002c1c081ab06fe092c12282390dd6228c4b3857d00121cfc37583e926220efc7ac879f001e4ad47528ebd1d1a380c1428e3f097612f4300433d9b720e4419dc02b0889002e1df800a8053177c0144337a57a0c1218dd0c508ad047e1e6802c822f175c861900b0ca9011e26b84c480531dec1ed80810861002e33d8029149619ec0149409001618bc85c86310af1002e0148631035619ec37580291836003c84192b507d2502439c8663101e413c283936300161e1ca0a849b1fc63372014c67b0dd6047c014871d1b2e0c643cc8fab282a3c3c0238633022e1c1c8638877063620dc0bc833a863700a46cb94150cf6100c02341178052011c6cb84472829011e08f802906321e640f7867b04023c3c37580471c1618d439a93551769011e014867b0dd6011c39a8cf0808f00a43cc8201023e18d2014c029282a008c46e402983560c6c00780290c664ad41f4811f0c1d00a608f867b06a6420c0148523113a3e0c2c3402986a619ec01481170ae20552014c67b06a6420c31581ab07d2047c0148341067a06240ec83071fc614f43c6896f12fa27dc4bf402983560fa433d835321061cd4023811f0c5600a40818cbf03b20d343c386eb1f0610949a787130b6900a633d835321061cd402380290056047c18d81ab066e22e43d988491e8e0edc06184568a7b151c9e08afb1f322b821a9c11f06361a340d5800f07d21e4218dc67b0e320c6c32e91be808f011c59c9410869b151c57084330aa90c6e18d811f0cf60d341a987070e321bac43b90c710c90d3633d834d06a741bca0a434d8cf6100c18d8cbf03fe0cf408980250e3208043c2431b823e1b8432b9415003e0c6c08f86e10cae505400f867b069a40d41bc434d823e1b8432b941506a60d321bdd2bb04a10d3633d811f0dc2195ca0a84030c690c6e0fc8378823f06ac18d8621069a0c643cc8f0f1e2e07bc08f800f1c16181a08fc34d1b2e505488881ab063619ec310834d0f320c647878f170c323eac6cb9415117a0dec0ec866d080615e429e8497008e2ce408f453d934a265c48d895f0ac214f2303c623048e15e424b898289832ce42de4403887219742518e7e86f70c6c83a834d06323c5c3cc81d90c3218840d58623048e15e41bd8497231e26621a6c1ab07d20d3478b831b197e0904123822f0c42188c4b1857908050d3633d81ab0c422e9c1a6941520de003c482434d8636188c31081ab07d213048488341048e08bc303800f12c615e48d2834c8c0f007c012837889830c6c0d586210c460fa44b185790982444400787b08983188418d86230af2258c0d583e90c0e4694260800f1f4a4ad449f80470f89130630386230c420c6c0d583e90af2258c8d28337003e009436b86dd0dc60de4260849712810c6e375831b0e3a365c18c87991f5650540ff81130a3d0c6e18d833d022632fc0ff81ef0c3219ec84181ab0c46091c31c8025100118e61f486eb0c721e1400792b50f0d0c6e33d86e306364bac43d8cc686370c6c30281ab0cf6420c888800f17890c6e18d941511bb0064400c07d25ad19ee4008d970632505478783310cf6444245ec1710a4612a42c648b58186474a201c497080519ee400867b0c5e0c6478783311f56365c0d586eb0c42191445a83a922da05e426e90a91ef522d660482d123a519ee40083191e1e06ac37588a30d4a19ea451c73f1ef520064518801116a06ac3179111116f003c5ee4801916a444440088b703560fa476488bb8fca2f5a45cc1f91dc922de0d587de900318640d588b52222003c1f486210c464c4495a841b089a2da42b98bcb08663b722aacafb1ca6155440048b583560fa444e800b1f1e505420d8865116a198c7ac86ab097d22d60d5800f0d1a18845ee48a39f1e5052450c20104392276041887b88465052432c65d25da3334428d415103317741e6cae3079920462c684e9281920062a393c115f614642e091b70a691f7e5868b51078a2b22322c0b5016e1a521edc68d0ef6192432280bb07b511162ee84448ac30b6c2b047d5a59216da3e5c55b25690b2e32e8c8d0596193a307c68d0c1d1f166fc8ec68f7f140432e84c68f6702fc05983b68f634ad476347ad9dbe3acc31d8ee28f3f1c644504791a56a183e70f8ec88c03180470144c18dd6011c7f180e3016a0a721bcc319248e2b8c1bc439188a60e446dc80c303a9111632c8f1f0c9d100e8b791a5125d) (q (ReplayFast.packedGroup 6 0x7bc08f823d0cc60d747c79415175220d4250858d0b0e41040bc92c309850d7633183bf26ae0c5c1b38a05045e40e211ecbff16ce08f49318bf71e52211c3e98eeb142d08f658a8be314122fa416d823c84c309849b5435b888217ca1a9c2210446076a172ceed06f50a6e2be89671b9108162b185b680af015c340800a8403357c0bc881680af015c100829a828b38ac71a8dc51c6238a48918e3e80af081430e8057040a002c0a282e50e0a198c18b81ab0e72141c65f8a05271a1d7c1ad42e58016051438282050cc60c5c02b87090dd60da47bf83bf022632fc7c788050c620d4c7ac86b505c90d4e12386a285cb432469f4145840a1c240a2854f217218c45b44145840a1c246c483530af242e40a2800b00ae0c5c65f81d9179a25c417243538c6208120a2c205028a015c6cb86eb252a5054352911084c308bc1a9411f84c2047a1a9c31722a50d363e0865086834fa41d4411f8ef6047a0e0c1c127690cd601684a90d2d09866aa92e10cad0816005831700ae08a40058057040a362450d8335062e1bac65f81ef068209842ad8891282a111c5b84261801608146c4831700ae32fc0ec8260868336ac21385e0866b0814005831700ae1bac38c81451b2e1e640f781ff1b12286c1ee85dd2829051602b81448537002c18b8057197d0a5e2478250840b002c18b8057040a08a61128a62840b002c18b8057197e07bc0ec8f7f0236044c1df81ab0dd608146cb93f3045200bc7058bb484531c2438e877b117a191c4b8870b10e621e43ad822917622cf44f891ff222108a641f85eb085a1e7c251865d0e7e12fc27d8e14840b002c18b8057197e07641148145040a2ed2114c00b062e015c65f8229052e0a6c7b38be4853721cc4298be517de2c5c5058c7717d50a5e005831700ae32fc0f78f7f0236044c14d86d50da64bac14b429b862e06ac37591331aaa0d72114c1d9053608a4172c70b1dfe21cc41f8f2917e50a6e0f781d91efe046c08983170dd60a6c3768971207e44ca14dc70b10e620fc2f385bf0cae0a5e1e693f2840b0814114c6bb081108163858eff10e620fc7948bb683f313a470a41c18dbe4baa0a2c3bf1f1e214207dd095040a3bba02bc367001706ac0fc814500ae03ec005838103824ad20fcc00b028a03ec0d583e900ae198c14d8a048383003c38c8659140903ee0d5800b070222dc0e0805705ea07e404e80fa8383015c31881c0840b094c0ae87468383015c0a281478c3a196419e414580160e040a283530356003c6cb8204828b015c7fe81ab0762015c18c814503821a1c10b82750c96015c32c83b11b2e06ac28184bf087e10e41a68146828b07040d583b10632015c34382170c961bac32c8145252a1aac53e84be8383365c888834d1b1a4a9c89641458c3a015e0058381035608a40078bff0356002c1c08229001e070495a8057052e387c5928bfd066a2b7c5fb83110b9219a431f824b028907061728d97035608a4007800b07020a5c70f8bf70382285c102c205178907060078bfd24c2218c5e28815038247045d142e58356002c114800f07022d9a14bc61900ad08a602b862d0c3222842e8865b02ed07a686084a51c29015e0d5800b070208a40078bff0356002c1c08229001e0a5c95a83e90682387c346805708b60cac19a828103f23a3c5b3824b0472093c75f8ea71c0a0b7401a81e900c90a5e0d5800b0702015c114829705ca09a40fc8d8d1b2e003c1029251067e2ea2172c1f9063206ac90682e50b250a5e19382968453015c005838106fe08a45e28bdd094a1404124422986fe197c1de81f904520d040d585d30e1a21cc43c887110fa20fc3f9875b10120e9c1ed83b70722478456880f9085a43aa1dbcb5b076e170477e90ea87b72c8c5b291e115b90e4658b8391216d0e9e5af8b1d23c22b521c8c42d01f10dfe00583810452015c0d5837f256a24145928a1717fe2d9c56f927d05b613ac5e290df04a63cf43a382c1087e05bc3bd437f84520d0402b81ab0ba61c34439887110fa20fc3f9880906fe0e441ed83a70a8e42dc32e84a5085a39fc3ef43db884228545918b65249a2b721d3c3a70b8242dc29486c5076e0fdc16d89c9187627521dbcaef06222a521d3cb5b2462282a1c8cb5f141a2fd49e0923086ff08a41a085d30e1a21cc5da8bbb0b8242dc2948b0318762af21a6c3190762365c00581ab0672046c08992510ef60d32114c6eb0356002c1c0805704520c641d88d9700ae06ac00583810dd60ce408d81130ef60d34928837988061cfc6784353863206ac0fc826d22860b94906434d9c1e09d410f8216868b014c02587be8683188c02b433f813a10e47344335801e285c5928bff16ce2b7c93193b2852f003c5f8428997220312114c3bf1b2e36340f781ff19e2051c201873e842f0e9c1f783a703423cca0fbc9771051015e005838100ae18d20bbcdb914fa193a080c0c30451015e005824f00ad03ee1de817680af015c0fc92550015015e02b83bf00160dfc1c081ab0496091407d833f077e417492e928481f71bac19a811b02263844012841f083a3e0428f82970bfe15e44b1800f01f60fa457192b50f5a499c50740fb801e0c9c0fb899680af002c9e583bf0682040482e81ab01f6003c005837f07021bac12582450472363419f83e926224ad437186dd0dae4f2410b89a90aba) (ReplayFast.packedGroup 6 0x4c542198a068043197463c866d0d163994049806b00411216074811b0b7a1ca41d086ed001e19742db93650392002c28785ad0346060c081848510321142242c7d5060e121208dc6ed001e03a40e4800b043e1c4443c875b0ace046c1b0c4eb0d3a19b48888c26823703a42b381c90dda003c1d0865d02361ca41da85bb10324d94228411b86c218e4376800b0bc6003c28785d70cba31e42168443200a206488884a303b2130c04993150d1605a468e811b03050d8607485670dda003c32e836088ff1bb41f4800f1fa23ad41299115215a0a3416d8a368743178c3848635039303a4376800f0a020e84665872920de18e40e4823d8cba12942cc859b0986024c062912b0dbe1dec0b78d668393188c0e4421f93ea42b452c41c981d20e8439486390dda003c83787250a02332c2b78403194a167c2ce847f005a09c44248185043e07242a587ef047909c63bd863f1812147a10fc6ed001e03a42808ccb07421ca431c906f001615bc2018ca508fe1dec016859d0b3e143c04980c5043e09c40eb93790a170c1c08184859ec2297223fc10f231907e60fc864e81d3002c0744447894600b2074c0e90dda121404e8709001e142c25290ab0492111c23f85d88a17121432a850a8bb30e3438c857d1b061cfc78440e98f0e03a4223c6ed0e12003c32a870d0a161764252903f2182385c668903d211205bc8de9213088e42fa3c6d0fd0482205a285c70d0a162ac22ecc8731eba29348e38aa281d31e1c91d806f0c461bb428786ff0cf221cc7ae878d001e129481e816f20aa400c91d80e903d207642ec877a8f1b293455191e913c51e1e09886ed001e1c64384873f090a0a0404e8f090f0a46ec62c88250ebe30823c2cd8318c6093c4128c3287270ed46b586df0725176608a85d88ebf052c7a147018c721b1431f46ff93de42b452e46ed801608421eecc8907b9116604e866b01ce1cf422c825d0c351b5e04e865d233a0eec42d46c582da043c0c146b58776062481d810f1ca91aae32e849f09ba12fa351ce172182028234bcfad081d1a1625b940a83d319740f4468181b6034c6fd467b81ee4b62205c0d9081519e638686558de62b22108c211013a40ec32a8ceb05e2428a32ac211013a19ac32a4673a3924b648ea4657803a3b0232ac3bb05e24674057838510b5084610884848c8f1b448d3463fa2223f4413a802c8c73045492e460f809a216a304c251090e131425f848d1fc5181e3848911215a18062af892487271c642528aff26ce05c4a1083928bef19742528aff0b261a2c70a4593894a05ac2c542118422164604e866b0776509442d919c8423178c108854f0ab2145e28083db8ab644a2108c3db04221c44439887110ce272437983092296145a108c3db005e461c539870b10e2084451243db8b221cf432e8f070b261c4443988670bee18041ed89f88bef1c4443988670fe63d7439e865d1e8a181c2fb86008c0f1cf432e8f07077635344e68561078618022c9c73d0cba3c1c7a28591230e1c2c43c875b0b2618042fb83db14b91806301824b25ed17de0d283f105920b447e845938e7a19747838f450b220eec97890151a9a13ac27d8a591fd21a7416a866d25ee3f443278fd720fd16468d485070cc6415c17f914725ee320c04982268ad30eec1c284148ac3043472e93088a7b05c46a4927522d112162428a688a3f14f4810434d869a03149cd91c908a507be0f681ee837f1cec1dc851e823f1bcc38688710fda21cc3f9910d078a0d24777811f1a661d640df813301ae1f1c2aac7a91c1914f613a91d88a1f1bcc2879186822319b4088451f8cd6129490c86cd0d96161c2c68aff03461a1c3e084fd1ab5145e8568a108a1f42b44e444d78a0e198c2528f3d0c6238821d1c09b087e42aa174c4a505d233e436f83a2896b0c7c68d8f5b2285126e52090ad13b50d3632c80bf05920d32242d0ad1405120e4749373215a4f8a1e8c3730ad10d1e9cf86728047008c1e842b9868e0ae2222c71920f9072e00581ca886312149d24425857a3f2212dc0d904b5108620c8fb6883f415c4ee437d8e4e0df21eed08525e50e8e1d183dba6024d9a15cc2b919910f364338872877b26ac4d689b1135e0c442e0855322010a2682b93a105110ede32f826d1a424cb4345853a87630ac481740e99e522f42036c50f00da03a21d3c3bb26c50e46369835f0c810e0672293fa84430884707437f889a00b21bdcf850f7a09f40e9936e86f30f6495c436b94da4f0a1b3c36d02a10d762a7896706de05621a0c5d30e1a21cc5129073150d0c6617885f685670acc4354317890615ca130c5630ab108f638c92d283ff149c13b41ef84d6304a0e8c8350b21047e379831103a1015e36f864e8017015c28b800a8237052c2fc405780ae0e041df800b062e1bfc945836a8227110c976405780ae1bac089871d1b2e0ec418c800b0d024fe49ab81ef03fe046c3238c0b0ef6047a0d5c3830985046e08983b100160d9c7aa86810632365c375811b1496198c94a94150662444425186850d56130c0bc80930681046e08983b100164d5c0ff81ef06ce4fe434083191b2e015c0d586eb1ede302ca0a811b023f0c9c7058bb282371974678877b2222128c1bc873f1c2a13a426e85790b6d044e005836704c20efc02b81ab00161a041b38f7f27f24d5c08d811303b2)))) (q (q (ReplayFast.packedGroup 6 0x1a6435386b1048a091c6c58d59184231646ba82bd00623e420ebc11f00361bb40078249093e128c7f3411f8dda003c00d811f0a0e19e4439883f03ae129438c86a715fe1b7c2df86cb0b1a1ac40be8d3b2155075e005801b023e141c37f41538cba128c9ee4147876a1c0208fc6ed0016047c384800f0036054c1c686310bc6075c39c865d0c3a051c1da92d50d9e1b2c6c18979042e3bb413a81ff003e472488884a3041a1aa481b843104a107fe1da865d045602640ff422b8cba4b541da86cb209e110c28f8f69116a0d320a3c6ed001e006c3188146823f054c00d86ed001e178c08f87390b761434827865d076a4b54362863905ca1b3c365863f01260a5a08fc153003642e42a786ed0016003c287870b10e6143431b85e31032051452e8867139a126c08f89c882d31dec57f415382a6002c30386ed0036003c32e81690c3a08f437687090016054c1c681690afa360c00d800f0bc61e7c352911104560cde2218e1124b90ca67ae87f30ac10a5e96487c084e7444422a423d876a0cf2115c00b0455054e0b486ed001e002c32e85e3047a0ed440c822b088602640a9423d8c72002c2f182b504571bb40078f3d0dfd05a6318801a82a7130c25286fe81d302648cd401b82a6006c07485e302d2145c10fc00b21e207be04e83c11e8619ec0c2416981d21bb4007906f02a60f0400d85e30c723d0c087877b0a2e05a20ebc90d215a24820a9c153001603a42f1801b09061bb40078d9b14b507260658c6882a703a400d85e30a2e006c2f183db0036153c840824501d2006c2a785bd0e5218e4376800f08063e3c0378153005a1dec840800b0c4608e4376800f0cba03a400d854f0b6e16f40fc850f0e523e3c31c823d0e4a1c6499a8d17231a142c0eb4153821e054a010c26b263d006e010801b001603a4376800f0e1241bc0e4838d013a0f047a1818510b639f407b811d1d1237f46878e628393008400d809d07820a0407486ed001e197438c85e3026218e47a1818501ee1dec0b484eb0a0213ec28491290f1a1e1478987110bee21e442487f90316495c71d8e7d18b6209401e846a82d30f0432e90f103de050a010c01b013a0f0400580e90dda003c32e87190e12178c7a1818501ee00841c6885b023a4b6440b90f12156395489b8d7519be327461081371ca5008604e83c10502197438c81310ade46ec3af82e5226e31644128c2080231a2c008401b8dda1c240058021071a006c6c1800f01d207242f191290456197438c8273076a143c38788790eb60a5c789816926ce087a14bc6ed001e0084384800b071a07242f19129003609cc1da82e5052e398a172c65d0986131c9ae8188852f1bb4384800b00420e3400d8e7d0bc60724894850f1fc6405c6fe842d1a1e4012139c5e310320fa47638e5308663b342218e110092456a00dc6ed0016178c0e48709001e03a4010822b0af2143c38788790eb6366c10f838d00360a5c0b4c3b50bae197463c84eb0d3a19b43dc8fd1096209cc0c2816907050a5e1da85d70cba31e400581ff012602647f19315052e36f42218183222205a434542978bae002c32e84bf094645147ea874f04ea013200dc6ed00160724384800f01d2008411585790a1e1c3c43987cd1b36087c2eb801b0392178c894800b0a1e1c3c43c87f909d609c6219846480371bb4007881901d21c242bc8d9b0cba178c13884c703fe36f422187290302006c30885ba84e31bb400788190e120e3432e8085262a451423f422b8bc618d20ffd391098d072631185e30dda003c32e800b0392129407485011e7a10fc0ff80210986024c2168709071a1c44439883f0bca16fc16093151dda18220ffc20d038e300a0e4c6230dda002c3848021071a0724074800f20de140420185bd0b6e1ca4652859d0b3e07fc115834524b908ae91c827102da37020ffc6ed0e2221f440488730fe620fc1f48ec7222a4f048568f29146e28949268a2a839303a42b185010dda003c32e87190e120724383822b0e521cb41da85bb03f2127c2d680bf0a7607fc441422b8e1203a42b1870703921bb4007906f08060084005865d0e32178c1948725052e0264115851f247222d43728efb04e10a5e30d8189087e4ca2115c70700160e3432e871901324c541728fd104560b3c14b820d0a4e072a172d27700160e34307848f05c90ca607485630a021bb40078403194a16ea177c65d0986193c646809321ed072607486ed001e41bc28084030cba16fc37085df03920ed43888873107e1794216861b097e0264326802d02da3cca0e4c5bf01d2158c0058711081221cc41f85e510fa202429987f30dda2f9c1a0910d14660ef49268b2f1875008607486ed001e178c0e48021094a41bc08d814509f6142417785d70f7217dc2cd868a85df178c1d64145894a1974987411b917a2062010c5e3039244a4376800f01d20e8438888790eb61fe42eb800b0cba1c6410f811b004213ac28491670d3a0cdc33687b91fa212c41b081450e521cb41da85b90a92345c9bc8843021e0ca20a2d1110bae197463c81310c7206240c2810f07ce18fc01687b5038e0bbc2348465049e00dc069806110ae05121b0c0210dda003c00581c9043e1c4443c875b06c1008608d800b0bc6072489486ed001e03a41d0821f0a1e175c32e85bd0b6e1ca431c84850b3e00848888443098e) (ReplayFast.packedGroup 6 0x10ec221454b8e3a46d47b644839e860f0466280f7013a19a40f786730b2e05c4241453b8492333421e85148a271dec1b0427584d209d4193450f82e23312277cf43020604343f08f5d201e200c9a88c2c89c307f498f44d78c5218c4277446584ca0a8a19ad1c3049105d60ba8334889f1ba42a5440f86da3c82205c71b1a810fee1ec836d05e202ba1f0c0d11f650eb637485f30e421b921a0cc790d150b3e34682cf1dda14ea19dc4db27bd0756377918323d5068e1c282fd05d60bfc0d181d50c063c64037919e83ab06940ea8c868347093482b81a2844f311411341a383460e141dd84e50142069420781590e4e45d425f41a3870a068c02f8159040b11e49b641a3849a068a0edcadb04222b3a0d1c3f3070a020c27080a1031606940d1903b096208d409882050676373c0ed8dd51bb637647c482b90f4d076e0ed8f891bca0fec6f0433b9be638046e883fb1bb908161c2808309c202841f981a5034640ec2588235026237ec1208deb1bd2372c6eb840b1bbd076e3d28fc52695075603f80bd19c504a6114862d273e002c31381d505224884287836d273e002c0ea829124421c1400e802b025107560ea86190b99075632d85d106da189c31487fd068218640ed4129805a48b442c411786da002c71383df07c2045c82b82912106119417f80a10b3a113c094863509fe0812094ce270e3211941ff8576822f389c1ef836d0c4e509408b808302520bfc19d865d03a90cee05e808301023302094c0bd010602041d693a703a9045ea128e2707c20f7c39e836d0c4e15fc09483ad03aa045c2de85bb0ace13a42d68c8300d6144c314833b09ad144e63e8695201617e208bc1d509ba031403585130c8a045c2fc41299c4e0f84050857f284a0f7c39e86270cba04a40ea457f9c4e0f8439e83df070616f42dd856709c215fa094c12909d216ea313c36d07b202bc1b686268c0318044c390ad1221189e11a92528c3706947ec46138616184c72e90468c27096485e810c8c23219c97f42098e1a1bbc5c041f5841207d4016430186022f7217cc2f900c1183e1569120869b0d340c445918dda003a2a4c5491e5508360e3800b0419116622c85908c130e4c177c3b50e3619742528d6b26ce508436686df1e260bba303c43d0ba2189c30b86671c2a1aac6ab41118a0e1ce433181110d71167e0f18c948af70eec2bbc73d1a81158e1e1867e8a23155c97244ab8996210209fc13f1921105601b806326fa034473b42a584ce0a921e6c45708aa02dc8b243a186863f8c12682471c763ae43e18e8886d73f8c1a6cda702390c8e26e86948523047c316811f0cce18642b1422985e22c4a08fc36d023e18cc191873d0956494c1e6835925ce4fdc1a692af0c0e11a47bb83df06d60b5427f83a1010a49c497882291906093420a82911769105620a89a8879b0c8c1e6824d08c90f361b6811f0c66144417886071b8e188c4d489710e160f3448e451188ca0c8a255c32306da08d49574323823e11f419144159c3e3872191c11f0c660db41f983430c2615dc6fe8e630b3e39f208fc36d023e1cf420a846507fe0c8c796446586da4aba1e6c999079a24b220ac41506da02bc17f8d9d0c690c8e20a8578823f10541b6857b16d20eec23283e107b2144431a85f50e06089408f84ab1fc6298c191811d031112ae1b68e7d0c1e3a7c6fe860901a20bc495d80a11d5e1324255460f831e398a304c343253514461dd836d1a8d11961b68d9d0a2110561b684650829181e2a78ef90c250e0640883808bb30f0437d459f98da00143be459b895a4b12241c669043a3b021dcc3b9264a02bc1bc83df0905165e33485d503ea17ca1afc70506bd158e99a934f0df212fa2b0c2eb0ec202822a5c7190cb63c12293c4fd0985145e336850b1175128e25084a28a1f206401693f508820872285c5d115fd141621d84412459128e29192a52586161a242c6650782027428386390b2e41b2241c09501890ede3f2898881230c7c68d8d5f07c6120c1db82f30121120e2ee816d0ef642fc04b881681eb428c04e91bd199a071c0c381fb01e911fe31984158aea3d4a1b8c31f07b20ebc1b8437985460a9c0e38378875b1c9c397841486430c841d644658e7a4abc23480a109f61394978434d8e7a0d3221fc3bb00163dac049816f0312216c08e82508743197439e92af08d23d1417580a10706127c17792f0869b4abc77c846905d60d3405040298cba119401483a0813310fc04c90aa88d720641dd8099066e42aa234c3bb07c2103a232c65d03d200a66b3816f0051100e20190ea8887128c6664229864608a2201c403108910c640c8144883b0eec31c411385e20894382835f068240a408991bc881327840f18a488807203429a43e78f2e404426243db8bba3c721dec41d066d008e011802c875b07b486c43a19a9a2bfc1608d6724de068c87b43618cba353425281f8869b4e842cc851d25e213fc2bc43458e1229142258a60852329744fc81e30522213c3e786bb19e90d061908ca0867b1acc26141d18e360742172c26b07b90a5e2828442847b1b743678f0884571c649744217813610fc73441138c6a07ec1bf4025849a091c8de40198032009408941ff87be03120ebc66b03da4c6c85390be823f0c8442c401b823e02741e0828100361bb4007871905ea46f487e83e903ae)) (q (ReplayFast.packedGroup 6 0x72a0dec36d044a0d7c20e837e830f044c37680510c322f320b4c61900a32eac028873b0776198c9b181130e3635bc116802905021c2495186310c0215f46c1836d030d01465d5905500520a040238113037a05a4005805103a228b48568b0483a3044c01481d114c242b45e641d180521bbc386887310a641340148bc723f629ca0dfc5870dbe0db4005858719a21b54371829121f2107496e883480a306f40e8800b175641540148281008e044c384865d094a01440df877b03d22bfc1b081f91c2a0a4431a8f070b161374854806f02f20d9a0dec11303ca1bcc5d585170052002c53481bd0e1a402443c875b04220a0c34f8bda84232f6c5eb8ff117a106f60f28bab001629a418481130de60d0c33380290502011c38484a50ba2142c0f482c10c0e07e470a82cf0ae62da4129858b03ea06f43868f6102ba05e443991a526f21fcc1278d0b1ba6251a0f2c1e5042208a60058a1c84232eac0148281008e044c094800b14ca298451685cb14e507965d5851702261c2419581e502521a341b682110c5a091c0ec835d23ae3b6c08183670af908465d580290502011c094836d0d1a145c82a862d1d162f5c1148eb104fa00741084229975600a4140804702261c241418ebb04b21a8c57885731db50846374827d15c63e1495f85d5258e4c8414841e59756145c33380290502011c0898a7f158a08440f28029158609647f88ad4842329fc1dd80290b7e17443098ac283cb12942e981e9058207e42c58aa304a605747a441d182261bb45e64169975600a414080470cda22ec02881bf02d1061e08982111799044e0058a6902262f745d5871b0dd20eec39b877e82272f340898186837f0264235418797560eec38d8f0317b9057e14590510f9d044e01481e317560a0408980470cba2c2c8468bd482274cec089802903c6057c3f387e3208a17ac2198bcf0c3e2dda0b7c029050207920afc02905020cc412a8b0c822700a4331828106622f5c1c3802903c63ca441e900f02262c24185825922a20e5416a856282271c9c1c38f770052078c794883f10c2211c3f5883d0fb60cac5d583bb0cde31dc852869f09220b5433f8569121e47a453f847f07be3352014c00b02de044c5d48029140608a45d2809d0cd629749a090b48227044c0c38029140641540af86cd0e4a0db404e866b077611a40df82e725f6430424e853b0bd906fe1bc840c82bf00a4501866b07764d8c82a81130e76057c06180b70182127419a8249199a3c6412e415f8052280c335809d030e1c6c0df811302bd06fe1b78365080e17620afd0550cd60eec66283b902d64bea089c1870052478c38d8a03013a19ac11483bb094a0144855824920aa06fc11e84dd053a098c1608e1502be09ac02a81d1106a025c1c0843906da044c36b429d8e4a103a0afc66b037e12948958249013a46f4391903b02be17da131c6e10da6177c3248fa9263d08f604e90ab00a2129438d866b15fe443c32986df0dc21b2c36982671ace14ec7d4829c830f00a4501822902de2f343768bdc82df280c014933b239e188431784df0d1a0c6207ac18704a6472a014c0291406098c11e801b169e2b1c0b780f4847b00a45ee8a03047a0f042878baa847b08f4586427f801628b211ec0291406098c13f88731eba0a8411e82bf801629a2150c3010a5e14b45c98369021a42dc1a2427f8e2247ac9098bd108962e4a131c021179908f6357907a83db04343f0900f06160f0498f825307320574662416fa3422ea207acb0b01ea002c53340f5878a13ba04bc835244a00b2014c029140501460b785251acd011e1c9833080532eac31790550c4200a41e0871b0dce0084335809d008e025c8718249093a03d462b90a3237a46846a281ed217e01442f0816f0b56061c37e8ff481eb0f0407a4097a0aa0f0404b80f582d6331204bc4f92386315c85191bd04c6025c2cd843902de42fa04bd1bd03f620d401083c10e361b9c66680f5094210ac85f816f1fea1bf42f64047813a19ac82a802907821b9c04b823d21ea4b0c644825d008e128c85f918a84bb0274335802107821c6c256917f0b0e1b543718ff70cae313211ec021078208ce87883bd0491025e010905500521c6c3738e170a3a430437e8c57214646f48d0902727fe07ec05a851521e245ac0a140298c5618840148233012e07ec0f683dc812f197c1e082a70542025c1724233a0aa0bcc11986df094a45e42fb84dd049108ce2c392a1094e315a014c65f0782027425290ab03f21b7c01483a30bba0cda0fec55121cd07d624f82331aad0566153824d0496022a010c6690dd20f0404e80211e123c2c11e86470db209740fe83ac80431384221871f1e860f0466280f7004201fc04e86e902b207d421d8e1b199a431c1d291b51f8d05663148f430782331407b802100fe46f413f92590c82100421d824d005a09a40ac427fa37a0afc1e08cc500fe3d0c07b84430e3e008404e866905021ba40b8816b04fe4ffc2cb851d0b0a10f412681ab0496002c3158483062e2da4098920088870f04662807f0daa13840fe91bd057e110c0b5853b093a315a29dc24902be161a221c62909c20f04662807f1e8603dc369919503fa100421d802d04d246f4126802102b3212405980c1236a002c12582490a76120c2d981588043110c2e89195273e07d4010802c8887) (q (ReplayFast.packedGroup 6 0x48b47b9402980aa37c472d8e75003a0014797876920b5001673a818f0a6e000c00e80c720be20cc7f28343000a39ac7e683f30051015673a8e9700ce37c407180af00aa01b62a18e9e80ab019c6f880e31d2a0fd4157819100aa38b400e81bd00ea0fac46b88d100da222a033c19100aa38b400e80310a863a7c0a787690f5236da02ac0e91d3a037406f8df11d2a39d41fa81910a86019c74f4029828241ac0a7400381d23a740508e2d00063a6401484cb00a900a60148e9f01f637c473a80e91d3a00740638187186a053a0c3c005030e14dc73a80fb1be200a474f801d018e396c0c78520830f000c74c80ab816e106c2388450800700a474f80fb1be202847168e75028203a474e80df1d2a000c00e84150ed21db43d487d726b612ac7518e9b0846061c05581b307e60fd474b8a5722a6181465240a1814239d20dfc4cb1d35028607d8df1006200a474f801d029e1d947fd80a081f7037471680e91d3a03ec74c80291d3e39d400e80c7019e1dd43bc87a90fae13c40559337037b04e472d40fb800602dc6918d25083611cc2a4845080ab12cc74d4029800602dc6918d250a8611e41c78f8280073a8400180e91d3a133400e8187103e20748098ffb00523a5406f80e31c5a37c46569030805300740748e9d1a46349415882ab1d463a4c07d8e2d07aa3a0c0e380cf1d3201548158df1037a00a473a41bd816e02c420d8473005a114c798860d1fe903ee06e8df11d4603a474e81c502423a62001c0e91d3a3a8426680fb1c5a03740c38df11cea03a474e801d018e32b40014187803a03a474e80c709e1000e02c881f1036404c095800300c503ee0748e9d1d42133400e80c700ea396c02d819d1e29033602d8e5a803b03a474e801d1d3e118c6f880e31d2a117474c81c51d460ac42678e7501ba38b403a869b018e396c02d818f0ead007622d80e91d3a02dc06681c505ee181474c8543003a36e472d8ea101c6037474d8e2f00b63a547168e7501f61dbc405812b27da0aac31b82ed1d2503360748e9d018e02dc6918d251d46133c0c38ea1037a3a6464f841b19c217d42a085371cb6016c0ce81bf1be2033474a80df1c5a39d4656807503a2392c02981cb1d2e0af41f041d19f5e4c0a0e5c0b3016a02c491c922d07e1033602d8ea11d4603a474e80c7016602d405882d50d360334716804f247248b473a83f1015e3a5c8ee8424819b03a474e8ea30d360ac4750819d00b6133c0638075219610943e88e970cfa18dc1cf80cd1d2506fe0748e9d099e031c07180dd1d2a38b4158807520f203ea0dec0e91d3a133c063845f1be2038c06e8e951c5a1a6c2b280fa830f03a474e84cf08b6031c8ba936d1d323a6c22f807b1be2038c06e8e751d2a38b472d80fb0562016c0c7907882df063c72d41698d323c6a07dc3d5048e3a0a074c0e101ca38b46f880fb01d1047e2308113838a3a6207dc0e5195903a664887651ff603946f880e11c5a00c4050c0c7011100a68928e4a803b37c474e845f193e3a62008c2bf01f600741a180110142003c014816f17a500a6074811f022603ec01480a1003a0d0c008800f223e1fd418191e902d22f22074c11f003a044c1888011014200a4074927f168d05be3178bd482d318bc5e5411f8c5203ec00e834300220284007862b17b1044e07d802905020284198801d068600440078b091616044c3128b0482270074014828101420cc457e80fb1612198c1a18011001e2c2c6d783bf145a0c2493f816e81f700a414080a1066203ec13f802900220a04050833101f600741a1800f161618ac00e830900520a04050833101f605bc93f8b0481f700a4050801d01f60b6c86f825917ad03ee0088b50814300a414080a1008e2eaa050c01d002200a40508bab02262d445e680fb0a161fdc336875b24c218a45ed4113975602840088b050c52186408f40a1975600740088029161a2d4407d87f5060647a415f405185b60f143f880fa803b00741148029022600740288ac505b62ac40088169158e003c00d84a5157e355c30c866d223202820b4c1690c4202820b4c01d156200a4140804714fe0c2c9c7862b157d044e00e80111519028600e8ac080a300743148abf003618bc563401d81422f6c5d5905500520a0402380510cba046c2528113044a175c30c82c1059600740e981690126130c14b90aa82d3434c34485d70e0619741a085f7034a0d8a089cbab022601420adc4a50cba2bfc1b081f91c2a1b342c584dd1f3e1e7a08fc4a50cba1ba42e8862b03f2385439f858b03ea05f43cf411380520a04023800b00222d445868a6917a20b6c185938f179a174428b862b03d22f744b88e6480a300a41408bab008e00445a88bd7161a014442f8bd080a31884005861900a103a60088b4a814318bc314800b00a300a45ee8bcd215a29a2008c0510c3a05a4028818702260d0c5d590550bea00a414080470e12002c1b6822501d22e4c08f813127de188c2b98e9f1cfa028405b849d002213940df858b06f6091c120815b259502862d580a11db23ae40c982ad01ae06bc7dc821a81d3061c5d590551c2e430435181bd0e4a03a20dec36d07763ddc0ff840c81d301440c386231756415435190c10a3a385c112836d001605a4381811300520a04384871b0bb606f4300857d087e3a7c062851507420f7c128867f01d2) (ReplayFast.packedGroup 6 0x13e089804b807600a401c8e2d003e3a7406c80891d3613440c9807b003a392c001804b1be23f8c027845d1d3e09341238e5b1d2a016c07683b11d460bdc29b80630ad63ec43c982a90fae05a4162404f81b213c401ecc17104100ee0148e9d01123a6c00e8e4b000600ec74c804b1be211ec02f403b805200e4716803b1d3900a601e8475009e00f40448e9b00523a6420c801d1c96007c26880671c5a022474d84d10002348c692805500c64ea43c540678832449494c849280ab136425d817d226e1cc428a87330ae5013e0448e9b00523a6420c801f003a392c73580ef0f420a4c65e403d80ce00a672d802900aa024a014c537268d007e0448e9b003a392c0278e9f007a132c2698e9d1d46007c0368df10066053c3b18fcb015e3a64236841b1cb600a4981406d809e022474d803d09963a7400e80cb00cf01fc74c405f8a623a7a00fce9f003a000422d811f1be2451400f80c8807b0234751804f1d3e00f408f8df108b6021c17b8e2d0a6e015472d403d809e3a7c00e8e4b007a37c401980d1029e1da43d4805e807b00f474b806d019a02ac1578066815700f474b819101123a6c03d80031f650236055808c819705541e740c982aa01c2055c0af1d32013c74f80c9019602ac6f840cb88c6032a064c03d1d2e0af40c8804f1d3e022474d807b003a392c0648df100b200cc0688f79029d03260578e99009e007406440cb89723a72064c4730be102be027807f80fe3a7a043c45b009e00749bc8fe280db035c033403d809e3a7c00e8e4b00da3a8401e80871be2069400084db1fb23a4c0448247049a3a0c74a80af1d461a9c1688693275e3122057c1bb01123a6c00e8e4b0c761ddc049c4b91c59021e75081a5000200f426d8fd91d26013c74f80891d3601ec00e8e4b00060344043811f1d464d1c15b8537250e396a043c0d1003a392c0198ea1034a000401e84db1fb23a4c0278e9f029e1d947fd84b91c5a021c5a0828704823a5201ec04f1d3e022474d801d1c96000c74e803901b238b40498df10066012c231814f1d321db43eb803c812700e4716804f1d3a036475080ab000201f46418ea3034a022474d84e5012603147ec82a905863a4c74a935b0d36208c21087d11d3219f420d847318e102ae00e845b0be1013e0278ea0812702240008c45034a3f6484f404f88f200040498543009e3e1c31080a18a8615ca049c4e50b5e11d428a861d1f0d02260468e7501123a840c984b101263a72044c2050111024e73a80d9000606bc0498e990112000c3d387a3202602849be8df108f61e5a050c0891f96150c0318ea0812712cc046c0391c59022674f80391c5a12cc74c807f803a14c4725406d8a623a62033c24d1d2900e600e8e4b000639d472d818f0071018e00e8e4b000614dc9cb8e5a80ab00747259303270a1e2a027c055083611c437c845109ca013c1f387270b75013e20d804f2205017e001808d1cb5015674c801d0a66392a025d37d0ece12aa024c501002100ee001845b08e637c406a8066803b000c01d8e9900923a7400e8e2d1cea05e4735818d002203640d787a720264df46f887ab0fae1e947e2817f1a463494407804b1d3e16dc7f0845d09e2133c7518c451de63a5c3ee8e928097000c01d8e9900923a7400e8e2d1cea05e4735818d01b206bc3d3901326fa37c40008162809300ec74c801d1c5a39d40bc8e6b031a05fc00880031a4634940248df1006e03440d787a72026018c23087811d3d012600e8e2d02f239ac0bf801109163a7c72d80f11a46349425884bb1d363c4c750853909a2066201dc01d1c5a12e400e8e2d00960044000841b007637c402a84730b6e4adc30c82b4807b12cc0df84f0807700747168e7502f239ac0c680031d3a03640d787a91862012200ec011010a00f474c801d1be239d40368e6b00fe03dc0448e9d00be116c01d84630e4e106c74f8e1104164b642b39010811301b4735817b1cea00746f8803d1d3200446918d2501123a7c25b9136811300c40648d231a4a12dc0448f130eea3a843d4931680db39d400e8df1006203240018c611fe500ee2de91750b75007600e8011007a3a640008055010a16f4394818508e600ea00ec03d1d3201b400080551d3e000c2408e5b1cea38343d38fd3083600ec014801c807b00f4036c0cb1ce900f672d803d000601b2046ce0d1ce901b673a8c611c19019e25994271d35017e06c80030062325a02ac14b090d01263b480d100061dc4741403b80a60ad420d866702f2186465b40298a6e14e422884e51d4100767f28e6a8007000c73a400593162f62001ce5b026204cc72580031be20114000813919523a7a001c05f1959000601480031d4239d40748e9d099a0074063807509e2207440d88211ff61ea48d68089000200ec018812b1d0637c411f8e9505ae0232001c0031d3203a474e80051be232b464d8029812638b2002c0031d3239d40b7801d01d23a7406380e301ba3a5471680cf0eea1de43d487d726b63a8c1138e9707ea06c2001c0ab01d23a740018e99005201246f8937d0ec61da47e587a90a863a7c72d80051d2e066c6db8e74809300a40018e99018e03747168e751cb601242aa8774809303a40678e9c805339d42a181bd1d3d000e0748e9d0006133c0e28ea2800701b402a80031be204ec0144003800602c4024841b2472))))) (q (q (q (ReplayFast.packedGroup 6 0x5e47364089801623dc0a7808911ee21cc0aa8169875e1c740b1c577002105563f9917b025223220a7c02700f23fc4097c61911f5048e0058898804f240c00886e70e6a009c81a8f09019701ec03a80790e3a1c6c7ef809d18a6032c62f40278e6a01ec03a8079004e3f7c1218c531a9612c485085ba804f05540058735244622c4013873502d23504091802702d21cd437388f726aa3fbc0a74123804e05a439a86e7024604bc9aa88f68247009c0b491bf0e6a048c0a7c163029d048e39a933f1e4a163c454816f22f61fd43fb88130b2a01e403a8663024623ec0ba81fd11aa34bc471417580ea01e44698d2f170905be03d8075117e23042a884af097639020b4c07500f20ed40b48fef115205bc45f831b0c2a231c219928e82df3c942c7807500f245ec3fa87f7102616548b9816f11aa236446981fd0c2a23ea0b7c07500f245ec3fb85951a5e01d403c917b0fee16548b9862f0c5623d2013c571004e05a61da88b1029e04240a488ce829f01d403c888d110e22248bd87f70b2a45cc697888f0c522252013c5710e6a1b9c458802702c6221c6a0879f029d058e0848149113635040b1414f829e058e03a807902120a3c0a488c6804f15c439a86e71a821e7c9aa802711c90556008873d12061b9c08f856d0ae2039c0aa83bb009605a444c88870212052444d935502c505a603d8079206a05a438e871b1fbe1e243c780cba39a032a0b4c6e71e11055608f856d01ce22c408f85710ada039c140873d02d20eec0258155237e19746a0814f9126053c4474169850201d403c8109051e04240a48163823e15b407385710776012c0aa91bf0af6231c472865d004d055603c8fdf04861e220a7c07500f234a20a4cd6322f5050633186c88103020404180bb017a4eb2038c07101ba061209dc083088d047e1c3811e82734194875410187863544008402b88aa115c0158100823f3be40084113801629da07ac55b0aa62dbc31681c30a9e00442a9855b16de14042ac800f173a14bc296919701ea286a088d3d3001d03ee0ec843481eb0da452940f1a08a29ca077c3c1045503a6005838c81c70bd408840df86124e3c06ac62b16f903463178b84819b47cc2cf403d8c1200f2065c71b0a95032632f82a4815f175c1ed409f876a1b1204dc1952695024e46f8092812b04c414d408f837217ea046c02127b1010e1c485711df1005654f8b7d002a023c3158095088210ec18f862900422e140218b7301364b7c30c8253011a2e0a04dc3b52491010e010831f1c164c2c96f826f255900565be862916fa2a7c04a809b0b9e18ac5c2825f0d1a17bc04f8015047608e46ff8ecf1d16034c02080650eca1ebc21b84191b723b4a00acb7d0b9e0054057824f00023a2c30793591c7a01f40218390815f37bc7038df50c1e01043db87af086e10646dc8e08802b034c00a8ea91d0a010403287650f5e10dc20c8db91d55005615680ab1d2200dc00a9312815700d492f860e813f2df42e7869f10c621d41048b8681372df433386290be618641208245045e091c12f868d000237fc75d8ecf006e4c4c15680158ec61d947e187af042a005421b40958c56023c008809505de2dca04ad39f0ba20c7c38e86e9012a2dbc38292211e1a4fd4110821d088232c204ac6270c522aec5c285370de21c3443c887d0eb6202446f8b2d13c2144477882db2262498489c84cf057a024a047c62b00222e1c3148021011e18643148b85041221cc43c887d0fe61d6c4048af322f62cb44f08b8105b63bc493091310cee19d41fb809381b20522047c021089e2e1457989e11706186412c808d9fe22e02044c12914e5021e07c8017802e3d0a03fd19d0e7d01b62e8815a80c71bb408b801080bf189c376402380c6008c02f8663094a07043a3898d0ca605d40b986870f8213f4047405f80be198c011871b011226fc2c192950e5a1b3c79940238046017c252849d0cc6021c03f909b011a1cb41cd80930c3a1274252866305da01b2049c62f0c3a1ef4040871b245e027c12590270b464902046c71b0cc6017c2528023010e1cc403f849d0d9e486c1378081259213f433190010825022637590d6810f1c6c1ce85830e621bac4df407f8e3616244df86cd21ad017e33190cf0d9a4162011c6630e360ecc011805f2842018c79d849506260bd403f82a7053e025413290f709fa1ae203fc05f0cc60ecc38d80630e623cec24a83132842008c03f82650532149a03fc2f50d9e0ecc18986630546452404a8c8300db1ae4033c5070021018e39c801080bf008c2c183b31989008e842805f23be42142c386cd0a46018c04d802280c70ecca1086630e36130c19e846509f9017e174800b137d016e33086e921650156005892c809f12ec0c2404b9fc60d3201ec6670e361ba401080471e0a003c18f803ba566441a01cc11714e500a607b92cc803f0f0404e80f5263d00760698f95006a21fa001c7332059000673a80cd003e00a474e80d901123a6c268819300f6000c7d98e5b0052007c74e80d90326000c0278e95007a1a640008ea31f5e0074725804b1d3200ec02a4001855200e4716804b1d3200046918d25057a0adc74b8e93052a12f42028304807b00a400f8e9d01b2022474d84d10326000c01e84f4809f007c0148e9d01b2022474d84d1032601ec1d8804f1d45015698185372451) (ReplayFast.packedGroup 6 0x27845c3800b153e0c7452441bd8022113c59641bb84060d6a0d9c32522bd06c69d8924d05660d220d1c1a30ad1038e0dc80e2835306641034047876a147a01dc04705de00ea0ccc7110332155c38686f10dde188c5cd41998e1a1bbc0d4819917a106a60d881a9002506c638887090896484a0d4c71102ae112c50941998e1a1bbc388941b02ae004a0cac191099e03641eb82d3024505260a4913a8047008c908418780463f6a0bfc02318a105f601181ce8257008c095417b804640720bac023042505be011825a82d3008c7dd4163804643ba0adc0232195055601190d4829f008c3a6414980461d12097c0230e8104a60119076824b008c7f541238046209a080c0230ea103fe011874881c7008c3c140cb8046213203bc0771b0502a61a1801480f702a406581e300f62782065c0cb0c3a002c5238507216e364c52140cb8c3a02a4005820910e610240718b828153002c5248131142604248eb408d8d1a0c8c26e84ad225501e60f19066803f11bc7754013803e2f14009863316e9007e03c801316ea007c3168bb4803f007c85689f8803f007c0108bb4803f023485a81d900262dd437683fb0c462c0c5dd830b0dde47ac7b0887302061fcc00f4089876a46fa009c089178a032c0448bc50c4202245e2800b14ba2eec07f8abd00262d14054837106162c0a07fcbbb00162974184808d015302245e280a920523e645c5408981122f0c07f8b450c52048a044c0ff168a022430c812281132eec044871110fa202443c875b01fe2d14054813111da04044fc80210247004c5da410180460b6c77891311f4644e406c84ed035103fe05480890016297438888731eba214c9518bc301fe04043138b03021a040c0918bb503c63d0c4fc41238042186409489f9177631dc5e041018e2221cc1dd8385001629743768bb502d22c0c080832881ff002c52e82551606189c4948abc8153008c0548bc50016261452e8089021203fc5a28013176a41c43488629004246bc3878f63178627e443c86c10d860c3c0f082db0c321fec3ae9139177610bc11b85fc81ff002c52e8985021202a45e280890e2241ec4398b031eba2eac0058a5d0e7a3dc47a68abc8153002c4c28a5d08b602a45c58519021203fc5a28387023e1884973857517762f0c0918f5d23ee04341848b0306e22af2091c6f5011220c4425853f238204945e08117157903fe00980cb8c562ed2054c62b176a00448418387011902260448bb50ab618ac5e2408988b620b4044855b178a0ddc5d540898112153c08f808d80262d12044c01b1789004e00980890c5e2f12044c00b0026004452e90ad09ae27e203dc2f50119004e0058013178a2f0c52e8023216a076485689f911da1a448de870d05aa21f47f487591cca202427582bd099e0ff406c8191043e04c47d9401380162974319801280f3002c52e401396ea10cc03c81d903c627e433586e707824c7c8de825317561cd481a91bf26aa2f040e680131b6501e63738de31606004439a935480ef14bc63f40758e4a1cb4208898080e7181431a405b90ba0ce460740398206007a013c55b1491008e013802310e61c3437788fb0e22156c31188de8047002c01c81d9004500e601c8f5d004e1c3477a88b08047008c03d88ee8073008c43e880900b601d403c8077007201cc00580a904da0274851824b1c6501ce0ec8073001622c2039c05b00e60ba425287f31eba20fc195832d01fe1b049498ccc807301ec4728039001622aa01cc05b004e00e419580a9096a006a03dc05b00f601d4252809d197246f203bc021004701dc47b87cd00b600e403a8079011200448b98d2f001622ac53b80230a0e18c421840898246227c3f9805b22f6182444d40778fe6009c00580cb00ea00e43e680791a5e18a4480405b80b6009c01c83f3001e23fc67f885510ea1c3438880f50022157c3488157112d016e47f802700b6215443a870d0e2223dc37788fb004e185c2ad88de80b7016c03b88fa80b701ec03c85c90c8500e602d802711b61bb401c8027040e01de30c88f680b7002c01c88db004e22c4388870d0dde23ec8b888cf0a5e052201cc8db10e61fcc01c805b00ee022400587f3025e053c3f981551161053e01391e30dd904be01180fe811321cc0058089015103fe8c088ac81531fcc455917b1185022601388e523ea1bb203bc02711ea017c465917b0225016e03b887310a6016c1d7871d011223f42bb839311d5022603d80790c861724097407780ee002c43987f322f618a453b40778c52232a01cc8db0072009c376887300ee23dc4298079248a04ba03bc0270dda21cc03b88f30016239c3f98027007a03fa03bc07701520222065c89922f6226c01e889e8113022400580ca8113009c37688730fe645ec0a788730fe645ec01386ed0112182446340898d32174430c8088829f239446183af02c5032e01386ed115a174434c861911560226008873d02b500e6013887310a6236c0448cff01960044856800b0071032e43988db01121fcc0a7862710e6032c3f98155a2f6233a065c873011220fc06588b081ff29cc8bd88c88197032c039807700f601d43a18365263a03fc0f981d91e52179c47d85bf02aa39bc0bc8e3681971c6406541558e061bac7fa84290059053e2f1802700ee01d403c805f113645ec44c874306ca4c7407f820d1c66)) (q (ReplayFast.packedGroup 6 0x23e39282570021018606f86e900c2330c81580651fda340462a8033026231ec6ac807d813a016a030c0df02423584374845b08364dd47088c7b05f204d464c4049980e063c606401d8032007411c8d7e803b08e411780df003202549ca860b0dd21b9c31a845b00c23bb46ac8d051a86012400e8d8b0c6e1a32030c6e90dce18d422d80df044635646828cc30eda1f5c03082831a864d6c6c58e13099213c2030ccc30eda1f5c01a80df1ab2018406f8d590d961cac34d8d8b0146139c70940619cb202b4279404d8dd21cac375932b009a131a024c03526261db43eb935a80330044280804901aa037c37487250dce018431a85f5011e30746088019185218143058c39182a4e2400881dd0f6e30041e9807d01c212c461580a518320b2419d85b88033304406f8c1d0dd21cac25c8019180200441ea84fb0a121dcc9bd901b018a4e241668c14811f03540308015011e344c2308d0d039e014c07d408f8dd21b9c03080df0c6a17d430586050092023c05381cf26ea014c29781f318f5029e00a804900c21ba437386350bea1814305808f08c204fc69593891f861d8c0f2408f89b2016406f8d691b7634d406982b1011e07743db901b18c60f4c07084b126ea36a46cf80a509a6353c092818b1fb1018637486e70c6a072c053806101aa037c2fa874f01be08e40638d0119b635c468f8c9909aa4e2c06540c780b2034c0638ccf1a3233ec647819309aa05f40aa81371109031e06384d509a234f46d881dd0962319a063c0d3018e334c645819d02c5031e069819302c634f464982b10195029e024806101aa031c053804901aa037c37486e7016a030c16882c9059a14542d786351a2a35b469c8dbf1aa617d40ee8f7518ca18ec2588dac818f035406f86e706864e6412883730afa16bc6b68cf31a7220ac65740a781be1ba437380a7018e34546b68cf30c6a08e42fa8d3927123f0c3b19369026e32ba063c6e7034a16bc9eb83ee814f037c8ab8d87034a0fba030c0d5181a01842d78c37012a064c37486e70c6a17d406a8c1101be307460a81dd0046300426884b11855018660686e90dce18d42fa8c1101be30742be8573026214dc603818f012a094460a814d271230146f387ba8093029c030848901aa304461280df183a01242fa8c0d0322025460a81dd0046300426480e10962145461585af09a230da04ac239184101860538489030e029c02485f501aa037c0f480610b5e1d3c06f872d0e4a104436386cf04720d8c4c0813103a2025406993690ec61da47e187a9271234e46698d27033e21a204ac0df1aba336c68f816519310186373857d0ae602540a885370472074431e803501be031c07080610ec61d947e58fc31ff607d46ae937f193107d69c483d5189d07a608180df0d8e1b3c305874f06c6074403a41878092035468480df1a02034c3058cfb191e44bc09b8cce814f03543748477002a029c6088d1308c2343420d8e1101f5029e02484770c1618140538186827f037c60e84611ac1029e00a80490bea037c37480a7183a35c468f846121a235847e184b9083638443b18c55027e31ea053c049002a17d4374872b014e0f9c226852f03e638440f48461182a077460041f398ea077400641e99a56077462e40a7802a4dd40538d2b08c23052053c5f503724e1c7e1876303ca30942ae8551014e301a0f2c55d26d1061e06f80490c0a182c2fa8c331ad236546dd8d3501a60abc86881dd1f16318c2588da909a6061c65540498dd21b9c024863483a304c406f814d180a31ec63a8c81222631aa06ac24501a9073e374846d0569035606a81cd986235e20bfc2ad1f3a4c4a06acc21006e072c6c580df1ab21b9c117800108ee00542308d8301aa1e5c2b985791af616bc09884d31b0e337c0c9817e81ab308406f8d591b16150c6c38c9d09aa067406a817e83971ba4373847700e5071e095876281ab035464e41bf826e327207dc52f18e5037e120824b049a32746828c211a1e337a06acc21026e337a068cbeb0cde2fba054cbdf0f2a2f82049c267257a220203dc66b013a128421c84c4802b01ec00a8621170102260058290802b00545ba809300f61c6c97c8010802b02a4049807b002a2bcc0448b7a802b27840058a4906160d0c9c7801481532a7c4f0800b1492037c03d40898e3a0222049c1bf01f601ec068866b13c202a459682db10ce1844401886122620fdc77882bd099e024a054c66b01aa01ec073872f01524c9c53940a98e5e02a403d862101aa199c5be93271536277c8fe8b7e81f7199c5be40d58152039c06a8b7d14922a7c184927f0cd6278206ac62b00f502a6335807b01aa01ec1b880e7015229245c18af3278a2782054c07b0e5e4c9a03dc00b14922e1c03d80a916fa16440cc8873107e2e0c857842d0b86002c85a80fb081102a65c3807b002206fc2f180a9037b1cf41dd840b002502a6054800e80f7002c5248b87037a01ec894819910f21d6c5be8b8510e63d7441f90ad216a076404389e083833f8c97a818882371e5c7a885d71f7901ee0de8b7d170e006c5c381bd0022046c5be807b12da12144f0411b833221cc005865916fa0a0400888671486141c252811b261d06f60de83430bc600540dfc00b149106f631481bd170a06fc5c38a9f05b61bcc3868e651fd221f42678809226248c41e58092837f) (q (ReplayFast.packedGroup 6 0x3411d8001037204c42a780190dd21b2c36386cf0e5a1b9c39586cd0a6e454c64e854d183e455c6ba81a51fb2194414f8d43001e0a0c2198a0880670054006845d003a35e2011c00d0a9e001439286e712ce130403b400d8066008c002872b08f600348ba936d0b5e12fa011c037000a123437486e7004618d400c872501be050400840238bea0014123801901be093c11d8d051b1632746c38d59000213540ce802319bd00de00c800501be1ba439286e70e561ae401b848f0c6a093c11d82470bea006406f8d051b1632746c38d7f1ab2000415884d5033a036c07140378032037c392872b0d7236ec6b485b51b6a1a6c5ed4033800a093c6c14019803200c6127800480330064008401d800a1ba49bb4019803a006437486e700e5007600e80050e4a123c2de401d8396006628380050e4a006424786050b4900666bf8d83000a071423e8d7908ba0052006c6e70141001600280670e56037c00286310c3a36e439286b9038a12fa002c019001a00540478004800f0b6c50540058062001c00c8005001a0054030801d0dce00dc01982450c4601246988ced1a2204f4055834301d20fcc0da404981be1c9434d804919a6333c67b80ab068601d462485bb00210126374813d13321b9c4d486eb125a037c85691bd123900de01882450062001c06f8019000a4e54006801500c20074311803700f233ec63a80650ec61d9424c8ffb07aa313c0bc8cbb0136324a01bc2ad006e1a6c06f93950d8e1b3c0248d19014a333c02c8c49191e34540e3906880930ab402c80df0dce330c05582850ec61da43b583430f521d4c074807507e60b7c141804901fa33dc6238cd722c231246748cf3203231bc0bc8e568093322c659812b189232ba01bc6e71a6233b4688803501560d0c07483f3035a329a018c0310ec6006400e8061001a001400380150c4635fc34d8d8b00020ab402c8cdf0256361c6248d7522463272018c019001a001406f80151afe4e547f68121258235e2003c0df003200149ca800d002a018400e86e90dce1bac53b800704a207643118001055a00c40988fed00fa1d8ca118fc3009100c637586e719be29dc04a81bf1352402449e40078dce1bac53b80df003200149ca800d00c20074374872d0e4a00c4156804d07e60db41c2841105c6076c1e187d90612404c80d8cc300ca001c0198037270e471437b87e10fda0d2c8348ccf18de33940f7805a809b018400c801d001a0014018804d130202563758a77068602ac3748095216a2fba04ac6e717fd013606f8019000a4e54030801d001a00c415681311fda1dac3a982e106e6013437386eb14ee1ba456d90ad159d013606f8019000a4e54030801d001a00c415681311fda1dac3a982e105021b9c37586e9009a1bac53b80df003200149ca8061003a003401882ad02623fb43b5875305c21ba404a81e317dd0256375900914ed01f63758a77055a3fb43b5875305c21d8c7e186e9000e00dc01a938727aa479c3f387e30b3e2fba018c0df272a34c4669807d012a00dc01880791a56313c09884b31fda34b43b684cb09ed025603287630ed61db47e587530fae20e441d8d271a7202541b9886f26b634f204ac6e70dd629dc4c083431926063c09b81a720be26a409385530de203cc7b1407d99a6005406f872d0e4a0fcc1c2841100f201943b5876d0ea61f5c7c6883b1a7a34e43118c4880f31ba40198031006a31d4627807d19f501365f685a10dce1bac53b86e917da013404a931302fe1d8c03c8fc30b8e4e1a04ac033006e445a026c6e90dce2fb43758a770b823ca403c884715b61fac1b98a7506650126140804917da2fdc02685c1036e01e49ea4049a01208540d48f5f2725001661080050146301400c8725029a0252002c019185e001461c84cf018900160068019185e007460a805d00c20ab402480ad186e308400a86c70d9e1b9c0638c3303ee0014311826118920d8c4c040c7801a11e400a40c59842028c602804900c2007460a82ad003230bc06d800d0dd209ec2798281103e208c02d901b0ea63044171860f07e60d0c4c040ad82de3032051c6eb009229dc0518109134d029e31180148147040c006801508f24de2024c04900321cac25f8019185e028c006801500c2188c34d8c392706007406f825109c6037c36386cf181202961b180748147003400a847901be00749c1825106e6003400a8061003230bc311869b1872458460c8c1105061cb4395829f0dd21c9437385bd1402006c4fd4049801a11c400a400d801a4e0c00c800d185e1ba4373845b0c6a181461c84cf0bea018406d801d182a30440248162801b116c030801d0032037c37486e7272a003469886350bea35fc1228d11194e4e247e187630ee204dc676400d88b6018400e845f001a34ac9ba8c31038a313c67d8d3d05623e4a006c45f001a09140e6400d80c20ab4231845f08b6006437486e70c6a00346868d1308364dd40e291751c22312c68c8d15191e31cc267819d1c3100362fa82ad08c6117c06f939508b61b9c9c487b71f863e2c7fd87630ee204c40068d9f0c0a15e46d185431946133c0ad8da0801b0f5409886eb0dd236f49ba800d026a3102030c01d0032037c37486e71aca307468f939500c21d8c7e180a308b6117c6b08c31038a18d4680938b2679028e00c8725002a11e404ac5bd0021) (ReplayFast.packedGroup 6 0x142c2c986d5118a0d8a006c005001900de00286290019006e32e919902a6011a00bc501067e005c0eb90f0802f024c98f4005806e006c0cc88731eba20fc0398017000900a618f93ab0cd609a414a802907ca01e2014c449093a06aa002c073005200440568039006e006c85a81d9000a066443c875b263e46f4039866b05aa0a5426384eb0d422fea014c0290073006c0cc887310a6170c0398037216a076441f82fa805300dc00d90b5033221cc41f800510f21d6c3f98f5d00e600e403d4005806e04640398005263e3d0c135810f022a050c275805f002a006c0cc88790ff2156c138400580e619ac03f808100c600dc00d819910e61fcc7ae87090782027401c80050122032439f8029043e0e0c2d88593160101fe902807280bf01cc7a18073006e006c0cc88730fe63d7401c809d0782017c43c875b10a620fc33587090206043c08a90fb03b24c7c0718095010e01fc049c09d07820614335850119960cfc26181431e46192c8874087812a076498f8253237a02741e0866b0a06032c35681430922443c13a8cef00f5017e01b832b0036066443980730cd6027402f831f1e86040c87d81d90402483c0b681710ce501ee0ec91bd05ea021c58f405f806e006c0cc88730fe63d74039803912a20f04195890f10a620fc08486bd0a36004c590809900f6129404b826b131900de005801b033221cc41f803701e207644298a7300e6170c17d4053869e42fa01bc0730e3200dc014811301460042014c07300360c840cc88790eb621cc41f869900e61c6404a809d078219ac38480810e7e017c0ec91bd01f20b5434f866d222206240c280530051017e04e83c10cd6179c2f585bf085a024c87880f9098a0e0c0fd813b02ce061201bc00b00360664439883f00e60bc404e91bd03b203c42f5805f085a42ac01b407381ce01ca053c3bb018901ce06d80cf00e61bb4053819910e63d7441f80f301d103f62c3801281d301cc376836d014e00444ea83d9075e354206dc06300e5033e00589b5014f01cc376819910e6214c41f801110ce029c067800b06da045c53980f1215e19c43378a71044a45c40008a3321a24f1c3db84192751033e03986ed033221cc4338112814f01cc376819910e6219c089807300161bb40cc88790eb61a7c34e80db10e6219c0088853107e0fcc08b8a7301e246c49af4073801603a405380e700e6006c1a18199215a21cc43c887d14ee20fc3e687fb0eb620247789261246244c40c880d9057a133c8568a33115e0494094812320363fec3e880cf0d061bbc2e08f29229e17f2067d0af04b2033c69740e98016126a053c9db001626d400d819910fa202443c875b01ce285405382dd07fa036435040a781ce006c0cc88730fe621f4404807313aa0c2c07d8f5d021a041c1a1883f01d242d40f381df114e2854077814901fe21e43ad816901fa047c080869d03aa13b40538a0c8203039c0cc88731eba01cc4ea810d020e229c85a81e703be20fc07481010f92053c3ce8a150fe619c47ca81611a15047e34f81750d4103f6453830b01f604bc3d183f9021206ba07dc3c907f206341cb40ef85b20f1a074c5c50a661792073c0ef00e6275407380ef01d2002c7ae883f136a03ce0868a110a6642ba077c00b0022039c43380e910a620fc0398a73215e10b481b8491278e28ca074c01101d2141c03988190c62178c0a289f881d3039c38c8659140a219c2838073103218c42f1814514b9039e4398199003501ce039832681cb0ed429e40d3823e005482b8603255e0df406982c30705038e390815881c3415c0b5828909fe16049784019878200642d9823280b71cf434b804f8c0606940d0805b009e4bc206fd275005903567998f470c35034e39a85bb08b618847c340cd83c60332002c00501dd032e002833c818f001461e40c5800a1e7a056c005243902ae0028f04814b00149aa40a3800a3f3a050c0050889026e0028404812b0014784408f800a3fd2046c005204501f6002873080f305cc13c4077964a29e45f88a17278a2ff2036c61914e1014602880330022001400786671e0a1b6c36886d90dba0eb434292f122ea1562028c0130066174403b82c1094a008430482cb03a601e428e90750e1a00cc2e8807705821294010860904a6199c0058011089e186470a90e502ba01f40368a331482289402889b480db002c03b80330ba218241608253043a21cc25280210022113c3338e1521ca057403e8aff011a01b485480850fe61f346858aef1a5e275203ec8730fe629dc6858b2280f3001457f87190bfe0d8203bc6290065016e002873d074e004a019c01b00660054005805b16b501d686d801280b729bc007805b00e71824009405b8ab6003c31b93b710e621c443e8f5d0fe61fb44048a8123b600fc56886f303622c5a019c05b00661bb4033cad120e22662032c3851aa100ce37692a315a22fbc379803280c31164008405b81ce1bb4537404d86ee004201cc255021a076401c404983b200c201bc2f100161b5c04e86b5264100ce00883850e7a4abc0d191850b7500c635781ec804710cc73c401d8866005200cc0051a6d00360058a6e800b001423e8031000a00cc6bf80e501be356400c8d8b0046005400e84d91af2091c11d8d05000200349a7879708a217d46bd84172712134c9d487b6801b037c6ac8d05000a)))) (q (q (ReplayFast.packedGroup 6 0x5740478d0b04a6014a012c00b00460094017801900420c2c0028049213100be012800b004600b4013825900320c2c017803500a2007a017c025007631dc429886124d600d2016c017006500a600780170066022c017802d005200e401a80272766308c1298037000a01fc621402d806a00e401784ef0115005e008800b0032005c01687e70fc6018c0518629000a43a4013402d8c520014011825503c6135c0134023801e00ba00bc6290c620222009c385008d003e0078727010a1974011400f80e61c740078083016202e405d80bd17f2004c05585a8801f0ed400781b300de005c03680de802f01fc043400f810a0ed400786df0dc21b4c046400f801e00b41da80170026021c37180d50751005e007802d076a021401e8017177e49d40278f3300ee48e2027c3b51e8e01dc7ec923e807b02141da86e31e6620dc90d8275171e0012016c075009d003e38e83b500fa0214198802d001e01ec009808709d2015a016c3b526323ccc1d586e126e1003e042833100de0ed40d9871d030a060c93a9021247200b4799800f00da027c30d926f034a021c01e80dd0c9a023c2a282c7092d01be0378079010d0216039920e809f0214009c0730025011e39e80a7009e026497892af06da0eec22c800b00961cf404d9015004614040e08315008d026e8d480998132013c005804b0e7a0eec22c80a700464bdc0d2874b008f35040234099809e4aba044c01d0009013e044824b009d025e00c802703c6025a027c3bb009d0226178804b0e7a02641ff80c520ae008c2b080891e7d026612586028117002c00c404b8c660e1c00583bb00964abc301808b01a6026a033c06701f9025e0128019004e057c01740939cc204cc73d401588c20052048c55d0029004e2c58012810f16340094085893a004a03fc4a5002501ee253801280f312a400940778942004a03ac599002501ce0b8801280df148c009406d8a4a004a033c51d0025018e38d801280bf136465a405588f63e1a028c1e30c3200160028bf0808f001403b403d800a26a201dc00517ed00e600292b4806f00149314035800a2d9a019c00517fd00be0028b248053001456f4025800a2ff2011c005064e489c5f8401b85d60bf4008802500220bac17e801b000a002c00c82f1004e00a45f880110a9e15bc00a802f00462c92014c00505fe186470f4027800a285a012c00b0036004c1dd82890a3a149493980e10af1006e005801307760a249e9911b0a4a16049394019800a29e200bc5890025003e6448012801b03440544005800a00840074005802e00144cc8017001e0034002801111f2507408483c100ce004c83d91d7162e0764174910723164c7c8de83e30051005e00780210022005c0cc88731eba003400c833302063d0c0074019802e0dcc0cc88731eba006c013800f08b20764012920f237a0064831823506b100961b9819910e63d740138343001e0a0400680050e12361405186350bea0894000939304321edc3aa81eb006a00946fe40278262003c140800d000a116c037856f1ae639f46fe810320b60ccc1868765006a041200dc0050ab600541e881c2802f003c0198011042e0d5400b400f8022003c00d803d0025006e007800d004e006c0ec803720122a1a01bc00f004e006c0ec800d04aa1fac43e800f0c3206a2013c00f0c5200340cc88731eba009c591830b04aa04340ec862d0c322fd433380370ba205dc10e40378dde2fec2e4852b10d9009e00781bd004e0664438882f10e6214c7ae800f0c52003457789db021a042430c8961002614ac2978b5f02ae31dc8a68b630b1e00e2013c037119a009c4ea4037833221f440488790eb61fe443987f31eba003c006830b021a03ec0778109021618b430c80150ab600dc299852b007644c49308ef101b2133c0bd84668077283489f8a10806f003c0cc88731eba003412a86670c320434085810910fa2024077830b0fe618a400286370ba2017c1a9886b123a30b41cc837300260f0c0ae91a31acd009e1a1819910f221f43ad880924c23bc48989231057a065200dc62d00a1003e0088027006600dc007841f28520034002899915a20d445cc400f802200dc1da8f8f004e00cc0068005001e019c04f83b51a06140431c801b0ef621bc0a34037804e001401b8547006600440068a0b00ce2b445ad850d0de647bc5f74037800a009c0198011001a00dc1c28066806f180c957942d0a024bc2013c011001a00140cc8873006e009c1dd836d0c060f0c1948b16804f00145ad8037000a2c5c01d800d0022009c08183731ae600542ad8109000a041c0cc887d101221cc3f987cd10e20c2c50580fb0a6614ac009815717321bc498285bf008e342c0ae816103021e6c0429013051a1a3c3ff404784a609641608bea8077001400680270212266201bc027020601d2013c19910e63d74006810d065e0c1c009803b000a2c5a006c00b006e29dc0068021136a004402a844f1482017c023862d004d017e2e8819910f2004c3ad90cd24c1011e32d85d10376002c01089b51166289477b887d101248c41e190bb008e22f40094055801600dc53b800d00be0044005854f01ea009c2af8055173e044202fc00b14e600844da871110e6214c009803d146631dc036403999124214010865b0ba2113c072862d03760f740f8924f0c320144282851306a6) (q (ReplayFast.packedGroup 5 0x12015d083000900a68168004804f15b400240258e6a001200cc01907d1008e00c8a40802b1c54002400d80322d6a001c38b000900060028633000a00040268024800300140068001004a000c2b5862108ad0036120800c800300642648eb7000222d476240018052005400082ad00ba008c01381250572398200ac22f001b0014317800500320094001856b002a083c01582510c4218ac17b84570df23b5c05e80c3016e0032015c24d005500360608ecb060a003432f811a8057001400180251cc2052c72780ed1d0e00fc73d818f005600540dc805d0ad63adc15680d70c42403402a84551dae3ba420b81688057001401280030ad61e5a00ac001047600147438003004637ec02c8713046a188475b868126d21d8c0028025000615ac6c0900d0f2e00ac0638ed71da20d5c1588ce71cc2066c7624003800a188476a8db9000637ec00a8ecb0b4e1be427280668007006411d8001048e3a1c01783430006115c45a8716800700146dc80250d6e000c393806b00d218ac01688a500623b2c76b800d015e193a017c005004a18bc0358069005a00c476b80330df23b2c315802f001900ce002802d00623b5c15d91210f763cbc01980c1017a06e402e8db91da200943159049056a1c9c7658419008200340a48f5101d61dea019c02308ae08c429b818b025a3982018c4e70d2900be0128db904e600147ee9048805b00146dc8025017602fc061845708a6169c3159049084e3b2c3938f510d1a3b5c006c01d001900a606b8e7a804f064473d4025800a004c012800b004e37ec7f183cd205a1ca41b5913c804f00140098db9004a3b5401180151d96169c37c841b038a02dc0609083000640b476b8729066e0d1c1db4025800a004400987350b49008e73d93e5000a18cc00c800b0126393c022813125ea3f8c9df80b5016638e475b811d24f603dc738807107820ed41f682771d8a065c756402186ea001200fc6330009006e31580048033004400280430095005e0f1891c80271884002400f8c5e0016045801700c2005c1dd802d0d320014008873d089e011c9e78065034616ec175801b07861a4c6838d40800b003c002801707760cac0088013008e4f3c02d82d5022e025a00bc00b0032009401080230616005c0168035004e0b6c03f8c431aae094c3368807003e44c41fb81e10d3e064443087cd23ee07246974021802e001401081e3004d008600b800500460c2c012865d001e00a412a8e730fc200ec80787030bae089403f8c8d0142094c61683c31ffd005e01280170cba020438c800b004600a400c80210616001401881d904aa39cc3f0803b201e1c0c2eb920f1e86) (ReplayFast.packedGroup 3 0x25048f391bd002d006600f8021000600440488019003a43ac42387eb128214bc7a640198036000c4cc4011805a006c53780a5002629c400d8a6f003e00748758847101220f43f68021144a1bdc001892d0122000400a8023005e006451983f91c060c4409b834a800b004400a87e70eb61a842758004805314ac2948139065d00061278000804f092c0004025848a000200ac0150001000e001800080430084000c011002600ac0008027004a017c2d24001803e00c400080131e2200cc0148727001e00c4000802b002613646dc9232806700c40008013269d00c62758005002100be85d8022805b00940084005a672))) (q (ReplayFast.packedGroup 2 0x271a006c007000a0064007801f003600441848bef02124a5c825801d005214d2003c005004a009c007801f003600840018011127a265400e91ed237a2462002c019004a009c00f801b0042000c008801713322b440069297237a001c0024017803a005c08484030d8600a200bc01d21d6211c3f580210006) (q (ReplayFast.packedGroup 1 0x1fa43f1880d00c614d435f80050bd2078c5064005805a0252000c01b0042004400a802d003e003c000801900120014003800d159e042400e80cd012a) (ReplayFast.packedGroup 0 0x7c005801b00260084001801100022f9456a899f003a4a5c04881090fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35642 : (runProg 6 (evenMask 217) (s35642,get4 s35642 0) p35642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h63 h64 h75 h78 h80 h84 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have good : Claims4 f s35642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z905 84),(R Z5296 u48 48),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1637,Z5954,Z1637,Z1637⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6851,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3868,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,Z5425,Z1076,Z1076⟩,⟨Z1857,Z6134,Z1857,Z1857⟩,⟨(R Z2850 u63 63),(R Z7457 u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4727 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u84 Z1227 84),(R Z5563 u45 45),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z2067 102),Z6358,(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z4879 u45 45),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u84 Z1435 84),(R (R Z5701 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,(R Z6552 u28 28),Z2334,Z2334⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z945 84),Z5323,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1695 65),(R Z5990 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6896,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4224 u45 45),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1125,(R Z5473 u45 45),Z1125,Z1125⟩,⟨(R u102 Z1902 102),(R Z6200 u75 75),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7594 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z499,Z4787,Z499,Z499⟩,⟨(R u121 Z1276 121),(R (R Z5583 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),Z6408,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z745 71),Z4898,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,(R (R Z5815 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2438,Z6618,Z2438,Z2438⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5351 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1757 102),(R Z6034 u75 75),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7023,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4387,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5489 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6252,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u57 Z2946 57),Z7708,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z564,(R (R Z4812 u63 63) u127 127),Z564,Z564⟩,⟨Z1340,(R Z5628 u45 45),Z1340,Z1340⟩,⟨(R u99 Z2217 99),Z6452,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3317⟩,⟨⟨(R u1 Z825 1),Z5216,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R (R Z5834 u45 45) u63 63) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2509 57),Z6708,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1049,(R Z5398 u48 48),Z1049,Z1049⟩,⟨Z1833,Z6084,Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R (R Z7252 u28 28) u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4599,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),Z5509,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),(R (R Z6312 u28 28) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7787,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z4837 u63 63) u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R Z1392 u75 75),Z5648,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2262,Z6502,Z2262,Z2262⟩,Z3341⟩,⟨⟨Z881,(R (R Z5257 u63 63) u127 127),Z881,Z881⟩,⟨Z1585,Z5854,Z1585,Z1585⟩,⟨Z2556,(R Z6780 u80 80),Z2556,Z2556⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,Z5301,Z909,Z909⟩,⟨Z1650,(R Z5964 u75 75),Z1650,Z1650⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6873,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3995,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1088,Z5431,Z1088,Z1088⟩,⟨(R u116 Z1861 116),(R Z6172 u75 75),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2863,(R Z7527 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u42 Z456 42),Z4769,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1239 57),(R Z5569 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u102 Z2071 102),Z6366,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3071⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z4885 u48 48),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1439,(R Z5794 u45 45),Z1439,Z1439⟩,⟨(R Z2344 u110 110),(R Z6560 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u67 67),Z5331,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u65 Z1703 65),Z5998,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6913 u75 75),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z313 7),(R (R Z4251 u63 63) u127 127),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1129,Z5477,Z1129,Z1129⟩,⟨Z1914,(R Z6216 u75 75),Z1914,Z1914⟩,⟨(R u116 Z2911 116),Z7611,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z515,Z4795,Z515,Z515⟩,⟨Z1282,(R Z5590 u45 45),Z1282,Z1282⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6416,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,(R u126 Z3203 126)⟩,⟨⟨Z764,(R (R Z4903 u63 63) u127 127),Z764,Z764⟩,⟨Z1496,(R (R Z5821 u45 45) u48 48),Z1496,Z1496⟩,⟨(R Z2451 u127 127),Z6658,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1013 84),(R (R Z5362 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1797 99),(R Z6044 u80 80),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2758,(R Z7078 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z335 7),Z4407,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5493 u48 48) u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,Z6276,Z1977,Z1977⟩,⟨(R u121 Z2950 121),(R Z7740 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z572 u28 28),Z4820,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1363 u28 28),(R Z5633 u48 48),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u99 Z2226 99),Z6464,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3321⟩,⟨⟨(R u65 Z845 65),(R (R Z5221 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1556,(R Z5840 u48 48),Z1556,Z1556⟩,⟨(R u57 Z2518 57),Z6744,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3524⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3832,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1054,(R (R (R Z5402 u48 48) u63 63) u127 127),Z1054,Z1054⟩,⟨(R (R Z1843 u35 35) u52 52),Z6100,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u126 Z2816 126),(R Z7304 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4636 u45 45),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1212,Z5516,Z1212,Z1212⟩,⟨(R u71 Z2023 71),(R Z6326 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7834,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z628 78),Z4845,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1423,(R Z5673 u48 48),Z1423,Z1423⟩,⟨Z2277,Z6518,Z2277,Z2277⟩,Z3355⟩,⟨⟨(R Z885 u20 20),Z5282,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1601 u127 127),Z5858,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6793,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R (R Z5309 u63 63) u127 127),Z932,Z932⟩,⟨(R Z1656 u80 80),Z5974,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u99 Z2658 99),Z6887,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u78 Z287 78),Z4028,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5438,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,(R Z6180 u75 75),Z1871,Z1871⟩,⟨Z2874,Z7545,Z2874,Z2874⟩⟩,⟨⟨Z469,(R Z4777 u48 48),Z469,Z469⟩,⟨(R u57 Z1248 57),Z5573,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2075,Z6382,Z2075,Z2075⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4889,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R Z5800 u48 48),Z1461,Z1461⟩,⟨(R (R Z2423 u45 45) u48 48),Z6580,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),Z5337,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u42 Z1720 42),Z6012,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6967,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4311 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R (R Z5481 u45 45) u48 48),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1954 102),(R Z6224 u75 75),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u116 Z2916 116),(R Z7651 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z546,Z4801,Z546,Z546⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5618 u48 48),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u42 Z2151 42),Z6430,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z5203,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u126 Z1533 126),(R Z5825 u45 45),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2488,Z6670,Z2488,Z2488⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),Z5387,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6052,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2767,(R Z7133 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z339 7),Z4421,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5498 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),(R Z6296 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R Z7754 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R (R Z4825 u63 63) u127 127),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1372,(R (R (R Z5637 u48 48) u63 63) u127 127),Z1372,Z1372⟩,⟨(R u42 Z2244 42),Z6480,(R u42 Z2244 42),(R u42 Z2244 42)⟩,Z3325⟩,⟨⟨(R u65 Z853 65),Z5231,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1565,(R (R (R Z5846 u48 48) u63 63) u127 127),Z1565,Z1565⟩,⟨(R u121 Z2538 121),(R Z6759 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3531⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3858,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1062,(R (R Z5411 u63 63) u127 127),Z1062,Z1062⟩,⟨(R u116 (R u99 Z1847 99) 116),(R Z6112 u80 80),(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2828,(R Z7357 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4648 u45 45) u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R Z5525 u48 48),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6336 u80 80),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u78 Z635 78),(R Z4869 u48 48),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1427,(R Z5681 u45 45),Z1427,Z1427⟩,⟨Z2287,Z6530,Z2287,Z2287⟩,Z3373⟩,⟨⟨(R u84 Z894 84),(R Z5286 u45 45),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1605 u127 127),(R (R Z5862 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u116 Z2602 116),(R Z6808 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z5318,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1666 1),Z5982,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6891 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4191,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1108,Z5449,Z1108,Z1108⟩,⟨(R Z1897 u45 45),(R Z6190 u75 75),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2878,(R Z7589 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z480,Z4781,Z480,Z480⟩,⟨(R u121 Z1268 121),Z5577,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6398,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z4893 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5806 u63 63) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2429,Z6592,Z2429,Z2429⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5345 u48 48),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1739 102),Z6026,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2732,(R Z6996 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z324 71),Z4357,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5485 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u102 Z1963 102),Z6240,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2928,(R Z7693 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z553,Z4807,Z553,Z553⟩,⟨Z1328,(R (R Z5624 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2196,Z6438,Z2196,Z2196⟩,(R u126 Z3304 126)⟩,⟨⟨(R u1 Z814 1),Z5210,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1541 126),(R Z5829 u45 45),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6688,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3809,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R Z5394 u45 45),Z1032,Z1032⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6062 u28 28),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u126 Z2800 126),(R Z7211 u75 75),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4447,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1191,(R (R Z5505 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6304 u80 80),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2958 121),(R Z7763 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z597 u75 75) u80 80),Z4833,(R (R Z597 u75 75) u80 80),(R (R Z597 u75 75) u80 80)⟩,⟨(R Z1388 u75 75),Z5641,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2252,(R Z6494 u28 28),Z2252,Z2252⟩,Z3333⟩,⟨⟨Z864,Z5243,Z864,Z864⟩,⟨Z1580,(R Z5850 u48 48),Z1580,Z1580⟩,⟨(R u121 Z2547 121),Z6766,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R (R Z5417 u63 63) u127 127),Z1072,Z1072⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6124,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨Z2837,(R Z7440 u80 80),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4692 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,Z5556,Z1223,Z1223⟩,⟨(R u102 Z2057 102),(R Z6348 u80 80),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u78 Z683 78),Z4874,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1431 84),(R Z5691 u48 48),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2292 u106 106),(R Z6538 u28 28),(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3380⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5291 u45 45) u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5869,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6839 u28 28),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R (R (R Z5297 u48 48) u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1639,Z5956,Z1639,Z1639⟩,⟨(R u116 Z2644 116),Z6852,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5427,Z1077,Z1077⟩,⟨(R u116 Z1858 116),Z6136,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2851 u63 63),(R Z7491 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z440,(R (R Z4731 u63 63) u127 127),Z440,Z440⟩,⟨Z1228,(R (R (R Z5565 u45 45) u63 63) u127 127),Z1228,Z1228⟩,⟨(R u102 Z2068 102),Z6360,(R u102 Z2068 102),(R u102 Z2068 102)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z4881 u45 45),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1436,(R (R Z5704 u63 63) u127 127),Z1436,Z1436⟩,⟨Z2336,(R Z6554 u28 28),Z2336,Z2336⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z948 84),Z5324,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5992 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6897,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4239,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,(R Z5474 u48 48),Z1126,Z1126⟩,⟨(R u102 Z1903 102),(R Z6202 u75 75),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u116 Z2905 116),(R Z7596 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z500,Z4790,Z500,Z500⟩,⟨(R u121 Z1277 121),(R (R Z5585 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z6410 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z746 71),(R (R Z4900 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1487,(R (R Z5816 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2440,Z6626,Z2440,Z2440⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1010 84),(R Z5355 u45 45),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1762 u106 106),(R Z6036 u75 75),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7043 u28 28) u75 75),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4391 u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R Z5490 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6256 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u57 Z2947 57),Z7729,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4814,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1341,(R Z5629 u45 45),Z1341,Z1341⟩,⟨(R u99 Z2220 99),(R Z6454 u28 28),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3318⟩,⟨⟨(R u1 Z828 1),Z5217,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1553,(R (R (R Z5836 u45 45) u63 63) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3519⟩⟩,⟨⟨⟨Z163,Z3828,Z163,Z163⟩,⟨Z1050,(R Z5399 u48 48),Z1050,Z1050⟩,⟨Z1836,Z6086,Z1836,Z1836⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7253 u28 28) u75 75),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4611,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),(R Z5513 u45 45),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),(R Z6316 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z7793,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),Z4840,(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨(R Z1393 u75 75),(R (R Z5649 u63 63) u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2273,Z6512,Z2273,Z2273⟩,Z3351⟩,⟨⟨Z882,(R Z5278 u48 48),Z882,Z882⟩,⟨Z1590,Z5855,Z1590,Z1590⟩,⟨Z2560,(R (R Z6783 u28 28) u80 80),Z2560,Z2560⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z910,(R (R Z5302 u63 63) u127 127),Z910,Z910⟩,⟨(R Z1653 u80 80),Z5968,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6884 u75 75),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3997,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5434,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1862,(R (R Z6174 u75 75) u80 80),Z1862,Z1862⟩,⟨Z2864,(R Z7530 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u42 Z460 42),Z4770,(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u57 Z1242 57),(R Z5570 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u102 Z2072 102),Z6368,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z705,(R Z4886 u48 48),Z705,Z705⟩,⟨(R u84 Z1440 84),(R (R (R Z5795 u45 45) u63 63) u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2345 u110 110),(R Z6566 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R Z5332 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1704 65),Z6006,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6942 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4283 u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),Z5478,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1923,(R Z6218 u75 75),Z1923,Z1923⟩,⟨Z2912,Z7622,Z2912,Z2912⟩⟩,⟨⟨Z517,Z4796,Z517,Z517⟩,⟨Z1288,(R Z5591 u48 48),Z1288,Z1288⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6418,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u126 Z3204 126)⟩,⟨⟨Z775,Z5193,Z775,Z775⟩,⟨Z1497,(R (R (R (R Z5822 u45 45) u48 48) u63 63) u127 127),Z1497,Z1497⟩,⟨(R Z2452 u127 127),Z6660,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3786,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5382 u45 45),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u99 Z1799 99),Z6046,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2761,(R Z7097 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z336 7),Z4411,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z5494,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1981 7),Z6284,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7743 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z587,Z4821,Z587,Z587⟩,⟨(R Z1364 u28 28),(R Z5634 u48 48),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u99 Z2232 99),Z6472,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3322⟩,⟨⟨(R u65 Z847 65),Z5226,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1558,(R Z5841 u48 48),Z1558,Z1558⟩,⟨(R u57 Z2524 57),(R Z6750 u75 75),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3833,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1056,Z5403,Z1056,Z1056⟩,⟨(R Z1844 u52 52),(R Z6102 u75 75),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7322 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z387,(R Z4639 u45 45),Z387,Z387⟩,⟨(R u84 Z1213 84),Z5517,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R Z6328 u80 80),Z2030,Z2030⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u78 Z629 78),Z4847,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1424,Z5674,Z1424,Z1424⟩,⟨Z2278,Z6520,Z2278,Z2278⟩,Z3357⟩,⟨⟨(R Z887 u20 20),Z5283,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1602 u127 127),(R (R Z5859 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6797,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z5310,Z935,Z935⟩,⟨(R Z1657 u80 80),Z5976,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u99 Z2659 99),Z6888,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4035,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1103,Z5440,Z1103,Z1103⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z6182 u75 75),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2875 u127 127),(R Z7568 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u78 Z472 78),Z4778,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1251 57),Z5574,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2076,Z6386,Z2076,Z2076⟩,(R u116 Z3105 116)⟩,⟨⟨(R u7 Z714 7),Z4890,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,(R (R (R Z5801 u48 48) u63 63) u127 127),Z1464,Z1464⟩,⟨(R (R (R Z2425 u45 45) u48 48) u63 63),Z6584,(R (R (R Z2425 u45 45) u48 48) u63 63),(R (R (R Z2425 u45 45) u48 48) u63 63)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),(R (R Z5339 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u42 Z1726 42),Z6014,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6972 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4312 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5482 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1957 102),(R Z6230 u75 75),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2920,Z7656,Z2920,Z2920⟩⟩,⟨⟨Z547,Z4804,Z547,Z547⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5619,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6432,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z783 u48 48),Z5205,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u126 Z1535 126),(R Z5826 u45 45),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2497,Z6672,Z2497,Z2497⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5389 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6056,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2769,(R (R (R Z7192 u28 28) u75 75) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z340 7),Z4423,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1177,Z5500,Z1177,Z1177⟩,⟨(R u7 Z1993 7),(R Z6298 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z7758 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z4830 u45 45),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,⟨Z1374,Z5638,Z1374,Z1374⟩,⟨(R u42 Z2245 42),Z6482,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3326⟩,⟨⟨(R u65 Z854 65),Z5232,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1574,(R Z5847 u48 48),Z1574,Z1574⟩,⟨(R u121 Z2541 121),(R Z6760 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z1064,(R (R Z5414 u63 63) u127 127),Z1064,Z1064⟩,⟨(R u99 Z1848 99),Z6114,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2829,(R Z7407 u80 80),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z401 1),Z4679,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),(R (R Z5531 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2053 u38 38),(R Z6338 u80 80),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u57 Z3022 57)⟩,⟨⟨Z641,Z4870,Z641,Z641⟩,⟨(R u84 Z1428 84),(R Z5685 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2289 u106 106),Z6532,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3375⟩,⟨⟨Z895,(R Z5288 u45 45),Z895,Z895⟩,⟨Z1606,(R (R Z5865 u63 63) u127 127),Z1606,Z1606⟩,⟨Z2611,Z6813,Z2611,Z2611⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5319 u45 45),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5984,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u116 Z2697 116),Z6892,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u102 Z292 102),Z4199,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1114,Z5450,Z1114,Z1114⟩,⟨(R u102 Z1898 102),(R Z6192 u75 75),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2888,(R Z7591 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z483 78),Z4782,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1270 121),Z5578,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z6400,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z722 7),Z4894,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,(R (R Z5810 u63 63) u127 127),Z1475,Z1475⟩,⟨Z2431,Z6600,Z2431,Z2431⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5346,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1744 102),Z6028,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2735,(R Z6997 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4359,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5486 u45 45),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1966 102),Z6242,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2939 57),(R Z7696 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z555,Z4809,Z555,Z555⟩,⟨Z1336,(R (R Z5625 u45 45) u48 48),Z1336,Z1336⟩,⟨(R Z2210 u35 35),Z6440,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u1 Z817 1),Z5213,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R (R Z5831 u45 45) u63 63) u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6698,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3823,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z5395 u45 45),Z1038,Z1038⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨(R u126 Z2803 126),(R (R Z7217 u28 28) u75 75),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4467 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5506,Z1197,Z1197⟩,⟨(R u71 Z2012 71),(R Z6306 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2959 121),(R Z7765 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z598 u80 80),Z4834,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1389,(R (R Z5642 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u42 Z2256 42),(R Z6496 u28 28),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3335⟩,⟨⟨Z869,(R (R Z5246 u63 63) u127 127),Z869,Z869⟩,⟨Z1581,(R (R (R Z5851 u48 48) u63 63) u127 127),Z1581,Z1581⟩,⟨(R u121 Z2548 121),Z6770,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z5422,Z1073,Z1073⟩,⟨(R u99 Z1853 99),Z6126,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2838,(R (R Z7448 u28 28) u80 80),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4707 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R (R Z5558 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u102 Z2058 102),Z6350,(R u102 Z2058 102),(R u102 Z2058 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u78 Z684 78),(R (R Z4875 u63 63) u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1432,(R (R (R Z5692 u48 48) u63 63) u127 127),Z1432,Z1432⟩,⟨Z2293,(R Z6546 u28 28),Z2293,Z2293⟩,Z3382⟩,⟨⟨(R u84 Z902 84),(R Z5292 u48 48),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5870 u63 63) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z6843 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5299,Z907,Z907⟩,⟨Z1641,Z5958,Z1641,Z1641⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6855,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,⟨Z1079,Z5428,Z1079,Z1079⟩,⟨Z1859,Z6148,Z1859,Z1859⟩,⟨Z2854,Z7500,Z2854,Z2854⟩⟩,⟨⟨Z443,(R (R Z4732 u63 63) u127 127),Z443,Z443⟩,⟨Z1232,(R Z5566 u48 48),Z1232,Z1232⟩,⟨(R u102 Z2069 102),(R Z6362 u28 28),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R Z4882 u45 45) u63 63) u127 127),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u84 Z1437 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2339,(R Z6556 u28 28),Z2339,Z2339⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z952 84),(R (R Z5326 u63 63) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5994,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u116 Z2703 116),Z6898,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4240,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1127,Z5475,Z1127,Z1127⟩,⟨(R u102 Z1905 102),(R Z6212 u75 75),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 Z2909 116),Z7601,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z503,(R Z4792 u48 48),Z503,Z503⟩,⟨(R u121 Z1279 121),(R (R Z5586 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z6412 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z751 71),Z4901,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1490,(R (R Z5817 u45 45) u48 48),Z1490,Z1490⟩,⟨(R Z2448 u127 127),Z6628,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5356 u48 48),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u99 Z1792 99),Z6040,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2746,(R Z7049 u75 75),Z2746,Z2746⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4392 u45 45),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1165 71),(R Z5491 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6260,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7736 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z570 u28 28),Z4817,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1355,(R (R (R Z5631 u45 45) u63 63) u127 127),Z1355,Z1355⟩,⟨Z2221,(R Z6456 u28 28),Z2221,Z2221⟩,Z3319⟩,⟨⟨(R u65 Z840 65),Z5218,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1554,(R (R (R Z5837 u45 45) u63 63) u127 127),Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z6727,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3521⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1051,(R Z5400 u48 48),Z1051,Z1051⟩,⟨(R (R Z1839 u35 35) u52 52),Z6090,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u126 Z2813 126),(R (R Z7256 u28 28) u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4627 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),(R Z5514 u48 48),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6318 u80 80),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2964 121),Z7808,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4841 u45 45),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1421,(R (R Z5651 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2274,Z6514,Z2274,Z2274⟩,Z3352⟩,⟨⟨Z883,Z5279,Z883,Z883⟩,⟨Z1591,(R (R Z5856 u63 63) u127 127),Z1591,Z1591⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6784 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z915,(R (R Z5306 u63 63) u127 127),Z915,Z915⟩,⟨Z1654,(R Z5970 u80 80),Z1654,Z1654⟩,⟨(R u99 Z2651 99),Z6885,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3999,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5436 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u116 Z1863 116),(R (R Z6176 u75 75) u80 80),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2872 u127 127),Z7535,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z461 u14 14),Z4772,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1244 57),(R (R (R Z5571 u48 48) u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2073,Z6370,Z2073,Z2073⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z4887 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1443,(R Z5796 u48 48),Z1443,Z1443⟩,⟨(R Z2346 u110 110),(R Z6568 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3425⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3715,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z998 84),(R Z5333 u48 48),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1712,Z6008,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6961 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4291,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),Z5479,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1951 102),(R Z6220 u75 75),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2913,(R Z7647 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z518,(R (R Z4798 u63 63) u127 127),Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5597 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6426,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z779 u14 14),Z5194,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1498,(R Z5823 u45 45),Z1498,Z1498⟩,⟨(R Z2453 u127 127),Z6662,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5383 u48 48),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u99 Z1805 99),Z6048,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2764,(R Z7128 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4417 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z5495,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z6292,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),(R Z7744 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z588,Z4822,Z588,Z588⟩,⟨(R Z1365 u28 28),(R Z5635 u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2238 u75 75),Z6476,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3323⟩,⟨⟨(R u65 Z849 65),(R Z5227 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1559,(R (R (R Z5842 u48 48) u63 63) u127 127),Z1559,Z1559⟩,⟨(R u57 Z2525 57),(R Z6753 u75 75),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3528⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,⟨Z1058,Z5405,Z1058,Z1058⟩,⟨(R u99 Z1845 99),(R Z6104 u75 75),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2825,(R Z7333 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4645 u45 45) u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),Z5518,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2036,(R Z6330 u80 80),Z2036,Z2036⟩,Z3018⟩,⟨⟨(R u78 Z631 78),(R (R Z4848 u63 63) u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1425 84),Z5676,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2285,Z6522,Z2285,Z2285⟩,Z3359⟩,⟨⟨(R u84 Z891 84),(R (R Z5284 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1603 u127 127),Z5860,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u116 Z2589 116),Z6802,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5311 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1658 u80 80),Z5978,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2694 116),Z6889,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4039,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1105,(R (R Z5442 u63 63) u127 127),Z1105,Z1105⟩,⟨(R Z1894 u38 38),(R Z6184 u75 75),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2876 u127 127),(R Z7578 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u78 Z477 78),Z4779,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1254 57),Z5575,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2081,Z6390,Z2081,Z2081⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z716 7),Z4891,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5802,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2427 u45 45) u63 63),Z6586,(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5343,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u42 Z1732 42),Z6016,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R u116 Z2713 116),Z6988,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4345,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5483 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1960 102),(R Z6232 u75 75),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u116 Z2921 116),(R Z7688 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z548,(R Z4805 u45 45),Z548,Z548⟩,⟨Z1317,Z5620,Z1317,Z1317⟩,⟨(R (R u42 Z2160 42) u58 58),Z6434,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5207 u63 63) u127 127),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R (R Z5827 u45 45) u63 63) u127 127),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2501 u110 110),Z6674,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3805,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,(R Z5391 u45 45),Z1025,Z1025⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6058,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2770,(R (R Z7198 u75 75) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z341 7),Z4435,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R (R Z5502 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u7 Z1997 7),(R Z6300 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7759 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z595 u75 75) u80 80),(R Z4831 u48 48),(R (R Z595 u75 75) u80 80),(R (R Z595 u75 75) u80 80)⟩,⟨Z1376,Z5639,Z1376,Z1376⟩,⟨(R u42 Z2246 42),Z6484,(R u42 Z2246 42),(R u42 Z2246 42)⟩,Z3327⟩,⟨⟨(R u65 Z856 65),(R (R Z5234 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1577 u63 63),(R Z5848 u48 48),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u121 Z2542 121),(R Z6764 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5415,Z1067,Z1067⟩,⟨(R u99 Z1849 99),Z6118,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2831,(R (R Z7413 u28 28) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z402 1),Z4683,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),Z5553,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6340 u80 80),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,(R u57 Z3032 57)⟩,⟨⟨Z644,Z4872,Z644,Z644⟩,⟨(R u84 Z1429 84),(R (R (R Z5686 u45 45) u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2290 u106 106),(R Z6534 u28 28),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3376⟩,⟨⟨Z897,(R Z5289 u45 45),Z897,Z897⟩,⟨Z1614,(R (R Z5867 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2613,Z6817,Z2613,Z2613⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5320 u48 48),Z943,Z943⟩,⟨(R u65 Z1692 65),Z5986,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6893,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4200,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1123,Z5451,Z1123,Z1123⟩,⟨(R u102 Z1899 102),(R (R Z6194 u28 28) u75 75),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7592 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4783 u63 63) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z5580 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),Z6404,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z723 7),Z4895,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1481,(R (R Z5813 u63 63) u127 127),Z1481,Z1481⟩,⟨Z2432,Z6608,Z2432,Z2432⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),Z5347,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1750 102),Z6030,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7000 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4365 u63 63) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5487 u45 45) u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1969 102),Z6244,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2941 57),Z7701,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z557,Z4810,Z557,Z557⟩,⟨Z1337,(R Z5626 u45 45),Z1337,Z1337⟩,⟨Z2212,Z6446,Z2212,Z2212⟩,(R u126 Z3306 126)⟩,⟨⟨(R u1 Z819 1),(R Z5214 u45 45),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u126 Z1544 126),(R Z5832 u45 45),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2506 u80 80) u110 110),Z6700,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3824,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R (R Z5396 u45 45) u63 63) u127 127),Z1044,Z1044⟩,⟨Z1829,Z6070,Z1829,Z1829⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7244 u75 75),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4509 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1202,(R (R Z5507 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u71 Z2013 71),(R Z6308 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2960 121),Z7772,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z599,Z4835,Z599,Z599⟩,⟨(R Z1390 u75 75),Z5643,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u42 Z2257 42),Z6498,(R u42 Z2257 42),(R u42 Z2257 42)⟩,Z3337⟩,⟨⟨Z871,Z5249,Z871,Z871⟩,⟨Z1582,(R (R (R Z5852 u48 48) u63 63) u127 127),Z1582,Z1582⟩,⟨(R u121 Z2550 121),Z6774,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3864,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R Z5423 u45 45),Z1074,Z1074⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6128,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨Z2848,(R (R Z7449 u28 28) u80 80),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),Z4711,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R (R Z5559 u45 45) u48 48),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2059 102),Z6352,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u78 Z686 78),(R Z4877 u45 45),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1433,(R (R Z5697 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2294 u106 106),(R Z6548 u28 28),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3384⟩,⟨⟨(R u84 Z903 84),(R Z5294 u48 48),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5871 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6844 u28 28),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5300,Z908,Z908⟩,⟨Z1643,(R Z5962 u75 75),Z1643,Z1643⟩,⟨(R u116 Z2646 116),Z6862,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3983,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1082,(R (R Z5430 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u116 Z1860 116),Z6168,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2855,(R Z7526 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u42 Z450 42),Z4768,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1235,(R Z5568 u48 48),Z1235,Z1235⟩,⟨(R u102 Z2070 102),(R Z6364 u28 28),(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4883 u48 48),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u84 Z1438 84),(R (R Z5707 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2342 u110 110),(R Z6558 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5327,Z958,Z958⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5996,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u116 Z2704 116),Z6900,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4249 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1128,Z5476,Z1128,Z1128⟩,⟨Z1911,(R Z6214 u75 75),Z1911,Z1911⟩,⟨(R u116 Z2910 116),Z7604,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z514,Z4794,Z514,Z514⟩,⟨(R u121 Z1280 121),Z5589,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2131 u106 106),Z6414,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R Z4902 u63 63) u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1495,(R (R Z5819 u45 45) u48 48),Z1495,Z1495⟩,⟨(R Z2450 u127 127),Z6656,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5358,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u99 Z1793 99),(R Z6042 u80 80),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2757,(R (R Z7072 u28 28) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z334,Z4399,Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5492 u48 48),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6272,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2949 121),(R Z7737 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4819 u48 48),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1358,(R Z5632 u48 48),Z1358,Z1358⟩,⟨(R u99 Z2223 99),Z6460,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3320⟩,⟨⟨(R u65 Z843 65),Z5219,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1555,(R Z5839 u48 48),Z1555,Z1555⟩,⟨(R u57 Z2516 57),(R Z6738 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3522⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3830,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1053,(R Z5401 u48 48),Z1053,Z1053⟩,⟨(R (R Z1842 u35 35) u52 52),Z6098,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7261 u75 75),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4635 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1210,Z5515,Z1210,Z1210⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6320 u80 80),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7814,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4842 u48 48),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1422 84),(R (R Z5652 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2275,Z6516,Z2275,Z2275⟩,Z3353⟩,⟨⟨Z884,Z5281,Z884,Z884⟩,⟨Z1600,Z5857,Z1600,Z1600⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6789 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,Z5308,Z917,Z917⟩,⟨(R Z1655 u80 80),(R Z5972 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u99 Z2655 99),(R Z6886 u80 80),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u102 Z286 102),Z4027,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5437,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u116 Z1864 116),(R Z6178 u75 75),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R Z2873 u127 127),Z7538,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u78 Z467 78),Z4775,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1245 57),Z5572,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2074,Z6380,Z2074,Z2074⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4888 u48 48) u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,(R Z5798 u48 48),Z1447,Z1447⟩,⟨Z2401,Z6572,Z2401,Z2401⟩,Z3427⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5335,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u42 Z1714 42),Z6010,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6965,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4309 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1953 102),(R Z6222 u75 75),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2914,(R Z7648 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z519,Z4800,Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5617 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6428,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u126 Z3208 126)⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5199,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u126 Z1530 126),(R Z5824 u45 45),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2485,Z6664,Z2485,Z2485⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3789,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5384,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u99 Z1808 99),Z6050,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2766,(R Z7132 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4419 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),Z5496,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R Z6294 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2953 121),(R Z7747 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z592,Z4823,Z592,Z592⟩,⟨Z1369,(R Z5636 u48 48),Z1369,Z1369⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,Z3324⟩,⟨⟨(R u65 Z851 65),Z5230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1564,(R Z5843 u48 48),Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R (R Z6754 u28 28) u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3530⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3854,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1060,(R (R Z5407 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u99 Z1846 99),(R Z6110 u80 80),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2826,(R Z7356 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4647 u45 45) u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1217,(R (R Z5520 u63 63) u127 127),Z1217,Z1217⟩,⟨Z2049,(R Z6332 u80 80),Z2049,Z2049⟩,(R u57 Z3020 57)⟩,⟨⟨(R u78 Z632 78),(R Z4868 u45 45),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1426,(R (R Z5679 u63 63) u127 127),Z1426,Z1426⟩,⟨Z2286,Z6524,Z2286,Z2286⟩,Z3372⟩,⟨⟨(R u84 Z892 84),(R (R Z5285 u45 45) u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1604 u127 127),(R (R Z5861 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2590 116),Z6805,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R Z5312 u63 63) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1659,Z5980,Z1659,Z1659⟩,⟨(R u116 Z2695 116),Z6890,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4047 u63 63) u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1107,Z5448,Z1107,Z1107⟩,⟨(R (R Z1895 u38 38) u45 45),(R Z6188 u75 75),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R Z2877 u127 127),(R Z7588 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u78 Z478 78),Z4780,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1265 121),(R (R Z5576 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,Z3120⟩,⟨⟨(R u7 Z719 7),Z4892,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5804,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,Z6588,Z2428,Z2428⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R Z5344 u45 45),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1735 u38 38),Z6018,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2719,(R Z6995 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z322 71),Z4347,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5484 u45 45),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z1962 102),(R Z6236 u80 80),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2924,(R Z7692 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z551,(R Z4806 u48 48),Z551,Z551⟩,⟨Z1322,Z5622,Z1322,Z1322⟩,⟨Z2189,Z6436,Z2189,Z2189⟩,(R u126 Z3303 126)⟩,⟨⟨Z811,Z5208,Z811,Z811⟩,⟨(R u126 Z1539 126),(R Z5828 u45 45),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6680,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z3806,Z87,Z87⟩,⟨Z1027,(R Z5393 u45 45),Z1027,Z1027⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6060,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2771,(R (R Z7199 u75 75) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z342 7),(R Z4441 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,Z5503,Z1184,Z1184⟩,⟨(R u71 Z2007 71),(R Z6302 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),(R Z7762 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z596 u75 75),Z4832,(R Z596 u75 75),(R Z596 u75 75)⟩,⟨Z1378,Z5640,Z1378,Z1378⟩,⟨Z2250,Z6492,Z2250,Z2250⟩,Z3328⟩,⟨⟨Z859,Z5238,Z859,Z859⟩,⟨(R Z1579 u63 63),(R (R (R Z5849 u48 48) u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2544 121),Z6765,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,(R (R Z5416 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u116 (R u99 Z1850 99) 116),Z6120,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨Z2832,(R Z7418 u80 80),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4691 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,Z5554,Z1222,Z1222⟩,⟨(R Z2055 u48 48),(R Z6346 u80 80),(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z3033 57)⟩,⟨⟨Z651,Z4873,Z651,Z651⟩,⟨Z1430,(R Z5689 u48 48),Z1430,Z1430⟩,⟨(R Z2291 u106 106),(R Z6536 u28 28),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3378⟩,⟨⟨Z899,(R Z5290 u45 45),Z899,Z899⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5868 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2631,Z6835,Z2631,Z2631⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z944 84),Z5321,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1694 65),Z5988,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2700 116),Z6895,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4223 u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1124,(R (R Z5453 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u102 Z1900 102),(R (R Z6196 u28 28) u75 75),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7593 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z497,Z4784,Z497,Z497⟩,⟨(R u121 Z1274 121),Z5581,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),Z6406,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z725 7),(R (R Z4897 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1484,Z5814,Z1484,Z1484⟩,⟨Z2434,Z6614,Z2434,Z2434⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),Z5349,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z1751 102),Z6032,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7005,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4375,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5488 u48 48),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6248,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2945 57),Z7704,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z561,Z4811,Z561,Z561⟩,⟨Z1339,(R Z5627 u45 45),Z1339,Z1339⟩,⟨(R Z2213 u35 35),Z6448,(R Z2213 u35 35),(R Z2213 u35 35)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u1 Z823 1),(R Z5215 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5833 u45 45),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2507,Z6706,Z2507,Z2507⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨Z1046,(R Z5397 u48 48),Z1046,Z1046⟩,⟨Z1831,Z6080,Z1831,Z1831⟩,⟨(R u126 Z2807 126),(R (R Z7248 u28 28) u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4511 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),(R (R Z5508 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z6310 u28 28) u80 80),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2961 121),Z7783,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4836,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1391 u75 75),(R (R Z5646 u63 63) u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u42 Z2258 42),Z6500,(R u42 Z2258 42),(R u42 Z2258 42)⟩,Z3339⟩,⟨⟨Z873,Z5254,Z873,Z873⟩,⟨Z1584,Z5853,Z1584,Z1584⟩,⟨(R u121 Z2551 121),(R Z6779 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,(R Z5424 u48 48),Z1075,Z1075⟩,⟨(R u116 Z1856 116),(R Z6130 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2849 u63 63),(R (R Z7452 u28 28) u80 80),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4719 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),(R Z5562 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2061,Z6356,Z2061,Z2061⟩,(R u121 Z3048 121)⟩,⟨⟨(R u78 Z695 78),(R Z4878 u45 45),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1434 84),Z5698,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2332,(R Z6550 u28 28),Z2332,Z2332⟩,Z3385⟩,⟨⟨(R u84 Z904 84),(R Z5295 u48 48),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1634,(R (R Z5872 u63 63) u127 127),Z1634,Z1634⟩,⟨(R u116 Z2640 116),(R Z6847 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35642 ok35642)
