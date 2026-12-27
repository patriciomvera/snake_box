import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s31698 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1144030862041055239) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 1035944474071318612) (lf 12282355879) (lf 12282355879)) (node (lf 123159329751184) (lf 1117010363386036310) (lf 123159329751184) (lf 123159329751184)) (node (lf 25233924214) (lf 972886382169604132) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187975) (lf 1026915283241828376) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 112162266546252) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 7305649318299359805448) (lf 1794139) (lf 1794139)) (node (lf 3244315) (lf 122058139484228) (lf 3244315) (lf 3244315))) (node (node (lf 47830433718291) (lf 100067102130230) (lf 47830433718291) (lf 47830433718291)) (node (lf 140200551866551) (lf 8412670160794827784246) (lf 140200551866551) (lf 140200551866551)) (node (lf 7181475939) (lf 8781343810401557757964) (lf 7181475939) (lf 7181475939)) (node (lf 3506533) (lf 1071975472529522768) (lf 3506533) (lf 3506533))) (node (node (lf 6375858207) (lf 1026943870812586080) (lf 6375858207) (lf 6375858207)) (node (lf 129206375243971) (lf 7896161338824648720460) (lf 129206375243971) (lf 129206375243971)) (node (lf 130857656139946) (lf 8781541974282720559126) (lf 130857656139946) (lf 130857656139946)) (lf 123155772399712))) (node (node (node (lf 1597603) (lf 1053962166686400523) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 1144034163663290458) (lf 11879620745) (lf 11879620745)) (node (lf 14698569875) (lf 8634103170363527299168) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 1071957877524906022) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214731789) (lf 1116991673835913240) (lf 2214731789) (lf 2214731789)) (node (lf 11879702701) (lf 1053959972629332054) (lf 11879702701) (lf 11879702701)) (node (lf 999919527894007962) (lf 101164197117960) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211569) (lf 130856380727406) (lf 3211569) (lf 3211569))) (node (node (lf 18143619768329) (lf 116560313417812) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 8486511180285328752694) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 891813890684928012) (lf 195719848542244) (lf 195719848542244)) (lf 3391859)) (node (node (lf 88521357631641) (lf 1117021360918298730) (lf 88521357631641) (lf 88521357631641)) (node (lf 1495239061920104516) (lf 1026932872743518284) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773485263) (lf 7674701303260138422298) (lf 140203773485263) (lf 140203773485263)) (lf 112162266251275))) (node (node (node (lf 1122313) (lf 125353654616164) (lf 1122313) (lf 1122313)) (node (lf 1342097980609806346) (lf 139649520484464) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 119311441748167) (lf 9372063007504822370404) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 1071984265803972646) (lf 3195139) (lf 3195139))) (node (node (lf 11879587985) (lf 8265096191712208519192) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 1144037462735044704) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025162911) (lf 118756383162376) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375437) (lf 8781587032269226901566) (lf 3375437) (lf 3375437))) (node (node (lf 14564139161) (lf 100066028027958) (lf 14564139161) (lf 14564139161)) (node (lf 55531042086981) (lf 963882482926272588) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643271) (lf 8781650055176219508748) (lf 128108608643271) (lf 128108608643271)) (lf 3473791)) (node (node (lf 2886000675) (lf 136351522848888) (lf 2886000675) (lf 2886000675)) (node (lf 7449747535) (lf 8412697198885266473044) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 999900283084193824) (lf 811091) (lf 811091)) (lf 136351522578552))) (node (node (node (lf 1206973497100812292) (lf 102265051611160) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633913991695749628042) (lf 117660227895382) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709622509781) (lf 972859992011096072) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326221) (lf 972891880533131312) (lf 3326221) (lf 3326221))) (node (node (lf 12147957907) (lf 9371927857734559154200) (lf 12147957907) (lf 12147957907)) (node (lf 136901614280857) (lf 918836590779400246) (lf 136901614280857) (lf 136901614280857)) (node (lf 193520556818464) (lf 8781587002582412951560) (lf 193520556818464) (lf 193520556818464)) (node (lf 3440987) (lf 15571025988) (lf 3440987) (lf 3440987))) (node (node (lf 6862900449933387776138) (lf 1144026466008154188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5436399685) (lf 1053959973031985238) (lf 5436399685) (lf 5436399685)) (node (lf 136904835916005) (lf 999900282413105174) (lf 136904835916005) (lf 136904835916005)) (lf 954846692946640920)) (node (node (lf 125906229436579) (lf 123157785968736) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712209) (lf 1144030862041284692) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 1044949473497317408) (lf 7986798679) (lf 7986798679)) (lf 12483166219)))) (node (node (node (node (lf 286739) (lf 1026938372113596502) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 1144030865128407124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6107603027) (lf 1008926170815397978) (lf 6107603027) (lf 6107603027)) (node (lf 16712130777) (lf 127557845680164) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302667) (lf 1144008873553674264) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 981901279079645268) (lf 12819243183) (lf 12819243183)) (node (lf 1558297154224275482) (lf 747672309497905160) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 936857586492899398) (lf 3178789) (lf 3178789))) (node (node (lf 84023517438318590189256710) (lf 117659288174678) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200551833759) (lf 9371900852629469298742) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504023779) (lf 972867688861040652) (lf 15504023779) (lf 15504023779)) (node (lf 3359083) (lf 1071978771601277022) (lf 3359083) (lf 3359083))) (node (node (lf 14966595743) (lf 1117015863360159840) (lf 14966595743) (lf 14966595743)) (node (lf 129207314800843) (lf 8634031101774372962380) (lf 129207314800843) (lf 129207314800843)) (node (lf 1957999) (lf 999917874599149590) (lf 1957999) (lf 1957999)) (lf 12081004555))) (node (node (node (lf 2483134469) (lf 1035951068658057312) (lf 2483134469) (lf 2483134469)) (node (lf 15637717129) (lf 1117015864433901664) (lf 15637717129) (lf 15637717129)) (node (lf 22817710162) (lf 1035951067114553440) (lf 22817710162) (lf 22817710162)) (node (lf 17114718399) (lf 891803990382641190) (lf 17114718399) (lf 17114718399))) (node (node (lf 3288473609) (lf 954865385785163800) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 1008926175378800730) (lf 3691405331) (lf 3691405331)) (node (lf 69825498701915) (lf 118759604944904) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 891817184522174526) (lf 3424567) (lf 3424567))) (node (node (lf 153933775577096) (lf 125356406440036) (lf 153933775577096) (lf 153933775577096)) (node (lf 14161600707) (lf 9150611981338590085174) (lf 14161600707) (lf 14161600707)) (node (lf 127558718603428) (lf 127555697999884) (lf 127558718603428) (lf 127558718603428)) (lf 3424633)) (node (node (lf 123705863938201) (lf 1144050655263965304) (lf 123705863938201) (lf 123705863938201)) (node (lf 1495239061920055308) (lf 1053954470507790412) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1076488969238724782) (lf 972891879056736282) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 119858847760395))) (node (node (node (lf 10268844169) (lf 126451354222603) (lf 10268844169) (lf 10268844169)) (node (lf 129204361732267) (lf 954863188640956470) (lf 129204361732267) (lf 129204361732267)) (node (lf 122610110881943) (lf 9372063008604333998182) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 891813893100847152) (lf 3449251) (lf 3449251))) (node (node (lf 1204243) (lf 954846691403137048) (lf 1204243) (lf 1204243)) (node (lf 1107989974287311014) (lf 1117018063994028132) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 140202699612367) (lf 7453376393276635529224) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342673) (lf 1044957172092092478) (lf 3342673) (lf 3342673))) (node (node (lf 1269787) (lf 117660227698774) (lf 1269787) (lf 1269787)) (node (lf 6912860231) (lf 1144026468021420108) (lf 6912860231) (lf 6912860231)) (node (lf 128108608413863) (lf 1044923084546768918) (lf 128108608413863) (lf 128108608413863)) (lf 116557292929035)) (node (node (lf 11476983971) (lf 954863188104085558) (lf 11476983971) (lf 11476983971)) (node (lf 7449731143) (lf 8634085149367948017748) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 1044939577892519968) (lf 2023651) (lf 2023651)) (lf 1008906381149601846))) (node (node (node (lf 1207006482449645572) (lf 1026906487148806168) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 97318390243469) (lf 126456320917606) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622509721) (lf 828747002958528520) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293455) (lf 1044957171152568368) (lf 3293455) (lf 3293455))) (node (node (lf 14295670931) (lf 8634103130781108699160) (lf 14295670931) (lf 14295670931)) (node (lf 12752216234) (lf 1035930181091246134) (lf 12752216234) (lf 12752216234)) (node (lf 15101321433) (lf 1044957168468213768) (lf 15101321433) (lf 15101321433)) (node (lf 3318163) (lf 972891882009526342) (lf 3318163) (lf 3318163))) (node (node (lf 10805813403) (lf 1035944472997576788) (lf 10805813403) (lf 10805813403)) (node (lf 180325276237892) (lf 1035951072080609376) (lf 180325276237892) (lf 180325276237892)) (node (lf 136355080093924) (lf 7305766419586253045782) (lf 136355080093924) (lf 136355080093924)) (lf 1026904287253135384)) (node (node (lf 125906229502117) (lf 12483657840) (lf 125906229502117) (lf 125906229502117)) (node (lf 7583965261) (lf 9150566962934502342742) (lf 7583965261) (lf 7583965261)) (node (lf 16712130791) (lf 1071975469308297248) (lf 16712130791) (lf 16712130791)) (lf 963882479503720524)))) (node (node (node (node (lf 1204359) (lf 117656804786262) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 1053959972092461142) (lf 15637733541) (lf 15637733541)) (node (lf 14430150867) (lf 1026940569324912730) (lf 14430150867) (lf 14430150867)) (node (lf 16712016057) (lf 828759099599880230) (lf 16712016057) (lf 16712016057))) (node (node (lf 1433735) (lf 954862087250280472) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 1053958873117704276) (lf 16040452267) (lf 16040452267)) (node (lf 122610245066955) (lf 1044926382142177288) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 126455381196902) (lf 118209782145171) (lf 118209782145171)) (node (lf 1144019321196232862) (lf 8634040096878999814198) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772475619) (lf 828755799320117260) (lf 15772475619) (lf 15772475619)) (lf 3506539)) (node (node (lf 12819095703) (lf 125354795466852) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478226456714) (lf 8412679180088710447180) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856897071) (lf 1071984264730230806) (lf 62129856897071) (lf 62129856897071)) (lf 119858310889479))) (node (node (node (lf 73735) (lf 123152819290123) (lf 73735) (lf 73735)) (node (lf 15637880969) (lf 1117018063457157220) (lf 15637880969) (lf 15637880969)) (node (lf 14564368595) (lf 1144037459111051360) (lf 14564368595) (lf 14564368595)) (node (lf 140204310257855) (lf 7674737338654227218470) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5436219409) (lf 1144016570135068696) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 119858847940698) (lf 1499191) (lf 1499191)) (node (lf 69825364451359) (lf 855758700554993672) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211591) (lf 1071961172301348926) (lf 3211591) (lf 3211591))) (node (node (lf 14563877015) (lf 136351522717816) (lf 14563877015) (lf 14563877015)) (node (lf 1017928978064261315) (lf 9371981917422762115126) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1892455) (lf 118756651597836) (lf 1892455) (lf 1892455)) (lf 3539321)) (node (node (lf 8264866511433774596240) (lf 116560313548884) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 114362968260748) (lf 8043744303011894837332) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856716849) (lf 972868789714862112) (lf 62129856716849) (lf 62129856716849)) (lf 125356406300772))) (node (node (node (lf 221195) (lf 1144040757645852683) (lf 221195) (lf 221195)) (node (lf 102816082649251) (lf 1026920782679015478) (lf 102816082649251) (lf 102816082649251)) (node (lf 118211661586583) (lf 7305541231908302716936) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 855780690787549232) (lf 3178761) (lf 3178761))) (node (node (lf 3422773267) (lf 8265105198911463276568) (lf 3422773267) (lf 3422773267)) (node (lf 12416639157) (lf 1117019163505655910) (lf 12416639157) (lf 12416639157)) (node (lf 8265145767599913156766) (lf 1044943974328483848) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473749) (lf 999907975236206660) (lf 3473749) (lf 3473749))) (node (node (lf 102815008792731) (lf 12483526768) (lf 102815008792731) (lf 102815008792731)) (node (lf 127007486173379) (lf 1035944475010842708) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407143297191) (lf 1044926383081701398) (lf 131407143297191) (lf 131407143297191)) (lf 126452897726475)) (node (node (lf 1351717) (lf 1026920782142144566) (lf 1351717) (lf 1351717)) (node (lf 14966989007) (lf 9150611997831264501844) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 127554086797344) (lf 2023543) (lf 2023543)) (lf 112162668904459))) (node (node (node (lf 112711552966797) (lf 1116978479696379928) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119165653132) (lf 139650460450942) (lf 95119165653132) (lf 95119165653132)) (node (lf 136903762026649) (lf 1044919785072312328) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227927) (lf 118760007991358) (lf 3227927) (lf 3227927))) (node (node (lf 14295670941) (lf 8634112137980363456536) (lf 14295670941) (lf 14295670941)) (node (lf 104466155389082) (lf 8043699250522946633782) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321377) (lf 6272586616372495335436) (lf 15101321377) (lf 15101321377)) (node (lf 3440993) (lf 999917877820375110) (lf 3440993) (lf 3440993))) (node (node (lf 87971467575436) (lf 1144030864054665300) (lf 87971467575436) (lf 87971467575436)) (node (lf 1663051) (lf 1117018064396681316) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 118757322686486) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116976279532273688)) (node (node (lf 56628540203047) (lf 1008918478260535372) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192721) (lf 9150593984532266614870) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114783959) (lf 891813892295540772) (lf 17114783959) (lf 17114783959)) (lf 1035940071326973963)))) (node (node (node (node (lf 1335435) (lf 1144031961552699403) (lf 1335435) (lf 1335435)) (node (lf 12416508041) (lf 1026940573351444570) (lf 12416508041) (lf 12416508041)) (node (lf 14698602707) (lf 9371999951612480929882) (lf 14698602707) (lf 14698602707)) (node (lf 2089087) (lf 936849888703545382) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 1026919681288339480) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 981902378591273046) (lf 1450033) (lf 1450033)) (node (lf 122060489244874) (lf 7674638242969750470664) (lf 122060489244874) (lf 122060489244874)) (node (lf 3195179) (lf 127557308973136) (lf 3195179) (lf 3195179))) (node (node (lf 7896026202252887867526) (lf 139649520730238) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228259873) (lf 8412697182392592056374) (lf 4228259873) (lf 4228259873)) (node (lf 15772442787) (lf 7453277316283856453644) (lf 15772442787) (lf 15772442787)) (lf 3457393)) (node (node (lf 2214797329) (lf 126454307094630) (lf 2214797329) (lf 2214797329)) (node (lf 44535388921925) (lf 8412724216084984234060) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076833839) (lf 101165405077530) (lf 61030076833839) (lf 61030076833839)) (lf 128654404042763))) (node (node (node (lf 1122439) (lf 1035953265466703883) (lf 1122439) (lf 1122439)) (node (lf 1044936279761125512) (lf 128654404092010) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12618104422856248672326) (lf 9371981942711529554020) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2089185) (lf 1044949473899970598) (lf 2089185) (lf 2089185))) (node (node (lf 14026940557) (lf 918817894384107544) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 1035951071677956192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123710025195735) (lf 1044939576281907208) (lf 123710025195735) (lf 123710025195735)) (node (lf 3457353) (lf 1044943977952362558) (lf 3457353) (lf 3457353))) (node (node (lf 12416458905) (lf 954863187030343734) (lf 12416458905) (lf 12416458905)) (node (lf 5704884293) (lf 1116992771199991862) (lf 5704884293) (lf 5704884293)) (node (lf 13208400242012121219142) (lf 1044946173620207628) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359103)) (node (node (lf 1008894837687255184) (lf 125356406571108) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1695823) (lf 8634040113371674230868) (lf 1695823) (lf 1695823)) (node (lf 202317723467824) (lf 101165807730720) (lf 202317723467824) (lf 202317723467824)) (lf 12080701552))) (node (node (node (lf 1269899) (lf 139647037456496) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 1116992775226589238) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798002144061571222) (lf 7010438362724686807048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 118759067516976) (lf 3178765) (lf 3178765))) (node (node (lf 10403111059) (lf 9371909843336049639448) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 1144042960293183594) (lf 16711622839) (lf 16711622839)) (node (lf 9371950412022486253726) (lf 1044946173351772168) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424599) (lf 118761215098948) (lf 3424599) (lf 3424599))) (node (node (lf 120409073885339) (lf 1035940074951065676) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035941177349128326) (lf 1144030866067931220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8781695141208057757862) (lf 101165136642070) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 139647037456395)) (node (node (lf 11611185315) (lf 1144014372453990454) (lf 11611185315) (lf 11611185315)) (node (lf 16040714443) (lf 9371981933915436531796) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1044943975939096608) (lf 8121147447) (lf 8121147447)) (lf 123157785698400))) (node (node (node (lf 918828892453707914) (lf 918828892184739864) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288719399) (lf 1008918478797406284) (lf 3288719399) (lf 3288719399)) (node (lf 9150593986187843240088) (lf 7674566185375712411656) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3473689) (lf 108863999754308) (lf 3473689) (lf 3473689))) (node (node (lf 116560313417874) (lf 1116976278525575192) (lf 116560313417874) (lf 116560313417874)) (node (lf 8523341879) (lf 9150503894947532996662) (lf 8523341879) (lf 8523341879)) (node (lf 15101206689) (lf 7453178237092054122508) (lf 15101206689) (lf 15101206689)) (node (lf 3375461) (lf 1071984267951456326) (lf 3375461) (lf 3375461))) (node (node (lf 6375612447) (lf 117658214072406) (lf 6375612447) (lf 6375612447)) (node (lf 113813212455107) (lf 128655343616106) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962027) (lf 7674737329858134196246) (lf 131407411962027) (lf 131407411962027)) (lf 12080873483)) (node (node (lf 10847144912193109417990) (lf 963886880033259604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 123159329751244) (lf 9371981935014948159574) (lf 123159329751244) (lf 123159329751244)) (node (lf 16577650871) (lf 1044939578160955428) (lf 16577650871) (lf 16577650871)) (lf 1008922873824018516))))) (node (node (node (node (node (lf 286725) (lf 1144030862041055243) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 1053958872580833364) (lf 15503581351) (lf 15503581351)) (node (lf 123159329734800) (lf 1144031961552912470) (lf 123159329734800) (lf 123159329734800)) (node (lf 25233924214) (lf 972891879727824932) (lf 25233924214) (lf 25233924214))) (node (node (lf 1302673) (lf 1053936881006100504) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 1117004869854494796) (lf 7449468967) (lf 7449468967)) (node (lf 52232909905995) (lf 7674584199774221926408) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 15570763844) (lf 3293467) (lf 3293467))) (node (node (lf 30238650343447) (lf 12483657884) (lf 30238650343447) (lf 30238650343447)) (node (lf 140200551866543) (lf 8486457137089800208438) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778806339) (lf 7453205258689818394636) (lf 6778806339) (lf 6778806339)) (node (lf 3359079) (lf 1044957173300052048) (lf 3359079) (lf 3359079))) (node (node (lf 10805829787) (lf 1035951070067343456) (lf 10805829787) (lf 10805829787)) (node (lf 129207314784459) (lf 8265096220299510841420) (lf 129207314784459) (lf 129207314784459)) (node (lf 130857655943338) (lf 972891878788300822) (lf 130857655943338) (lf 130857655943338)) (lf 126454307012619))) (node (node (node (lf 873787397950750854) (lf 119854284357643) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15637815461) (lf 1026943871886327904) (lf 15637815461) (lf 15637815461)) (node (lf 8043744303020015894674) (lf 1026943867859796064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1720444884026638398) (lf 855775193229410342) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288473613) (lf 1144013271600185368) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 117659824685142) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 891813890416492552) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 127558248497246) (lf 3244337) (lf 3244337))) (node (node (lf 153933775577110) (lf 117659825045590) (lf 153933775577110) (lf 153933775577110)) (node (lf 5570617411) (lf 8486529194683838267446) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 909828289194442764) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3252619)) (node (node (lf 123705863954589) (lf 1144042958682570858) (lf 123705863954589) (lf 123705863954589)) (node (lf 12248998395249496195084) (lf 9150611993433217990732) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485231) (lf 936833390257668122) (lf 140203773485231) (lf 140203773485231)) (lf 116560312827911))) (node (node (node (lf 1677795333) (lf 1144039658134208523) (lf 1677795333) (lf 1677795333)) (node (lf 10994736874783047434250) (lf 1144050656337707128) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441748119) (lf 9150639029324633423974) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 1044939578563608618) (lf 3227907) (lf 3227907))) (node (node (lf 14027071633) (lf 8412670144302153367576) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 1035953270701211748) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245099727) (lf 999873890375729160) (lf 122610245099727) (lf 122610245099727)) (node (lf 3391821) (lf 999917877283504190) (lf 3391821) (lf 3391821))) (node (node (lf 119307817394313) (lf 1116992773615976502) (lf 119307817394313) (lf 119307817394313)) (node (lf 55531042021381) (lf 1053954475473846348) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805726957799) (lf 1071984264059142156) (lf 135805726957799) (lf 135805726957799)) (lf 3506559)) (node (node (lf 11208532131) (lf 139650057732222) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 8634058127770183745620) (lf 5302214727) (lf 5302214727)) (node (lf 811059) (lf 127555698163744) (lf 811059) (lf 811059)) (lf 139650057355275))) (node (node (node (lf 9887797105876965343236) (lf 918820096091717656) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292645) (lf 119859251150938) (lf 97318390292645) (lf 97318390292645)) (node (lf 136903762043093) (lf 8191029983444245594120) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 8191291214212866113584) (lf 3162383) (lf 3162383))) (node (node (lf 14295441555) (lf 1008889886931681304) (lf 14295441555) (lf 14295441555)) (node (lf 16711622809) (lf 954865387798429750) (lf 16711622809) (lf 16711622809)) (node (lf 1585320401457250336) (lf 999917873659625480) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473755) (lf 130856380121156) (lf 3473755) (lf 3473755))) (node (node (lf 8043492070650799079562) (lf 963886878959517780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294601) (lf 117660227338326) (lf 4765294601) (lf 4765294601)) (node (lf 15638257893) (lf 127555698081814) (lf 15638257893) (lf 15638257893)) (lf 963853892201398296)) (node (node (lf 12148121765) (lf 125356809224292) (lf 12148121765) (lf 12148121765)) (node (lf 7583965263) (lf 8412697199984778100822) (lf 7583965263) (lf 7583965263)) (node (lf 7986798647) (lf 8781587015776552484896) (lf 7986798647) (lf 7986798647)) (lf 139650460008459)))) (node (node (node (node (lf 548883) (lf 1035945571099918422) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 981902378054402134) (lf 11879637157) (lf 11879637157)) (node (lf 5704933395) (lf 9150593986731289870426) (lf 5704933395) (lf 5704933395)) (node (lf 16712130745) (lf 1071975469576732708) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433739) (lf 819754098428919832) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 1008922876843917396) (lf 16040468655) (lf 16040468655)) (node (lf 1558297154224209946) (lf 7305658325498614562824) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195173) (lf 118760544862278) (lf 3195173) (lf 3195173))) (node (node (lf 84023517546408279781031942) (lf 119858311430234) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 860289795624386718) (lf 8265105215404137693238) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772459235) (lf 828753600296828940) (lf 15772459235) (lf 15772459235)) (node (lf 3391851) (lf 130857454731374) (lf 3391851) (lf 3391851))) (node (node (lf 10671579287) (lf 1144037461124431968) (lf 10671579287) (lf 10671579287)) (node (lf 129207314768067) (lf 954875278705459276) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856929895) (lf 127557845565462) (lf 62129856929895) (lf 62129856929895)) (lf 112161729863756))) (node (node (node (lf 4630618117) (lf 1035951066443415563) (lf 4630618117) (lf 4630618117)) (node (lf 12416589961) (lf 1035953270164340836) (lf 12416589961) (lf 12416589961)) (node (lf 186922681647172) (lf 9371981940512506298464) (lf 186922681647172) (lf 186922681647172)) (node (lf 17114587327) (lf 936839987327434790) (lf 17114587327) (lf 17114587327))) (node (node (lf 5435957257) (lf 963872585039921176) (lf 5435957257) (lf 5435957257)) (node (lf 1378131176212152338) (lf 1026940573888315482) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 53332690034719) (lf 999900281473581064) (lf 53332690034719) (lf 53332690034719)) (node (lf 3350935) (lf 936853181466968126) (lf 3350935) (lf 3350935))) (node (node (lf 10805780631) (lf 126455918067814) (lf 10805780631) (lf 10805780631)) (node (lf 15235342531) (lf 9371972910223507357750) (lf 15235342531) (lf 15235342531)) (node (lf 127558718603428) (lf 7453340366678639755276) (lf 127558718603428) (lf 127558718603428)) (lf 3449251)) (node (node (lf 123705863938193) (lf 100067639132214) (lf 123705863938193) (lf 123705863938193)) (node (lf 114912724082829) (lf 9371999943915899535436) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712696787118) (lf 1044949473094664218) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 119858848161882))) (node (node (node (lf 83572548509830) (lf 1117019160485757030) (lf 83572548509830) (lf 83572548509830)) (node (lf 102815948431523) (lf 963870387895713846) (lf 102815948431523) (lf 102815948431523)) (node (lf 135804250415303) (lf 1117021358502314090) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 936849889374634032) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 9150539907251877609496) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287310998) (lf 1144039661758300260) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 140202699579599) (lf 7674737322161552801800) (lf 140202699579599) (lf 140202699579599)) (node (lf 3375445) (lf 1071984267414585406) (lf 3375445) (lf 3375445))) (node (node (lf 1270031589404983306) (lf 123157785837664) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6912925767) (lf 963886880972783700) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526599) (lf 972867689532129302) (lf 131407143526599) (lf 131407143526599)) (lf 117656804573195)) (node (node (lf 15235080355) (lf 963870387358842934) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 891800691847757856) (lf 2023635) (lf 2023635)) (lf 1008906378532012043))) (node (node (node (lf 95118293082253) (lf 1035913686403563544) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 128655344173162) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136903762043033) (lf 7305604282303086018568) (lf 136903762043033) (lf 136903762043033)) (node (lf 3326223) (lf 1071984266475061296) (lf 3326223) (lf 3326223))) (node (node (lf 12147990681) (lf 1026904285441196056) (lf 12147990681) (lf 12147990681)) (node (lf 12752216218) (lf 102266796113974) (lf 12752216218) (lf 12752216218)) (node (lf 123710025179297) (lf 1071984263790706696) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342687) (lf 8191291226307494019142) (lf 3342687) (lf 3342687))) (node (node (lf 88521223397517) (lf 1053958871507091540) (lf 88521223397517) (lf 88521223397517)) (node (lf 180324605132808) (lf 1053965470590124128) (lf 180324605132808) (lf 180324605132808)) (node (lf 1925227) (lf 972881983183503382) (lf 1925227) (lf 1925227)) (lf 1035911486239457304)) (node (node (lf 1026919682631049378) (lf 136351925502072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 62128917192781) (lf 9371927891819419615318) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130775) (lf 1071984265401319456) (lf 16712130775) (lf 16712130775)) (lf 981896874993221643)))) (node (node (node (node (lf 1335431) (lf 117655261069323) (lf 1335431) (lf 1335431)) (node (lf 12416589991) (lf 117659287814230) (lf 12416589991) (lf 12416589991)) (node (lf 14698586323) (lf 9371972930014716657754) (lf 14698586323) (lf 14698586323)) (node (lf 16711884985) (lf 101166210383910) (lf 16711884985) (lf 16711884985))) (node (node (lf 1695879) (lf 963869286505037848) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 116560313057364) (lf 12819226791) (lf 12819226791)) (node (lf 122610245066907) (lf 1044928581165465608) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 936859785516154954) (lf 3211559) (lf 3211559))) (node (node (lf 118209782210711) (lf 128654404452458) (lf 118209782210711) (lf 118209782210711)) (node (lf 1144019320927797406) (lf 963870383332311094) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504007363) (lf 7453250294686092181516) (lf 15504007363) (lf 15504007363)) (lf 3375473)) (node (node (lf 14966579351) (lf 1117018062383415396) (lf 14966579351) (lf 14966579351)) (node (lf 8634058123378647646346) (lf 8634040108973627719756) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826572574799) (lf 972865490777276442) (lf 69826572574799) (lf 69826572574799)) (lf 119858311258202))) (node (node (node (lf 188423) (lf 1117015861950873696) (lf 188423) (lf 188423)) (node (lf 828759099600830600) (lf 1144039661221429348) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14497259730) (lf 9372063005305799114848) (lf 14497259730) (lf 14497259730)) (node (lf 140203773386943) (lf 972886382303821862) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 9731940489) (lf 7822338305145354944536) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 1117012566435889242) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364418591) (lf 7305766411889671651336) (lf 69825364418591) (lf 69825364418591)) (node (lf 3227975) (lf 7674737351848366751806) (lf 3227975) (lf 3227975))) (node (node (lf 88520954929289) (lf 139650057601150) (lf 88520954929289) (lf 88520954929289)) (node (lf 6778560579) (lf 1053942375879884854) (lf 6778560579) (lf 6778560579)) (node (lf 56631493189671) (lf 972886380558991372) (lf 56631493189671) (lf 56631493189671)) (lf 3187075)) (node (node (lf 1008894837821505688) (lf 117659825176662) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 114362968260748) (lf 8265105231896812109908) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317723713616) (lf 7305703374689027883040) (lf 202317723713616) (lf 202317723713616)) (lf 126455917625355))) (node (node (node (lf 352267) (lf 128650377510923) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 1035927981933772854) (lf 129204361715875) (lf 129204361715875)) (node (lf 135804653068487) (lf 7674476113383164837896) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 972881984928333872) (lf 3211529) (lf 3211529))) (node (node (lf 1237139) (lf 8412679151501408124952) (lf 1237139) (lf 1237139)) (node (lf 101717107974297) (lf 1144040761269928038) (lf 101717107974297) (lf 101717107974297)) (node (lf 9371954918371161194654) (lf 8781541966586139164680) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3490133) (lf 127556636950596) (lf 3490133) (lf 3490133))) (node (node (lf 120407194837147) (lf 136351925371000) (lf 120407194837147) (lf 120407194837147)) (node (lf 127008023044291) (lf 1053958873520357460) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 828759098526138390) (lf 135805189808295) (lf 135805189808295)) (lf 128651921014795)) (node (node (lf 160531180961796) (lf 1053942379906416694) (lf 160531180961796) (lf 160531180961796)) (node (lf 16040730831) (lf 9371972926716181774420) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 7674737335355692335136) (lf 8523817079) (lf 8523817079)) (lf 117660227125259))) (node (node (node (lf 774704907479523466) (lf 1144000077460652056) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 96768634421388) (lf 954875283268862028) (lf 96768634421388) (lf 96768634421388)) (node (lf 136904298930329) (lf 828750301493461000) (lf 136904298930329) (lf 136904298930329)) (node (lf 3293463) (lf 999903583229689918) (lf 3293463) (lf 3293463))) (node (node (lf 98966516727954) (lf 1035911484695953432) (lf 98966516727954) (lf 98966516727954)) (node (lf 1564735) (lf 8486421108292781178934) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 828747003226963980) (lf 15101272273) (lf 15101272273)) (node (lf 3473761) (lf 127557845958726) (lf 3473761) (lf 3473761))) (node (node (lf 1302559) (lf 1026938373254447190) (lf 1302559) (lf 1302559)) (node (lf 58829979623499) (lf 1144039662160953444) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 999881586957123606) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1143997877296545816)) (node (node (lf 10846928735012479320070) (lf 112161729675340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 101553901350691461298487312) (lf 8634103164865969160278) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783927) (lf 118759605174308) (lf 17114783927) (lf 17114783927)) (lf 1053954470104891403)))) (node (node (node (node (lf 1597579) (lf 1008926169741606923) (lf 1597579) (lf 1597579)) (node (lf 15637880999) (lf 1053962171115716698) (lf 15637880999) (lf 15637880999)) (node (lf 14430134467) (lf 1144034160576168026) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 118759605190694) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 1035926880543096856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7583703087) (lf 1008923976355545174) (lf 7583703087) (lf 7583703087)) (node (lf 122060489244826) (lf 972874285662470152) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244331) (lf 1071971072872398928) (lf 3244331) (lf 3244331))) (node (node (lf 7896026205551489900678) (lf 100067639001142) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 401441) (lf 981884781841825846) (lf 401441) (lf 401441)) (node (lf 8634112179769926238370) (lf 7674638245168773726220) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3482023)) (node (node (lf 53328528744465) (lf 1117019161895043174) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535388921869) (lf 9150593979034708475980) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485287) (lf 891813891624452122) (lf 140203773485287) (lf 140203773485287)) (lf 136350985674872))) (node (node (node (lf 1237127) (lf 1035953267949748324) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230536) (lf 1117021361992040554) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12618104422856248672278) (lf 1053967664647323748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2040033) (lf 999917875672891430) (lf 2040033) (lf 2040033))) (node (node (lf 10805715081) (lf 9150503878454858579992) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 1053965470187470944) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025195727) (lf 8781505937789120135176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490121) (lf 1044946176975650878) (lf 3490121) (lf 3490121))) (node (node (lf 14563942553) (lf 1026920781068402742) (lf 14563942553) (lf 14563942553)) (node (lf 6778626117) (lf 1144014369366868022) (lf 6778626117) (lf 6778626117)) (node (lf 13208400242012121219110) (lf 8781559983183671934988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3383707)) (node (node (lf 1335331) (lf 126455918198886) (lf 1335331) (lf 1335331)) (node (lf 5436465227) (lf 963886876006727764) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 891813892027105312) (lf 974947) (lf 974947)) (lf 12080513035))) (node (node (node (lf 1400971) (lf 139646433361931) (lf 1400971) (lf 1400971)) (node (lf 8633859947400709554314) (lf 1144014372990861366) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9076770979996205891734) (lf 675614715459846152) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 127555160539184) (lf 3195149) (lf 3195149))) (node (node (lf 14161207443) (lf 8265123213309972791320) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 136351522422896) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 972891877848776712) (lf 1843297) (lf 1843297)) (node (lf 3490135) (lf 999913472794427460) (lf 3490135) (lf 3490135))) (node (node (lf 102815008776339) (lf 1053954473460580428) (lf 102815008776339) (lf 102815008776339)) (node (lf 1035945575395639430) (lf 1008923976758198358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076843046387410583718) (lf 891813891356016662) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 98966248153112)) (node (node (lf 12148056227) (lf 112162669690956) (lf 12148056227) (lf 12148056227)) (node (lf 14966972615) (lf 1053958868554301524) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 1044946174962384928) (lf 8523800679) (lf 8523800679)) (lf 125356808634379))) (node (node (node (lf 647179) (lf 954857689203769368) (lf 647179) (lf 647179)) (node (lf 7449485359) (lf 1026932877306921036) (lf 7449485359) (lf 7449485359)) (node (lf 1117012018962530456) (lf 972865489569316872) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3490073) (lf 111063023042628) (lf 3490073) (lf 3490073))) (node (node (lf 116560313417880) (lf 1143997876692451352) (lf 116560313417880) (lf 116560313417880)) (node (lf 8523341855) (lf 7896161326730020814902) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976446263456) (lf 7674539165976971395084) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391845) (lf 1044949476315889738) (lf 3391845) (lf 3391845))) (node (node (lf 2080595991) (lf 1117010365802020950) (lf 2080595991) (lf 2080595991)) (node (lf 120410416455883) (lf 1117021362931564650) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407411765419) (lf 972886381230080022) (lf 131407411765419) (lf 131407411765419)) (lf 12080873611)) (node (node (lf 11745419427) (lf 981901278542774356) (lf 11745419427) (lf 11745419427)) (node (lf 1008921229322190992) (lf 1053959968065929302) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372063017957162926262) (lf 936838887815807012) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1026937272333533268))))) (node (node (node (node (node (lf 286731) (lf 1008923973335646294) (lf 286731) (lf 286731)) (node (lf 15503646887) (lf 116559776186452) (lf 15503646887) (lf 15503646887)) (node (lf 1728595) (lf 9372062999808240975958) (lf 1728595) (lf 1728595)) (node (lf 3080313) (lf 1044949473765752868) (lf 3080313) (lf 3080313))) (node (node (lf 1433745) (lf 94568201453592) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1144026467618766924) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 972867688592605192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 130854232637508) (lf 3211553) (lf 3211553))) (node (node (lf 47832447000599) (lf 112161730035788) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551866527) (lf 8634031089679745056822) (lf 140200551866527) (lf 140200551866527)) (node (lf 6778806307) (lf 972865489837752332) (lf 6778806307) (lf 6778806307)) (node (lf 3424615) (lf 1071984268622544976) (lf 3424615) (lf 3424615))) (node (node (lf 10805829783) (lf 1053965468576858208) (lf 10805829783) (lf 10805829783)) (node (lf 120410416439491) (lf 8412670172889455689804) (lf 120410416439491) (lf 120410416439491)) (node (lf 129207784521898) (lf 8191291199919214952470) (lf 129207784521898) (lf 129207784521898)) (lf 128653330300939))) (node (node (node (lf 872488965) (lf 1144034160575987723) (lf 872488965) (lf 872488965)) (node (lf 12416491657) (lf 1053965469650600032) (lf 12416491657) (lf 12416491657)) (node (lf 1744981) (lf 9371972933313251541088) (lf 1744981) (lf 1744981)) (node (lf 17114783935) (lf 972881984257245222) (lf 17114783935) (lf 17114783935))) (node (node (lf 5435957261) (lf 837769596450029592) (lf 5435957261) (lf 5435957261)) (node (lf 97318457409680) (lf 1117010367412633686) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690034775) (lf 909828288926007304) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309875) (lf 1071978769453793374) (lf 3309875) (lf 3309875))) (node (node (lf 153933305790472) (lf 119858848301146) (lf 153933305790472) (lf 153933305790472)) (node (lf 6644359235) (lf 8634103147273783115830) (lf 6644359235) (lf 6644359235)) (node (lf 195719848296484) (lf 936849886958714892) (lf 195719848296484) (lf 195719848296484)) (lf 3375481)) (node (node (lf 123705863954585) (lf 136349911810160) (lf 123705863954585) (lf 123705863954585)) (node (lf 1495239061920104460) (lf 9371972922318135263308) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1144045712696983758) (lf 127553684144154) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 116560312827915))) (node (node (node (lf 1677860873) (lf 1144039659006836836) (lf 1677860873) (lf 1677860873)) (node (lf 10994736874783047434250) (lf 102266796671030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 122610110881991) (lf 1117019159479058534) (lf 122610110881991) (lf 122610110881991)) (node (lf 3318163) (lf 1044946175633473578) (lf 3318163) (lf 3318163))) (node (node (lf 14027202705) (lf 8486457120597125791768) (lf 14027202705) (lf 14027202705)) (node (lf 135802505339063) (lf 1053967669210726500) (lf 135802505339063) (lf 135802505339063)) (node (lf 140202699612375) (lf 127552476184584) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457357) (lf 127557845893182) (lf 3457357) (lf 3457357))) (node (node (lf 119309428072601) (lf 112162669559884) (lf 119309428072601) (lf 119309428072601)) (node (lf 1630279) (lf 112162669199436) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 828750302432985110) (lf 131407277777095) (lf 131407277777095)) (lf 83571943604235)) (node (node (lf 11476967587) (lf 102266796605494) (lf 11476967587) (lf 11476967587)) (node (lf 6375989323) (lf 981901274516242516) (lf 6375989323) (lf 6375989323)) (node (lf 679987) (lf 1071957877122252832) (lf 679987) (lf 679987)) (lf 954863185621057590))) (node (node (node (lf 9887797105876965343236) (lf 954848893110747160) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318390292621) (lf 123157786034272) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441764505) (lf 1044917586049024008) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211535) (lf 999917876343980080) (lf 3211535) (lf 3211535))) (node (node (lf 12147990675) (lf 9371954879332323426328) (lf 12147990675) (lf 12147990675)) (node (lf 1116994424628740248) (lf 963872587053187126) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 193520556703776) (lf 127557845450760) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490139) (lf 127558247759940) (lf 3490139) (lf 3490139))) (node (node (lf 8043618172539944263818) (lf 1008922875233304660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5436399625) (lf 1144031965579558998) (lf 5436399625) (lf 5436399625)) (node (lf 16712016103) (lf 1071957876451164182) (lf 16712016103) (lf 16712016103)) (lf 981868290710913048)) (node (node (lf 15369347237) (lf 126456320852070) (lf 15369347237) (lf 15369347237)) (node (lf 62128917192783) (lf 8634058128869695373398) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 999917875270238240) (lf 7986667575) (lf 7986667575)) (lf 139650460115070)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035945568885194763) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 1026938374328189014) (lf 12416508069) (lf 12416508069)) (node (lf 6107619411) (lf 8486529214475047567450) (lf 6107619411) (lf 6107619411)) (node (lf 136905775456473) (lf 1071984265669754916) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1695883) (lf 102266662223896) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1026937275353432148) (lf 11745452199) (lf 11745452199)) (node (lf 1558295504352788506) (lf 7674593206973476683784) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227941) (lf 999907981276201030) (lf 3227941) (lf 3227941))) (node (node (lf 100615985504407) (lf 123156846313568) (lf 100615985504407) (lf 100615985504407)) (node (lf 1144019321196298414) (lf 8412679167994082541622) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15369789635) (lf 7453232280287582666764) (lf 15369789635) (lf 15369789635)) (node (lf 3441003) (lf 1071984269562069086) (lf 3441003) (lf 3441003))) (node (node (lf 12819095707) (lf 1035953269090599012) (lf 12819095707) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 9150539935839179931724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826572574827) (lf 1071975468637208598) (lf 69826572574827) (lf 69826572574827)) (lf 116559775956999))) (node (node (node (lf 4630814725) (lf 1053965465221333003) (lf 4630814725) (lf 4630814725)) (node (lf 15637881009) (lf 1053967668673855588) (lf 15637881009) (lf 15637881009)) (node (lf 186922681647172) (lf 1053965465624068192) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204310388959) (lf 118758396428326) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3288604689) (lf 1026922979823222808) (lf 3288604689) (lf 3288604689)) (node (lf 12416622757) (lf 1035947773143072858) (lf 12416622757) (lf 12416622757)) (node (lf 69825498701911) (lf 127555697967112) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522881) (lf 118760007041086) (lf 3522881) (lf 3522881))) (node (node (lf 10268893321) (lf 128654941323370) (lf 10268893321) (lf 10268893321)) (node (lf 14161633475) (lf 8634112154473037873206) (lf 14161633475) (lf 14161633475)) (node (lf 15369781412) (lf 972881982512414732) (lf 15369781412) (lf 15369781412)) (lf 3473785)) (node (node (lf 123705863905425) (lf 12483723436) (lf 123705863905425) (lf 123705863905425)) (node (lf 13960323274) (lf 1117004865827897420) (lf 13960323274) (lf 13960323274)) (node (lf 1144045712428351662) (lf 972867690203217952) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 123157383045216))) (node (node (node (lf 1138699) (lf 1117019159478976523) (lf 1138699) (lf 1138699)) (node (lf 129204227498147) (lf 981884786405228598) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311441649815) (lf 9372063010803357253738) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 118759605272624) (lf 3514795) (lf 3514795))) (node (node (lf 3422740499) (lf 9371900836136794882072) (lf 3422740499) (lf 3422740499)) (node (lf 1107986675685179542) (lf 1053968768722354278) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 140202699579551) (lf 972886380290555912) (lf 140202699579551) (lf 140202699579551)) (node (lf 3391829) (lf 936857579513495620) (lf 3391829) (lf 3391829))) (node (node (lf 10404368998033136959498) (lf 125356809093220) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821735768159698950) (lf 1008922877246570580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 828753600967917590) (lf 127008828350631) (lf 127008828350631)) (lf 119855827861515)) (node (node (lf 15235113123) (lf 981884785868357686) (lf 15235113123) (lf 15235113123)) (node (lf 14027448523) (lf 8634103163766457532500) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 936836688792551456) (lf 1859795) (lf 1859795)) (lf 1035927978913873974))) (node (node (node (lf 112710479126669) (lf 1053928084913078296) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768634470564) (lf 12483723376) (lf 96768634470564) (lf 96768634470564)) (node (lf 136904298930389) (lf 7674539163777948139528) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162391) (lf 104465953226814) (lf 3162391) (lf 3162391))) (node (node (lf 14295474329) (lf 9150611964845915668504) (lf 14295474329) (lf 14295474329)) (node (lf 104466155389082) (lf 1116994974384062518) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321425) (lf 972859992279531532) (lf 15101321425) (lf 15101321425)) (node (lf 3375457) (lf 1044949476047454278) (lf 3375457) (lf 3375457))) (node (node (lf 10537361549) (lf 116558702444628) (lf 10537361549) (lf 10537361549)) (node (lf 180325276237832) (lf 1053967669613379684) (lf 180325276237832) (lf 180325276237832)) (node (lf 61030076604459) (lf 891795194289618966) (lf 61030076604459) (lf 61030076604459)) (lf 1035911484024225803)) (node (node (lf 1368103) (lf 139650460385406) (lf 1368103) (lf 1368103)) (node (lf 7584096337) (lf 8412724221582542372950) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 828753601907441700) (lf 16712130743) (lf 16712130743)) (lf 1008918473160097803)))) (node (node (node (node (lf 1597575) (lf 1117010364392734806) (lf 1597575) (lf 1597575)) (node (lf 11879637129) (lf 1117010366875762774) (lf 11879637129) (lf 11879637129)) (node (lf 14295916739) (lf 8634112174264247173210) (lf 14295916739) (lf 14295916739)) (node (lf 136904835801273) (lf 891813892429758502) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1433759) (lf 981883685014552600) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 1117009267901005908) (lf 16040452263) (lf 16040452263)) (node (lf 122610245001371) (lf 792708305771692040) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 118761215950928) (lf 3227943) (lf 3227943))) (node (node (lf 6715326495144419672198) (lf 11544002672) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516145) (lf 9150548930943806783542) (lf 516145) (lf 516145)) (node (lf 15504007331) (lf 972870987395973132) (lf 15504007331) (lf 15504007331)) (lf 3408241)) (node (node (lf 14966841503) (lf 1144039660147687524) (lf 14966841503) (lf 14966841503)) (node (lf 8634058124478159274122) (lf 9150548943038434689100) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574767) (lf 7674611231267590848538) (lf 69826572574767) (lf 69826572574767)) (lf 119858310889483))) (node (node (node (lf 319495) (lf 1144037459715145824) (lf 319495) (lf 319495)) (node (lf 1044936280432230564) (lf 126455380836454) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1761367) (lf 8634112179761805312100) (lf 1761367) (lf 1761367)) (node (lf 1148553160883421374) (lf 972891879862042662) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10805715085) (lf 8265060162915189489688) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1144034164200161370) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 7674701293364533772296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293511) (lf 972886383914434622) (lf 3293511) (lf 3293511))) (node (node (lf 119307280507017) (lf 102266796474422) (lf 119307280507017) (lf 119307280507017)) (node (lf 55530505150531) (lf 9150639002936354357302) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808136231) (lf 7674755338759085572108) (lf 61029808136231) (lf 61029808136231)) (lf 3219847)) (node (node (lf 1008894837821505680) (lf 119858848432218) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13758972044) (lf 8412679184486756958292) (lf 13758972044) (lf 13758972044)) (node (lf 202317723713584) (lf 972874287273082912) (lf 202317723713584) (lf 202317723713584)) (lf 128654940913671))) (node (node (node (lf 614411) (lf 1117021359777448042) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 1053942380443287606) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571270) (lf 972854494452875272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227913) (lf 891809487940780080) (lf 3227913) (lf 3227913))) (node (node (lf 1269907) (lf 963853890657894424) (lf 1269907) (lf 1269907)) (node (lf 136901614297269) (lf 128654940962922) (lf 136901614297269) (lf 136901614297269)) (node (lf 9371954918371161129118) (lf 7674755336560062316552) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3539285) (lf 118760812396612) (lf 3539285) (lf 3539285))) (node (node (lf 102814874558611) (lf 1008918477186793548) (lf 102814874558611) (lf 102814874558611)) (node (lf 127008023109831) (lf 116560715710548) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870068535266394310) (lf 972874286601994262) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 9060614155)) (node (node (lf 1315106069256880132) (lf 100067101769782) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893198023) (lf 8634112170965712289876) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 972886381901168672) (lf 8121147495) (lf 8121147495)) (lf 119859250413579))) (node (node (node (lf 918820095555379338) (lf 98967590469656) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1433647) (lf 963882482523619404) (lf 1433647) (lf 1433647)) (node (lf 1117015867454570708) (lf 720650711733633032) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326231) (lf 127556101013566) (lf 3326231) (lf 3326231))) (node (node (lf 116558702772370) (lf 9371981900930087698456) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228309039) (lf 8633995060882726027318) (lf 4228309039) (lf 4228309039)) (node (lf 123709622460577) (lf 693631312992616460) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490145) (lf 1071975471858434118) (lf 3490145) (lf 3490145))) (node (node (lf 2214846491) (lf 1035945572509204566) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 1117019163908309094) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1630361895557480490) (lf 127553415708694) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 11544002699)) (node (node (lf 10847144907794593103878) (lf 1117004869317623884) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 123709085573325) (lf 1026938370301657174) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781975) (lf 855774093717782564) (lf 16577781975) (lf 16577781975)) (lf 112157702848523)))) (node (node (node (node (lf 1335443) (lf 1026940568519524363) (lf 1335443) (lf 1335443)) (node (lf 15637733513) (lf 119858311069786) (lf 15637733513) (lf 15637733513)) (node (lf 14430134419) (lf 9372063002007264231514) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 999900283486847014) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187857) (lf 1053941279052611608) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 1026938374865059926) (lf 7583703057) (lf 7583703057)) (node (lf 122060489179290) (lf 1044931879700398088) (lf 122060489179290) (lf 122060489179290)) (node (lf 3309867) (lf 122060287705182) (lf 3309867) (lf 3309867))) (node (node (lf 7896026205551422750854) (lf 12483723420) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926021586976) (lf 9150566945342316298294) (lf 175926021586976) (lf 175926021586976)) (node (lf 1876069) (lf 855785093665898508) (lf 1876069) (lf 1876069)) (lf 3506545)) (node (node (lf 6509830169) (lf 1144040759659315302) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 8486529206778466173004) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 936849887898239002) (lf 131407411994831) (lf 131407411994831)) (lf 136350985707640))) (node (node (node (lf 1368199) (lf 1053967664244621323) (lf 1368199) (lf 1368199)) (node (lf 1044936280432214152) (lf 1144042959756312682) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12618104419007622332438) (lf 9371999957110039068772) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17047683296) (lf 127557845696550) (lf 17047683296) (lf 17047683296))) (node (node (lf 11879456905) (lf 7896161310237346398232) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 123157382824032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140202833862875) (lf 891787497708224520) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162443) (lf 972891881472655422) (lf 3162443) (lf 3162443))) (node (node (lf 12416393353) (lf 1035927980323160118) (lf 12416393353) (lf 12416393353)) (node (lf 6778691653) (lf 9372062982216054931510) (lf 6778691653) (lf 6778691653)) (node (lf 13208400238163494748198) (lf 972891878117212172) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408255)) (node (node (lf 2617548835) (lf 128654941454442) (lf 2617548835) (lf 2617548835)) (node (lf 5436465223) (lf 9371909876321398472788) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 936849888300892192) (lf 974931) (lf 974931)) (lf 12080734320))) (node (node (node (lf 1663115) (lf 94568470216728) (lf 1663115) (lf 1663115)) (node (lf 8633913991695816810634) (lf 112162669756492) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 9076798002144061472918) (lf 7305586267904576503816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 7674737344151785357360) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 8412697165899917639704) (lf 14161240211) (lf 14161240211)) (node (lf 12416622745) (lf 139650057355376) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 8191291192222633558024) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359067) (lf 127557308121156) (lf 3359067) (lf 3359067))) (node (node (lf 120409073901723) (lf 112160655933516) (lf 120409073901723) (lf 120409073901723)) (node (lf 1035945575865442438) (lf 1026938375267713110) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076870068535266164902) (lf 936849887629803542) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 819738704125280280)) (node (node (lf 15369281699) (lf 116560716202068) (lf 15369281699) (lf 15369281699)) (node (lf 16040714439) (lf 9371999948313946046548) (lf 16040714439) (lf 16040714439)) (node (lf 8523800663) (lf 972891879459389472) (lf 8523800663) (lf 8523800663)) (lf 126456320278539))) (node (node (node (lf 81605370723245044590002182) (lf 963864888458526744) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 1035940076561678412) (lf 3154468903) (lf 3154468903)) (node (lf 1117015867454570648) (lf 1044923083607244808) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3522841) (lf 114361557975108) (lf 3522841) (lf 3522841))) (node (node (lf 1237015) (lf 9372062965723380514840) (lf 1237015) (lf 1237015)) (node (lf 105015911309487) (lf 8043735279319965663286) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859683) (lf 972862191302819852) (lf 1859683) (lf 1859683)) (node (lf 3424613) (lf 999917878491463760) (lf 3424613) (lf 3424613))) (node (node (lf 4228112407) (lf 1008926173768187994) (lf 4228112407) (lf 4228112407)) (node (lf 129206509478091) (lf 136351925076080) (lf 129206509478091) (lf 129206509478091)) (node (lf 129207851638955) (lf 8191246163922941165590) (lf 129207851638955) (lf 129207851638955)) (lf 12483526795)) (node (node (lf 12282290339) (lf 1008922876307046484) (lf 12282290339) (lf 12282290339)) (node (lf 114912791199888) (lf 9150639020528540401750) (lf 114912791199888) (lf 114912791199888)) (node (lf 2039929) (lf 118758262210596) (lf 2039929) (lf 2039929)) (lf 1035944469373550603))))) (node (node (node (node (node (lf 548875) (lf 1008923970718318603) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1117009267364134996) (lf 127005875298467) (lf 127005875298467)) (node (lf 5839167571) (lf 8412724223781565628506) (lf 5839167571) (lf 5839167571)) (node (lf 16712130793) (lf 999917875538673700) (lf 16712130793) (lf 16712130793))) (node (node (lf 1695889) (lf 1116987275789402136) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 963886880570130516) (lf 11879702695) (lf 11879702695)) (node (lf 1558297154224275530) (lf 828753600028393480) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244321) (lf 909835988728627270) (lf 3244321) (lf 3244321))) (node (node (lf 84022336846697872777953286) (lf 116559776546900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 140200551833775) (lf 954863184077553718) (lf 140200551833775) (lf 140200551833775)) (node (lf 7181492323) (lf 1044923083875680268) (lf 7181492323) (lf 7181492323)) (node (lf 3457383) (lf 127558248759390) (lf 3457383) (lf 3457383))) (node (node (lf 12819112095) (lf 123155772211296) (lf 12819112095) (lf 12819112095)) (node (lf 129206509461699) (lf 8486457149184428113996) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071985919098699946) (lf 1044949472826228758) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 10470088816))) (node (node (node (lf 2483101701) (lf 1026943869403299936) (lf 2483101701) (lf 2483101701)) (node (lf 15637880997) (lf 123156845953120) (lf 15637880997) (lf 15637880997)) (node (lf 186922681647172) (lf 8634112177562782056544) (lf 186922681647172) (lf 186922681647172)) (node (lf 17114718431) (lf 1044939578295173158) (lf 17114718431) (lf 17114718431))) (node (node (lf 2214731785) (lf 7822239225953552613400) (lf 2214731785) (lf 2214731785)) (node (lf 3691405347) (lf 1144031965176905814) (lf 3691405347) (lf 3691405347)) (node (lf 53332690034767) (lf 936849886690279432) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359031) (lf 130857454469230) (lf 3359031) (lf 3359031))) (node (node (lf 1261025489527685128) (lf 123157383184480) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13624729795) (lf 1026920778115612726) (lf 13624729795) (lf 13624729795)) (node (lf 15571132642) (lf 118759604977676) (lf 15571132642) (lf 15571132642)) (lf 3408249)) (node (node (lf 88521223381137) (lf 139648446742640) (lf 88521223381137) (lf 88521223381137)) (node (lf 1495237412451287052) (lf 8634112166567665778764) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144045712696983726) (lf 7674755346455666966554) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117659824472075))) (node (node (node (lf 9739988966106397196292) (lf 1053968763756265483) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816082665643) (lf 918834391621926966) (lf 102816082665643) (lf 102816082665643)) (node (lf 135804653084887) (lf 1144040757645934694) (lf 135804653084887) (lf 135804653084887)) (node (lf 3350935) (lf 127557845729322) (lf 3350935) (lf 3350935))) (node (node (lf 7674638256168252833928) (lf 8634031073187070640152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322647) (lf 125356406079588) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245099679) (lf 1071931485487398920) (lf 122610245099679) (lf 122610245099679)) (node (lf 3490125) (lf 1071975471321563198) (lf 3490125) (lf 3490125))) (node (node (lf 7969822190145161576584) (lf 116560716070996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6912794691) (lf 1117004870257147980) (lf 6912794691) (lf 6912794691)) (node (lf 135805324288199) (lf 972865490508840982) (lf 135805324288199) (lf 135805324288199)) (lf 10470088715)) (node (node (lf 15235063971) (lf 918834391085056054) (lf 15235063971) (lf 15235063971)) (node (lf 6375989319) (lf 8412724220483030745172) (lf 6375989319) (lf 6375989319)) (node (lf 1666396739890462770) (lf 972881983854592032) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 963870384875814966))) (node (node (node (lf 1207006482650996746) (lf 981870490875019288) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 95119232770189) (lf 125356809289828) (lf 95119232770189) (lf 95119232770189)) (node (lf 136904298930391) (lf 8781325793804024987656) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 127557845778480) (lf 3244303) (lf 3244303))) (node (node (lf 14295474323) (lf 8486529178191163850776) (lf 14295474323) (lf 14295474323)) (node (lf 105015911211163) (lf 1026922981836488758) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179345) (lf 1071975467697684488) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162463) (lf 130857453862980) (lf 3162463) (lf 3162463))) (node (node (lf 8043618172539877081226) (lf 1026937273742819412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5436383241) (lf 1026943872825852000) (lf 5436383241) (lf 5436383241)) (node (lf 16712016101) (lf 855766397136388118) (lf 16712016101) (lf 16712016101)) (lf 1008889888475185176)) (node (node (lf 15369412773) (lf 128655344107626) (lf 15369412773) (lf 15369412773)) (node (lf 6510223437) (lf 981902374027870294) (lf 6510223437) (lf 6510223437)) (node (lf 17114800375) (lf 127557845647392) (lf 17114800375) (lf 17114800375)) (lf 954875280248963148)))) (node (node (node (node (lf 1138823) (lf 1053959967663112203) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 1035945573582946390) (lf 11208532105) (lf 11208532105)) (node (lf 6107586579) (lf 8634103167064992415834) (lf 6107586579) (lf 6107586579)) (node (lf 16712016089) (lf 828755801064947750) (lf 16712016089) (lf 16712016089))) (node (node (lf 1302663) (lf 918833290231250968) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 1035944474608189524) (lf 12819226795) (lf 12819226795)) (node (lf 12765570287405265141786) (lf 972868788104249352) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309861) (lf 127556637884486) (lf 3309861) (lf 3309861))) (node (node (lf 118209782161559) (lf 125355869569124) (lf 118209782161559) (lf 118209782161559)) (node (lf 1144019321196298398) (lf 8486466144289054965814) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15369789603) (lf 1044926382410612748) (lf 15369789603) (lf 15369789603)) (lf 3457387)) (node (node (lf 14966579355) (lf 1053967667600113764) (lf 14966579355) (lf 14966579355)) (node (lf 8634004080183119200394) (lf 9371900864724097204300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574823) (lf 1044957169407737878) (lf 69826572574823) (lf 69826572574823)) (lf 117659288002646))) (node (node (node (lf 1105927) (lf 123154362925152) (lf 1105927) (lf 1105927)) (node (lf 15637815433) (lf 125355869208676) (lf 15637815433) (lf 15637815433)) (node (lf 22817710148) (lf 1117015860944175200) (lf 22817710148) (lf 22817710148)) (node (lf 140204310388927) (lf 127554489450534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5436088337) (lf 1053944577587494936) (lf 5436088337) (lf 5436088337)) (node (lf 12349513892) (lf 1053962171652587610) (lf 12349513892) (lf 12349513892)) (node (lf 69825364451415) (lf 1071957875511640072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 127556100063294) (lf 3547567) (lf 3547567))) (node (node (lf 12416393367) (lf 12080873584) (lf 12416393367) (lf 12416393367)) (node (lf 15235375299) (lf 1035927977370370102) (lf 15235375299) (lf 15235375299)) (node (lf 15571132580) (lf 1044939576550342668) (lf 15571132580) (lf 15571132580)) (lf 3506553)) (node (node (lf 725166411895472272) (lf 112162267037772) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114362968260748) (lf 1144026463994773580) (lf 114362968260748) (lf 114362968260748)) (node (lf 9372022478413690945710) (lf 828753601639006240) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 125356405981195))) (node (node (node (lf 106507) (lf 1144040758250029158) (lf 106507) (lf 106507)) (node (lf 129205167038635) (lf 1008906384169500726) (lf 129205167038635) (lf 129205167038635)) (node (lf 122609976631495) (lf 1144050653250650224) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 127555698294832) (lf 3383707) (lf 3383707))) (node (node (lf 5570224147) (lf 8043744270026546003992) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220062870) (lf 126455917707366) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9371954918371161194702) (lf 8191246156226359771144) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3424597) (lf 118760543928388) (lf 3424597) (lf 3424597))) (node (node (lf 87421711769747) (lf 128655343976554) (lf 87421711769747) (lf 87421711769747)) (node (lf 118211393151171) (lf 1026937275756085332) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 972868789043773462) (lf 135805726941383) (lf 135805726941383)) (lf 123154362793995)) (node (node (lf 1017906985415508131) (lf 1008906383632629814) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14027448519) (lf 1026937270790029396) (lf 14027448519) (lf 14027448519)) (node (lf 16510632146) (lf 118757993775136) (lf 16510632146) (lf 16510632146)) (lf 100063074762763))) (node (node (node (lf 112711552868493) (lf 85772108431384) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634470540) (lf 136351925567608) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709622493337) (lf 972862191034384392) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211543) (lf 891817192172601406) (lf 3211543) (lf 3211543))) (node (node (lf 14295670937) (lf 9371972893730832941080) (lf 14295670937) (lf 14295670937)) (node (lf 12550750362) (lf 7822338321638029361206) (lf 12550750362) (lf 12550750362)) (node (lf 123710025113761) (lf 1044917586317459468) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408225) (lf 8781587036667273412678) (lf 3408225) (lf 3408225))) (node (node (lf 10805813389) (lf 1117009266290393172) (lf 10805813389) (lf 10805813389)) (node (lf 180325276221448) (lf 125356808732772) (lf 180325276221448) (lf 180325276221448)) (node (lf 1630363545429098570) (lf 936831191234412566) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 83571944325144)) (node (node (lf 56628540137507) (lf 981896880496263244) (lf 56628540137507) (lf 56628540137507)) (node (lf 7583965201) (lf 1008923971792142422) (lf 7583965201) (lf 7583965201)) (node (lf 17114783975) (lf 101166076166180) (lf 17114783975) (lf 17114783975)) (lf 1026932874287022156)))) (node (node (node (node (lf 1204363) (lf 1144031962157006934) (lf 1204363) (lf 1204363)) (node (lf 15637815463) (lf 1008926174841929818) (lf 15637815463) (lf 15637815463)) (node (lf 14295916691) (lf 1053962167089184858) (lf 14295916691) (lf 14295916691)) (node (lf 1121531562716496056) (lf 909828290939273254) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1695903) (lf 1008905282778824728) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 1144030865665278036) (lf 16040583343) (lf 16040583343)) (node (lf 120410684874907) (lf 7305703361494888349704) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 999913478834339920) (lf 3309863) (lf 3309863))) (node (node (lf 7895918115861830975622) (lf 136350985846904) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516129) (lf 9371909859828724056118) (lf 516129) (lf 516129)) (node (lf 15772442819) (lf 828759097855049740) (lf 15772442819) (lf 15772442819)) (lf 3441009)) (node (node (lf 1318945) (lf 1053968767111741542) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 981896876469731404) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1044928582373425178) (lf 69826438324327) (lf 69826438324327)) (lf 126455380754443))) (node (node (node (lf 581639) (lf 1144037459110920203) (lf 581639) (lf 581639)) (node (lf 1044931881714614408) (lf 1117019162968784998) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 52232641372183) (lf 1035953266137808996) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089209) (lf 8191291208715307974694) (lf 2089209) (lf 2089209))) (node (node (lf 11879456909) (lf 8412634115505134338072) (lf 11879456909) (lf 11879456909)) (node (lf 65424633159703) (lf 1026943872423198816) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658228184424395685918) (lf 972881982243979272) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408201) (lf 8191246185913173721150) (lf 3408201) (lf 3408201))) (node (node (lf 10805780617) (lf 918834390011314230) (lf 10805780617) (lf 10805780617)) (node (lf 55531042021443) (lf 9371999931821271629878) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427854647335) (lf 8191264172823892541452) (lf 65427854647335) (lf 65427854647335)) (lf 3416479)) (node (node (lf 1008894837821472912) (lf 123157383315552) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13960323212) (lf 8486466160781729382484) (lf 13960323212) (lf 13960323212)) (node (lf 1657386792661942320) (lf 855785095008075808) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 128654940913675))) (node (node (node (lf 1155211) (lf 136348502524016) (lf 1155211) (lf 1155211)) (node (lf 129205167022243) (lf 100067638640694) (lf 129205167022243) (lf 129205167022243)) (node (lf 8191327264458147414166) (lf 5903633718300100444168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 936845484885573680) (lf 3293449) (lf 3293449))) (node (node (lf 1728659) (lf 9150548914451132366872) (lf 1728659) (lf 1728659)) (node (lf 12416639129) (lf 1117021362528911466) (lf 12416639129) (lf 12416639129)) (node (lf 9371954918370892693662) (lf 972888579313844232) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3359063) (lf 127556905418820) (lf 3359063) (lf 3359063))) (node (node (lf 120407060603027) (lf 1026932875696308300) (lf 120407060603027) (lf 120407060603027)) (node (lf 963883583311200390) (lf 1117009268303659092) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394278) (lf 855785094336987158) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 136348502523915)) (node (node (lf 160535408844804) (lf 1116992774689718326) (lf 160535408844804) (lf 160535408844804)) (node (lf 14966972619) (lf 1035944470044786772) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 8191246169420499304480) (lf 8121147479) (lf 8121147479)) (lf 119859250815066))) (node (node (node (lf 918828891648401546) (lf 102266125352984) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719403) (lf 981896881033134156) (lf 3288719403) (lf 3288719403)) (node (lf 1008925627905638552) (lf 7305631303900850290696) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3424537) (lf 1071961177267748926) (lf 3424537) (lf 3424537))) (node (node (lf 116560313385106) (lf 9150638986443679940632) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228309023) (lf 918834387058524214) (lf 4228309023) (lf 4228309023)) (node (lf 15101272225) (lf 7305604284502109274124) (lf 15101272225) (lf 15101272225)) (node (lf 3514795) (lf 1044957172628963398) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 1053959971018719318) (lf 2214846487) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 1144040761672581222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411962059) (lf 1071939182068793366) (lf 131407411962059) (lf 131407411962059)) (lf 12080873607)) (node (node (lf 10847144912192639614982) (lf 1144026467081896012) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 123709085556881) (lf 8634112172065223917654) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 972881984123027492) (lf 16577781943) (lf 16577781943)) (lf 1144026463994478603)))) (node (node (node (node (lf 1597587) (lf 1035947767908483083) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 1117012565899018330) (lf 12416589989) (lf 12416589989)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 127555698212902) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1140957193) (lf 98966247964696) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862660497424) (lf 1035945574119817302) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 120410617757850) (lf 855785093397463048) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178801) (lf 15571026104) (lf 3178801) (lf 3178801))) (node (node (lf 1253401) (lf 112162266906700) (lf 1253401) (lf 1253401)) (node (lf 4765294659) (lf 9371927874227233570870) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542276) (lf 101164465553420) (lf 195719848542276) (lf 195719848542276)) (lf 3359091)) (node (node (lf 10625756950164884619280) (lf 128653330350186) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388872717) (lf 8634103159368411021388) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 118759605092378) (lf 131407411994799) (lf 131407411994799)) (lf 12483723275))) (node (node (node (lf 1630343) (lf 125351842578443) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 136350985551984) (lf 1400875) (lf 1400875)) (node (lf 122610110882003) (lf 1144039658134306916) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 1044957170481479718) (lf 3162371) (lf 3162371))) (node (node (lf 14026940553) (lf 8043735262827291246616) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503480342) (lf 1117015864970772576) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123710025195679) (lf 936823494653018120) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195211) (lf 1044949475510583358) (lf 3195211) (lf 3195211))) (node (node (lf 14563877001) (lf 1053942378832674870) (lf 14563877001) (lf 14563877001)) (node (lf 6778560517) (lf 954875283671515212) (lf 6778560517) (lf 6778560517)) (node (lf 131407277777123) (lf 127557845483532) (lf 131407277777123) (lf 131407277777123)) (lf 3441023)) (node (node (lf 2885984291) (lf 12081004656) (lf 2885984291) (lf 2885984291)) (node (lf 6376005711) (lf 8265123246295321624660) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 118759605141536) (lf 974899) (lf 974899)) (lf 136351522422795))) (node (node (node (lf 1155085) (lf 98966516727832) (lf 1155085) (lf 1155085)) (node (lf 8633913990596238000266) (lf 116560716267604) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798001593970114710) (lf 7674521149379438624776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 972886382974910512) (lf 3293453) (lf 3293453))) (node (node (lf 10537345171) (lf 9150566928849641881624) (lf 10537345171) (lf 10537345171)) (node (lf 16711622837) (lf 1144050656874578040) (lf 16711622837) (lf 16711622837)) (node (lf 193520556818512) (lf 1044949471886704648) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391835) (lf 122060286967876) (lf 3391835) (lf 3391835))) (node (node (lf 120409073868947) (lf 1117004868243882060) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466157489704943750) (lf 1035945574522470486) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 118759605059606) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 102264783069208)) (node (node (lf 125905692565667) (lf 117660227829846) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1117009263874408532) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 8191291205416773091360) (lf 8523800631) (lf 8523800631)) (lf 128655343566859))) (node (node (node (lf 1187979) (lf 981879286968041496) (lf 1187979) (lf 1187979)) (node (lf 7449468971) (lf 1053954475071193164) (lf 7449468971) (lf 7449468971)) (node (lf 1117015867454554264) (lf 738665110243147784) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3195163) (lf 14497022020) (lf 3195163) (lf 3195163))) (node (node (lf 30238247673875) (lf 12081004700) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911309471) (lf 8265096208204882935862) (lf 105015911309471) (lf 105015911309471)) (node (lf 6913040483) (lf 1044919785340747788) (lf 6913040483) (lf 6913040483)) (node (lf 3457381) (lf 127557846040656) (lf 3457381) (lf 3457381))) (node (node (lf 6375596055) (lf 1053962170041974874) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 1144050657277231224) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857656139978) (lf 1044943975268007958) (lf 130857656139978) (lf 130857656139978)) (lf 117658214260822)) (node (node (lf 15503515811) (lf 1026937274816561236) (lf 15503515811) (lf 15503515811)) (node (lf 1008921229322190992) (lf 9371999949413457674326) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 25233924214) (lf 7674737337554715590692) (lf 25233924214) (lf 25233924214)) (lf 116555749425163))))))
set_option maxRecDepth 524288 in
private def p31698 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a5a0fcc03503f11c1e0bb871888af115c22c4705807e3f7a32bc1770cad019602780648e0709f47d940478062011a0a5c051029507ce01a81f280d3013c034414d80a20532030c04f00c10dde02a8376869b00dc1a641f7806a07da085c033021504260198108820f00cc083437580aa0dd2031c04f00c5019e02780668dfb0fac1d0424580a6091237bc72b0e091b6639586d88cef1cac33b46c38e561bf235ec7370d850036391800c8d1b1c8c34646638e66198a31fc7330c7d1abe39986bc8d5b1abc356467d8d5e19f237ac6f70de91b9637b86e48db71bdc36d46d38dee1b4a363c6f70d8d1aee37b86ba8dff1c6c38746eb8e361c1a362c71b0d891ae638d86b88dd31c6c37f45c78e76171a355c73b0e111a9639d87028d1f1aac37542ab8dd20aaa345c6e90d1d190639a86408c871cd434545c78e3e171a155c6a505550036321800c8c831904006463f8c7e00327ccc0351f313db602d8f6c9ecf016c7b34f2f807e3cba7f7c0bf1e6513be06184ee871b01741c6407980ae01e203bc05700ed0e3e02e838e872701741c94209807a0822130c05b04c1096602d825884b7016c12d425d80b60972796c05b1e59097e02d825e86b300fc1ac41158076045208dc03b0235047601d811c80eb015c03a41198076046208bc03b022d3c6602c8f1882c701640b1416180b205821adc03f06b50d7601f835c86af00fc1ab42c3825e0b0a7a3c3271e8d3c4e01e8f129fdb145c0114feb825606147d1c03b1f45090e0e08053006a090a7cbc0391f2d0d7e01f835e9fd3030c2004fe789aa135c7f2c419093d3f8e06183fc9fc3013c051802900c116be14885ae83eb00d40fa404b8072012a7efc0c5079e026a7eec3d101353ec6275845a8ccb0b5c164407d80fa1afc33241f983f201f27ccc27d1f311afe39a86be9f5b016c142809a872301741c84fab80fa3eb4084439580ba0e527cdc2b50005019601280648e433edc03046638cc601f234bcf9b03e919ce39b87210b8d19b60188027008d195e09080a704f2000e01886570dd21a5c0f98009000619b232bc0310cae19cc7d841f99f5607e2340c6710d013e96006807d1f4a190234ec6e90d393f6e04c84009fb3071413742c381a60b0a7dbcfb700f93f5e332807c8cab195432e4fd5881a12942444fd385120c42364cc0d06e62e72120c0530481198636486ab0cc1191e32386c89fa310247c9464d8c9a1b4a7e7c40309c13f3639e86df8e6e1b7a394c72b0e5119a6334807c9f971b6c37b87428d9b1cdc366424384863e627e4c5dd095a18827d0c0b51f411ce639d87391f113f1e50f84af14293f161e9809a9f870f7c26a40738106022403942c38076064416181148d2b1c8c34a46878d0e195639186549f8300cc03e8fad02153efe06184f5036d196e39a865a8d3f1a7c14f4fbd9e3a1be27d9c053006a07047d9824384861a4c34cc7350d313eae7d586949f7700d47d94fb980fa018c7dbc6630e6619627dac0a3053d28d602b80728cd7163451a464780fa191c33546678cce01f2359c7230d653ece0e081f49f63011c00081068d43196c39a86a09f5f01741e6809a8ce31c8c3384fad8ce23eae39186669f43015c0b780728e3300cc01380a70242011c03e87190ca11a467d086909f531ccc348467f8e6a19fa7d3c07d0cfe3e9639a866482cb01640b24fa381a60452336c107008e19b47d0c7330ca1191632286969f3f3d5422f4f9d8e7a1c2e39b870a9f371a5c03e86450cd13e660e081f28d3f01f434f87198e66198a325c64b0e313e5e059804a9e430f841d6416780b2059a187c5d31e410c36187809506193e561f68f608397072c2e74f9388523e4636986030c9b1934397464f8c9e1ce27c7c10f05993e3603683b69f1717542ff4f898ba61882327c64f0e4a180a7c3c5e1069610e27c2c09909ad3e0e2e986029f033d240114f7f8d9e10a27bec5df0c411a9e39d86a69ef7137c36687370ddd3de620684889ddf163c1a58eee9eef041415e46cf8e561b3a33dc64d0cf51b7636586a98e761b72324c6490d520af27bac4390d961b5e39d86d69ee7173c7b8c01d003e146a7b7c06d035605c27b6c1cd0522096a7b5c5e51ed3041421d4f67851a096a7b2c38307593d8e30e85b30e721cec3894f618bfe3d7e26f84038e521cac37843f987f2021c2014f5d8bbe0be415d4f5b880e109a7acc1c505dd3d5e17582ef00b60714147825a9e6f0c9c79b4f5580ba0f5419383949ea7034c07941b1810e025c0d84f51807e0d642fa83569e9f00e405d813700953d362a085470b9d3d2e046809300453d260e385ce88af17d422b803f07aa0d627a3c03f07aa0d5a7a2c0d708453d0e2e485cd08b13d062f48616828702ec01c814300951b9e39986e68373034c07a41b38372020c0d944ef89de3cfe1e884009e7b02540da4f3b81820a9279cc28b0b593cde02e83d50719117622e85cb08ad3cd61e8840101061352269c1e70a5d133e2698097099d3cce1e784009e6300e405f804a9e5f0f3c1ab41e183c2008a796c1c904b13cae1b985729e5318042908f278e4e1bee39b86fa9e4b0dcc2464f238ba6157c2c48f218c02187c78fc7251e3b1cec39c4f1b8bae180a78cc0dd02c53c5e2ec86029e2b105420b80229e27072414682089e231294787c40d090d2e6e1f483ed1735) (ReplayFast.packedGroup 6 0xcec28f5113830e4232888c4a9222217042de856f1f3a1872888c4a916a2440a887c33d2105443638a85b8a2170e0c1da510986fa0eca883c3b7220b13cc21951038952121a880c58b0a0e15ba87fc07104dd3ffe02e805b1ffd43f614c85b4a1f73a1465783631d2143e66438e1306c6385287bc6c30e2d43d602b805b03d209c2879c05d00ae0eca878c3e90b6543be02e8059093943b678e861ea1d7017402b83b4a1d31b4c21350e78b12187a872c05700b609ba871c5010a4143862ec8fd0a1bf102421450dd80ba016486c4f778bca3dda86dc3730ae94366209849ea1af015c02d82708a7f14fc2e750d580ba016420c84c50941434e0f182708c93192439f50d18da6433e3978f16a19b10041d950cb89521222864c05d00b23f92863c05700b206a40b8477d8efa3fac862c05700b205c23ebc4a90fad430e0e685cea183173c0e682eea17f014c13b8668a17b13ac26b463f806a06f431f50bb81963eaa85cc783072942de14081810ccd42d62ed861ea1670304858c187013542be73f83671d2942b61ee835ca157071412c47398e721c92854c4090911429e29290a59e4e1802229c41b08a60cac2e742bf80760afa851c41920c9148e2808522a143423404d805905dd1fbe19c833d0fdd427e31c8312a13b16d484dc64b0e59426639390978d9a10a27e6c6cf0e1916fe7e68488857f00fc22e42b9857216fc15f5095890a0dd2849c637062515462a88208829705ec065814aa1231954030508f844e337a846c05b051e026a845c5811ea93eae0198faaa0eb144c835c5f70b9d41860c580d90239415e2228cff87b60d7267ec3d521150c2e0c682e7051e0c2a5b4c57116bf0bcc11f82e896a31b943a186e30dfe16342b785bb0c391ff678e861c85c3179c1708a710ffa17b42f585d114c2291453682f90b1e187c48e873d01da1b344248a5e85c30b840758851855e078c481484d89fe1482424c4070851207e203881e908f1384415c6f50e85207e7e484290d9e1cfa3fec5e914d217a43fe80ef16a11ff62f58b5f080e17b457485e716ee10a43658f1d0ffa203617c8f7c8ffb17ac5af85e716ee12b431d8b688fbb078c15747b38ba63f423c1c4190935058606a81608edb1db43c147978b1a187a3b6c7b30f2e207c830884d0eda20ac23690748edb415c4289061109a014402a84a920c61b8436f86cf0db21bbc27084df033a1db4238846b0ffa20342048f5b0bba0d8421c4797a0c22134028804f0c7620ac423860f0fba05643cb8cfe908f1f740ac9061109a18ec4158051009e1e5c67e4839851e0c4a3f8c41308651e5e82b885100aa014c0b68839108e212483987110d8e40fc3f880710f2d34f61ef85ac90731e5c83b87dc8f674184426905710a2015402988490f661ff469e86ef0d9a1c2c2179073067a211c41c850b1eff159c2934d3da0c2213431d882b0f661ff47bf881f10920fb4835905710a2013c26f84a3095a1e0c24d8499101a05b42f58d3d08aa0f34845c32706b11ece3c180f10f6542261d583f8a10f02e403b508587064092841c6cd0df6147c2e08426874f0d041d35081895e123a83fc5f908bd41f62fc82caa0db41b4839507b8b9a149a83cc5f9021e0b2a830c7830f66418440f80f120eb3dfc3fe5061a0ea415c42885d30fba1e0c0ac849b0946418283bc24f05dd41d682b88510ba610142098f930ff941ce2c68572a0e3142c2bf506f87061262836c6ab0d8141ae7bf881f20ae2144202841908522034834c6cd095a419e37784dea0cb056424d50638952122a7bfc05100aa1ad42048f7f0dc14186301905710a2174c3928f1d0c42417e17982eaa0bb0a3c188505b8e4e180a82bc6390c6e20ac42688490f061ecc07880eb0ffa1db40ce905720b30fb427250578dde1bc43668729085216f43015055833a1392829c50f0a1a008a828c3e109bd413e2098498a09b01540298572835706ac0d1809aa097079c1575049849e1602823c50b0a51411612782e8a0871b143715041838a096a81fc055009e0e9281ec05500a640c281dc7290e190e961f583a4a07318c417550379faa40d637090338e52180a818c5010ae91ad6204848c800b00d435a86b30c8a199c00281f48d63196c3584d1b8156027c0548d1a9fbb06240618fdca05f14442bf502d9cbe40ae1b18e58a053130c813c41909311a1628885aa833f0184342819e820f05f415a8106a04b106425c8498a04703540c1816902c105960b0816501ba1262810c185036d407e0c381b6a03b0314152501b80e205c27f6c5191fd9090e13e82429f33152c2a785ce848b070413e82450d361a547cc50198a36173a7ccc2b51f31405e19583290b9d40561e78358a02710442194691837a19b434881f2a0230efc331500f83260452806c28b0549402e34481d2a013142c2935007813e00940235005817a012a801c2af01f540062d685ab1fff14442c24ffd81a60472342c65b0d093fde1ef8ff6858f0b1c2e74ffb8a1616127fcc5110ab51a1e343819e9fef18cc7fa4719816a1c627fac2970b593fce0728ff183b6008a7efc0f108fd3ee67a481ea9f6702ec025473b83223e8a39bc2970c520c4239ac633052e0c4a399c68d03a51cae14b862906251c8e37a84de8e3f030c1fd471b837a074a38cc4f908011c3e01280608e13013c7dc4697806a)) (q (ReplayFast.packedGroup 6 0x20cc19283630ff20adc302455d86c60d948b543258126020401f8039064a19046668ecf06ce1572320c5e3007e00e423f814119463bdc3e343258c82001c19287670126023c040803f0076100439a83671ada04840db8dca8e6b023c040803f007635e409081b71ba5190632080070bc600fc01c8ca302821d9c35d803f0072334401e8c8b0076317465188330e9e024c0408401105e15a466583ef07c614c4113822d0c0a320464b872f037a452c33d817702511aee01f80391066328c6688093010210044178ccb0c0a1cb43758227045a158c2968c97105213f42d885d50a711906049808f007e3bc4219841122ad171e04780810f710c960768780864700fc01e8e32856f1c9c366842e801714d414186670d660d34005832506463f0415b82b3019b17fc2e38724800f136c00387870126020401f8039019a100466540cd819a001c3c386410cef024c04080390802423c64146418126020401c80070f0e138e2008ca6819b001c2f18787019a138c378867702521ca401c86bb0c0a1dc40a086408d77001c3c38093010200e4334c40119b5190609d8c728a6f14242944533807a00e464443c98b9a172422d40cd81260204003840101990f0e35d872e81ff024c04780390866104420984d119c503363c3803919b600e43c38cdd194e178c0a08cbf063e00b466f80cd019f01ec1168c9880f700ec01c8c5f02ee00f464681bd015a01ec06540cd8072013c0288c5318da05b43a340cb84f200bc7eb86692296190432285370a66033406781f30b8e03fc39285ff0ee101ee01e8039191a09e401d8c5f0126023c017807b07920d241e18ce103ea33543498641019631b424a912909a9001e3c3803d0076001c8b48735028245bc7af836322e2029c8a78e2b1ade06f4090866d0e8a19441168fa91cae09e4383834903e945c60498081080205146e64f5f8282024c040803f1ebe10040a28dd29ebf178c0498081007e00ec2008d7902423d7c3b8516f800e45a43c3916f06c6089c0498081007e10046ff516f8f0e45bc003822722d145be0498081080237ea39ac7871ebe1cd28b6c2811f35202e1168e608e6b45a400387870bc6024c040803d1016100471a82271c06009c0de822d1cc202a413c916d0ee2011c34882d70ca21cd47d481f4a2db00ec6c1808f0102047c09081b71bb945ae8a78ed8a2d31e1c049808122d20d8c2008edca2d300fc049808108023bb22aec4011dd115662ae85c90ab10516047808102893d7e7af8604a2cf35640908db8a2cb357c0908dbea2c73a248b0c3631cf9001e3c387c706c6453c73e4005800a001c1a647c7807e453c7444787807e00e43e387870ff91ee609c81b68f0f1e1c1b387c7007e00ec3dc811f22be35b40908dcaa2bf023c8aec081036d456e2e9861ca1770e0c2bf47b98f0e0d9c3e383ed0ede00fc0a08ece8f0f1f1c01c803f199a05042f1803f0f8e00e4666847f07da1e1c07887b89aff01c41db47c79afe0fb485d87c6a2af104c26850bb85ba1ee23e3c3ed06ca1f1c2f188570c0a1cbc33d819d0251424e2b4822d044e14c464a8c7f06eb06f48a54145828a06da03ec07d06e937960bd90ba9aff0d841b2803919411ff677b8ca28bc71ff430787fd0bc6424c6f28463011e020408f81b7002235fc07b82df007232b26f2c08f0bc6024c6f2863709ad35fe01f803b06ca35fc0908dd8a127178c6f287fd0126023c31b84d708d61f1a7d2c4ff0a3d03fe08180ff1f493bde1b283671cf1379601f80391dee0d9467447fd8bc61ff43e6c03f00721f2667183651de11f1e3b383ed0edd1d762f682d50f911cd6047803f0076360c77482b50a6a3af439a8f008bc71d743e385e30c6e024c047803f0076135c3e684d49b130bcc167484f9a9632140908dac8f8f024c04785eb0f8d1d762f1803d1c7600ec6c48e73109e0244047808122ae06dc6f2812105b21d7415a90931d85455e171884e9ce700e4671484f8bc61ff474e480b812602042008efc8ffb024c047803f007618dc26b84d50bd61f3620c845a8f8f179c26b47c5824237022f1c5e30c26047c049808f010206dc20087c68eb73a3429a8ea48bc7183c3ad82e30bc51a163fe86ec8bc711ac238863722ae1a142f187c50f99178e31b868522ae023c049846b09ae02448ad83131ce6213c2f1834b1015213e17c884e8d0b024c048803f007a17a42ad86850ab9202e047809309ae00f440b88051016137c3768f1d0c3a14d471f515b807e3a328acc7230c411d6e3ad91570eba1d9c31b877305f23df4391c7230e85455e01e803b0bda0b323adc2df0eb545460f482ae8f9300f401d82cc8f8f00ec01c8d5d194e04846de47c58f921f1c8a887c4a2ab14242ad5153a21e419a8a8c4071f0e137c36b86eca29f024c8a6c0810801001613c8004a29709e434b51498b9a073a8a3c44d026a045a8a2c1bd22870a0c0fa51419e960d6289fc3dd06b144f62888586a2770c7c65f513982f6032c0855137806605fc3345135816a05ac51a5133883644c619785ce825704ac08b512f892a3cda896c28704ca072412d512b82da0582894c633063232d2893c37b205144960b880d502cd15de1ec8577065e0e3a891c6ff0dc5448601d8117002e026a88fc7270df6147a88ec4110bf2173a88dc33d2233140428f51178832126467e845ea22b) (ReplayFast.packedGroup 6 0x6dc6e6407b86ca0d8c00380030126020401f807b068e458c200803d1c2610dc0bf83c7005e13d40848db908d211cc05388110e96194440a800b0c0a426c2db4347800605041b18365012602040038003078e01ec21b810908023b742518763057e19141a341098ec605fc26d846708c21dc43b086050e4e1b34215840b0812042425a868f0ce9191615f803f007a00ec2fa845f0ab610c430a864506461dc203dc093010200ec03d8d6e8c8b050423d8761057e17d421584050b9d00066fd8e57037a0002299c12109ea36e21a3c6150ad2089c29641ef86ca0d8c01d8d6f007a38ac73e84350006004426d846101ea03dc1568dfb037a07bc6e681210a6507be003836506c600ec6b7817f000639f430a803d1c560f1c0b4816f045a368c68d8e5700a2000600083472295032e01d803902f205fc62b40438c72014c02a87570eaa1d243ac86050ba63f44393874d0e1642148398752800309e4054802f0002199c08f80430d66032c1a6800903de3f022e3c64707e515760de81f289d7163c29c43238c9a181215fc03f007617342e4845e856f163c17c90b48157174c7c8407b89e61002001c00709460afc01e803b007219a4001855d00f602ac1e3866d1936336c6308c8f016209e421b874b044e44dc6428645037a07cc15882b5196e1cd404780810f7213aa055c03f0072333203dc55d00f600fc7798323094600ec7748e5f1af602ac1df827902fe089c7008027056e171c6ea84dd0e9e1c1a15bc08f010200fc01784fb027206bc0b78d33009e1c8203dc55d09460afc01e803b078e01ec1b28e351b063984113817f086e02a43288e030e96047c02181bd22960d1c30880ca800700ec15b800306c635c40038669056e453c00183630e72128c15f86771cce194427c81211bcd19de00380030cd20adc33b83630e7205fc1b184a3057e024c040802f07fa0e5c81580a90ca2010c09082271b9e37f438c83491a611ce601e8e2c800700fc01e8e33007e00ec6bd8669007e397c15b914f007e000c09084f91ba9000e13c82b70152001c0bf914f00063e6c158803f1d6a1cd6048808f213d19461e3802f02fe10dc3a58001815209e43318fab0ca2000402346778126020420082b7007e19dc00342b7807232a48a78669000e128c01f803b0072326c6668c61078e05fc21b82b7057e00e4408874b007a323c01d8c61007e333401784f90c2218e463d8815102e0a7418c800b061d19a600380390cd232a42ae8093010200fc20086779d16157425182bf007600e46af843709f2051c8b287628abb00fc2ae8e8b06ca3a52336c07b056d19a6116866909e20ada334c03f1de513c61b18ee089d7128c15f803b007231ec66d8c6109ba10dc402407b86ca3bfa003c07b000e13c4275427d84fa3eea278c03f09e219a4745803f1de608b472f466986ca19a42768eff10163a52334ce9d1e0e08b473244f1807a19a41b283630cda3b7c31c8091011e00ec27884ed1bba360c32b82b1056a0c4c75e466d9c7613b471a4669807e3a2c1918669007e38041138ef28cd319b431d8639007e19a433b82790cae0c6438387570eb23e0c78f8f7c8cdb00fc01d8d7a8cd319a4336803f0cef3bc42788dd48cdb18e4048808f007e00ec18c866d06260ac432b8d7a8cdb3acc2768eb68cd318ec31c803f0f9a0f041f184f110b2215c6ea864186320c3a275c00700f600fc01c84eb199a157401c8e7319b633941de8227190a00f401c8c8f037a339401d8c610122023c01786390c7613c41168c7b193605dc0578279063232dc18982b103e61a5433387570eb21d542d8830e8bc71ce47c1455d807232a2275c07b000e13b4739434984f206f438480630692197434a81f4819f00a4384400780f613cc0038039019e13ac66e8361198513ae274807a88db056417540ff8fde1f9c19d87fa819f001c03d803f007213a4667400780f6001c01f803d007603fc1b38363019e1184237846d09e63bac7188d7909d6374c053812102ee1dc43b185d70bfe1c9478e86d7087210343b284bd0ee645b431040cf86c60d9c279803f007600448b18eeb1af2050427580f71ba60ab4053812102ee033c6ff40ff80f613a407f4533814e00ec6b78dfb02ee033a192cdcb06ca373207fc03f1da20d942798eda819f1a1c336407b800e0c9407f855d064a024c04080390c82001c2f1883300f620a407f85d50bfe1cbc33d83250e9e19a40a08767025214cc1b083470bc600e433b802d229e033c66e4633815a032a067c039229e033a299c5e3106620a42ea85ff0e4a3c7401c8533198614d4663822d192a18cc30e88348c6718cc18c8cb08cd30c9401c914f09c7329c1f7c361194101ee003832501fe15740498081007201ec650836109c501ee003832501fe19a42ae85e310661d3c01d803902821d9c03d853318b6453c65f83bd105e0fbc302872f0cf604a40bb8563212501ee07f85e3028211f401f803b0bea11fc218845f000e1d9c19286690aba20cc302872f0cf604a42b18833105e1814396864b01260204200831f06c21d3c01c8827067e089c2dc807b190519a62ae8093010200e4320ccc506c2100466f455d86c60d940498081007e00ec20091631ade05043b3812122e103fe192855d01fd0ade01c8ce481ff03fc1928093010200e415b8cc106c219a215bc0070bc6))) (q (q (ReplayFast.packedGroup 6 0xf642d54da39b462a5a766c70d0e52181275bc7270c0939ce2ba8e659f9a10a272fd13307291f1e2b387c69c7715840f74e038292417a700c70b1bff1c542d94dfb8c2a31ca6e7c3ed0b65372e2ed858f0c39368e5498765151534366868bda9ab30bfc16542638476098c11c4d338bd21552686c58f17a933862c6859718512f5e2c6859717ad2ec625484ad176133562f5913299a716342cb8ace999710248814cc7884e10e41b084de9987008c65fc41d0b9d1b7620486b50dba109a65ec41d022241fa651c33d21061c9a641c4a90bc532068578ca898ef1aa43764c758d521ad2636cf91085d317e7fe814698af14047944c53802602441304c51a1a2212242cc095036d215e27284030c09212e1898139059920d62c58bd890670d2c29c482f8b1a0422414c1c50a59209e7c185ff0bae2a9a40bc33d1eb520561ab855e9023158c294480f8b1a0c3a327c5d30c9e3f22405d0730b1a201637f87410c3d1fee78f8f168ff31ca47c147ef8b1e42d23f4c18301351f9e0f2852c8f9b1c9c7c147c783ca14ba3dcc33d214d1e3e0f285288f1740ec8394787833a217a146c1c9051a09823c0cad915aa2b3455083ed1ddd1dfe15182728ee72b3c2cb8adc8ee30a442d5419f8142067a275c5db09d51dbe01a90b68ed71194809467f8bae19fa005c3e100151d9e014806289e313c477947658b1a444238dc0270e351d8e14490b28ec3062485e4759881a420224ac18f092903fe0c780fe825706140954551852a1542032c09f00c91d5e2bc8f6c8eab0a3479647538e8e01da3a8c391071e0084196906504bd1d3e12d8099071d1d362e0848c8e97056424e474982b20bba3a3c085010e096c010838e8e8b0f7c39cc29101351cd61f584de8e4301544078f1110411c66424864d8c9a3c6a35dc1590ca11ace81d86028d3b16e484d86048d1f0f64148857b0b511a1e26287828a470d04291467f880e10f233bc5e10bae1774624467591d622e41a088c88cdb031406084fa80170d94005466985de098c7ab4047804a011a333c24d04e11946209849a8c8f063c0b04645814a0f0438446418a2a008a084c5d3021118ce2a2913e8b8f07247b34047813e424402345a781ba125c0b3449587ae125426a45a58a2e0e042bf453383860822271c5a50132169a25ac24f04d90f2e321869286d7175427f911f0c010d1e29a914283331024213417d8dde1392084c64f0c3903fe24a81628197090434e90be807f013c02a8d0c807b1bd4272402f80c21974346871a80173b4c1b38eec800f05f48b6400582ee029c1a340038bfe0f0c1b54001812602040028401000200fc01c800309c6328a001c001033200140018007094600fc01e803b007200bc0a08615021211fc23e80cb086212d422f85f50be214cc0058cd3197a322c66583cb050602bc26e874f105220d435d858f104e0cec2e3400b8002066400181410c2a001c251803f0076001423e847f0862117c2fa85f10a66042425a8435019600f401c83c701fe002c1b084dd1912331c29a8828801700f401c802f191a338429a88290ed6212c3a8819b001514ce04980910b5912d601f8039085731d463c836118ed066601f803919a233141b08cde8213000c0a0808f22ba00160008003007e00e4002810909ee31da084c039021213dc63a410989e60d8401c84f718f100160008003007e00e40028ca319420d842798ca6800b04240008003007e00e40028cd1033213cc01c803f18a232f4665839f044e0edc11682730f15066601c803f00763174113822d1902325c0de8279063232cc39a82b105a207cc25a86930cfe05b40a58c6a800b001c001800109e603fc21b800481ff00ec01c8c5b00870d8462f4005800e128c0cc82bf0002000c08484f30022050423080f7055a14b430983c702f2001402180fe800b00e46628cbf045a15a4057842b192a14c40024043800e128c15f80010006042427980110282118407b82ad0a5a03d430983c702f202440408039008635fc152842b197e44ec6418c99037a00b4319442b86c202bc8498cc48333000c08484f30c72184c40b88150ba6180c396864b03321dfc6bf878e833320443a58007078e05e4001802f0fd205041f487630b6606640054145a13616ca084c001000600fc01e8039191632241b084f319190006001803f007a00040848367028a38c4279914e828b000c0a284f3085512d600880f908de03ca215c093229a051608483670002000c00384a30122023c01f803b1d1235e4776814102fe18541168e5d085611fc23e843108be17e42f881450626374c75982b50cad10ae13c80a9007600fc6bc8091011e13dc6e981210cae18e47cd82b106263aca1a3c1210d0e011a084c0010006001c01f8e7902120d1c21584f71b9510ae01f8e791da618547668141007635b409087710c7208b43b9876f1caa16c43204347807e3b340a0803b1ada457c19284dd02421d9a084c109229d07be28485268213000401f803b1ada000c27a8dcb02420f8473c81411da60da430a86b90ee201ee39686048003000c01f803b06c60d9403d81090002458c2998d588003042403d8045023e0d941b18007078e000c01e803b068e35bc7158edd02fe10dc30a81ef0e96089c1168000868f000c279810980f6047c1b2836300760424090914f1add04260478081229e) (ReplayFast.packedGroup 6 0x5648c08827243f18ac1754827810246040ac91b309ae0dec24f82ef0b960f6c1ef85cd0b8e157c20282eb05e6128c4e088270bc61c945698aa70dae3e1a90ec3d106f60eb290bc3d709ad433602b805d00fe023486652158a0e162c8c342518026073c128809aa40b485490651f386ae1562848c01d01ed3e8602c8019236104760618f8c810318f42688475002a47cc08e90be802b020400a411d89a248148f9850d0a4e14b41138229023a42440a38fa1034e488c90b83b6a1234184175411d803e006c1818305023a051c0b48fa1076a0edc1bc9090a3e744dc8f980570c4a487c17451f3a26e487402b91f32419488e1da816b05d5024e2e985d90baa2cc200ac093002a10041d652218a1e0774296521fa32e0244128920ca43b1734211852d243705547ab517f95b212a455744d1a2fe18dc26852199faa12948684f9f86e60f9c63b44d181e245fc26884130d7613148de44d1a2fe13447cf89b7138226fc4d585d90bfe1cb4397864b0dea26bc900c3eb0b720c6c27251f78a0e162c2b851f58bb2175c5254f9fa2fe13448fa8f9f01ce03b42f88411075a0ed40368401012e132c1e791c09f3f47d4208917f09a226dc07380ed1eaa3e7c25189c122fe13444df91f7135531de26f8c7709153e7e2f8845f1f3e045418282eaa3eb48048de517fa2fe104c35d81590866127c8d983d709ae111c8f991b0a3b7156c2aa82030b5545fe078863d23c245fc8ed91e923ea0fe42b3921907da3c0a8f4d1e9156a1294553521995462a045588add095e0f9c78151e9895a12a454c517fa2fe0eb41da920100da10cc200860f012647a4293414587d2051290bc37908010afe26a82bea3b72aa454d8a7915762b0455e837323b54856048825aa16f3e0c85b52138dbe26f44d78f2513690bb602c805b05d94846208914ea41f01fc04481b721894836011920b82aa46c2904d1cf02aa473c8fe8151022d481e50f8fd51429481618085f3238b47141745203836e05c28f4c50d23d2015c89b51119eaa0e44888845ea37b46f42194f9f82a205b408a8f9f0769480620a85cd0a5a3d5c0b69137a26e0ed28fdc3b5105302e420044d1860217cc8e782e902a2134412d88292185134618082e923fa02641488fc123f613448ffc449086547ee20891fa9617175c2ec8b0aa3fb0c042f991b5059d47ee17482eb031e134404c91968eaf3f0418085f305d21d5c2e748298b9a0c0441482e8a3f311f421951f78bb23e528fad1e1099d47ce28785cea3e30dcc3b251ef894a434478847238bba1c8c30e51ed8a0e165c5b490b4a3d717dc10285090ac6155a8bac5f722e947a6287850d2285479e0a48f24a3cb12bc8ad51e3a13a3e0a8f0c41108c610ca8efc58f0b6547762ad855707ba0d5a8d9c19505d545fe8d985270c1e455c21983b702da45fa8edc40d095e2d4424351d9841e15628ebc4af0c3944ee206913aa3ab11ac8e9c5651e8147460a491cf86020baa8e6c23f23970c0417448158bd20564851874906fe0dec24d85c70ee2173440a51c9869613aa8e3c6d90dc146ce287832f23620e5406a8097079a46cc0b151c58b8e19928e1c16902c5470608a845ea37f0be47e451bd81da11f258ecb1d05f230728ddc5f70a2a173a8dcc0b714692fc625784a917e146de565884b158546d62e382e8a36705b41db51b185de0bac147825aa35f0f9c26f51ad8a1e077429451ab8bea173a8d4c2fd05d1469e28086fb222946967018f889097165c4258f9d2169468e2f685cea32f465c12d51a1881a27e28cfc31305d146768529118a323212c7ce9190a3370cf4874d11b21d21c028ccc409080e2fa28cbc50f1051465611f82eea3270bcc17451918b2e176c30e518f8682420a8b9c20522e546362f585cea31708fc818516fa2de1c028c3c34b230e180a8c4c6a50e49461e39686eb0a71461627f85d51e51460e2ea8a52998f1bd436d86d30bba101c2568cc6a303056424d917f8b9a45f67ab852ca2f717dc166517999fa11528bbc4970b9d423e036908f02e145d61028664a2630cb4898484b8a0e165c2b7474f8e9e1d4c2e3875102b2428c0b88099012e126c17585cb01ee04ac42551738bee0b223a7c01d003e1d3a8b8c0b900e945be369842ea2db074413647cda1061f328b5c32f0a3545a6210815f093545961a08f5a9de33bc456c5163864e0f541c7515f83ca09b28aec2ff05d1037619680dd1e960e528abc3cd086610542098394a29f17c42e7514d879a10028a5c5f50abd450e0738022a27712bc2435137872a0f341db5129812e0c4a201c4e1080617fa88fc46f01aa03ca1a4c0a30691444604b8114a20717f431e50d18dbe419a85fc01f01ed42f62049099a1321812606c597181942de7c58ad2a05735fc14c83e10d39005600a902aa167106c01146b38a021acc2ba46ab8d561c4a857c3e11afd427e2ef82f90c3d424e19e842ca12305c407b80c30343068404d4e738a0239ca847c1a701ed42062dd85fea0bf05440b8502b81260e527fec32f07293f061808fc09f9b17d422a40cd8a0e17540664fc18be618d27ddc6d30e013eae891848c9f3717bc2af4da39512368c5484f6d8baa1acc88047f99b961fe439f4f678b9a172422a4eeb8a123baa7afc58f061d3cb61658f1f831603640b14ef185f22952775c5630aa93b4e2b185269da3)) (q (ReplayFast.packedGroup 6 0x1b842f28105094a1b6421d467da41204ac90285d1236a19f44eb51b58c061c9c366884908521024505467d910e06748da86d50cfa048c0828a14a36b212486f8be8a1db03ac90483af0256281c4e48f170e5e1bd491389fa8e8f0cec1b543af8256056407582ef05d60ebc3158746875f46d42028159239e46c400982ef047e0bac1829247211a01b40b880c321da27241d789d2a1db43b450184290da61cbc78b8a3aa1db0564177823f075e0564177823f21d946d60ac82eb0d9e18c483243af88521b441d786ff06e240c2876c88320620dc41d748838e1a1ca478b8a06825704ac00a88831445434687687129107220c0958a249107220c09589b69f3b46d41644883910604ac07889fd21d2285a6e7c5dd081a12bc2df862099c300749054b69842211dc30b488999c248cc618488382b204ac86889b68553103c15486728d871b0c3784847908e1882311c7811f3a188a440c19d09c104ae00a88831372220c00a8637025603c450c89ff01d628cc25492551101221692784de9107220c4df86370256220c5208a1d095203ac078888524aa2812441c883137a22246e784a916d1373e441812b1369220e444812b01d603c46e784a9243a46dc4419255833a4946270924f8dde491636690dea36f2224078812b1b9e12a48db921d96d2280a6e7c9fb236e286a5b4c58d16d2373a8dbc58d2491432e7328780911318dc44480eb1385222631b89c30c6e03c4504910f21962222860c2e30c2d1a1634284e09dab12a42568be6919f1cf438591950f01205625484ad119d201640287818a0215c2335c5970cd51a3e669858b15a504ae31b81590d1e1e040ac92530b96104c21082ef248a171c075874f2366135c41c808705b601dc166812b02e11a3e0ac868f0f0317ac20c86cfa18246c2347c1590c6e1a3c8d9921d09ad1a3e0ac8637249e104c2108ed501d6423c17582f305de08fc2028015093a0dc440a837b0d1e10043c091b702b212741b890310e1a1b3c21492508f033d1c3c04ed582b218dc9278f570842104c76a80f68e9f05643a7849ca4a70564832849f2366485a922c15905de3d5c9228747055e46cc16a8838903f270c40f89b2a4a32a5c548884b151d493e0ac849f20ca0dec8d984d6a49b0cf40cc524ba1ee16e28a9c3ed22a549261f6910f1bfd43a619e840921d1491e264837b0939491684891b0a4871ad4920d1230add43660ac90d8a47b0674440518b9102041450646dd86e60d040cc86dd0da2052437f918b05dd489e43d89f9033a485625284e0a40b46c4177801d2409483680b835ea40b008421190c2a4070d0487450d19eae3b5616f82ae904f0ce476c8ed5073634c23cdc3e907411e4e2eb92148ea7021c26b4747893a1d443a98747012e480a268ca43103e2852040c3eb20a90056413801509a21e4c4fe40158f26005431b808109a218dc5038a0501d6181443d872f033a00f61f6803c8f27005431b80810f363e843c990d08f37102400a8637240a42643cd5205802a18dc0408fa121a348340f3852ca1971bbc83dc19d20b140de2eb9036a0cf48f426f43ff812e0ffa790c3711e4140ce20284289e4b43442434f0787ae0e4263bc2df20952ef60f3852a9763106c2e749f7879a0e424f7c58d23c5005600a863c8ebb0dc435a42bf8952174c81986e10e7e469486541e182923c92048c70b1e3a47b200ac5670122433400a409183c227c40f089ef03c226bc0f084d101d60244267847713ee12a478341e189a2489c0a481e113fa285c19c86dd06e628920f0c4d120ce02449138149248641ec1f38bb124320dcc5dc4091a44e05440aa8fa1057e48140f080130eba02425d8cc7724322ec45de41e183c214aa902c41b248102467d08023240a02448cf524389a227ec83dc39709a2419c91380eb06720f9c83d83f9248211dc76c52418bd60afc2e75069a0d23d6a833c9b7136a419c4d84f7b86720f9c7bd8198a47f12b46e5523d8dea1c7291dc40d094a3daa91cc58d213d48de16c8616802b00549068526a46b0b6c30b483985de20e417546a58d4a1c4a919c58b185548c614282e896d31c54389870b1e3a187431185bb16d1425e2039096904f0564413522f8b1a177c30e522d86260baa912c3d7071d484e19c8f5aa2ff10648ee50cf847e15c27c8d1df21363e2a665c3e10946137a34dc1ff0ab506fe08791fc801b06fc006869b0481020604084d119963e448678a83152a2acc9158ad6a19f02042688ccb1f2248944da89af08120ce4909819906e61b4c8678a54a0cf102419c83e7242606641b986cd22fe419a7c8ca79149e2afc5458f91155148ae204922aa4270ce41f39212a4570ce41f383732427109c1d091978d8a1b427c8c3390bb23e440cc4da386720662665c08109a2332c8e791cb0292465c2518da3136e26d420492130dde137c7cfc3ed137d368e5398a8915223e7c5454ccb8102368c4db89b524561b844e189bd135e0dcc665522b8d9e066419c89ae9b4713445398a8915220dcc6d151979f820a448cb4f2588123c92914c50920d5432e20490caa41b143c286920ca2fb131485140818102209e413917ca44f209c293522589a226c2040c1590c7a433404080152442483428692238836453a8c0c5d90baa2c0a15fc15502a2056402c850f0a1a3d2c15f920c904f143c8d840818102) (q (ReplayFast.packedGroup 6 0x12ec1c7849f080a290c4e786228d9f0bac7ab82af058a1b3c2028a430f1a273e2c6920317591d4600a8097097e1d443a545bf81a2187451d8a43139e287c51f858d142a17742df49cf940e00540ac82eb05de08fc1478013097e41943a5840506e239ca467c5dd0bbe2c52441c2fd05fe004a30ec63b002916fe25785bf0c3a052446745bf8bba12bc20685bf0c39122604384d880273e8400a815923623dbc009809b06f612ec3a542bf860a05441754251881246820dfc3f707ea026a068c639002b034400a81be819740cc367407d82b21064244401581a200544dc80f100fa032c068801504a228644ff82bf1465207e17c8dce84a301f406580d1002a27fc1288a3280fb034400a89b901e201f2065c0d101951e5678391108eaf15bc891848a8dc310548ee469b8bea173c320c5130c810d0e28a869a81a30d0c06889b68d0746ec011443b8dae3c7420684af0876188407e8d8889131b3c2fc86b2868703c40688a250dc20d0c24480d10d051b861a184890986174c06885c7177d1b6625781ba8d071ecc4fe44c38ba6056417582ef05e608fc26144898f2a034407889b68687034487642f78bba04144068fcb08750aae20481bb8e4e1c9436f8f1d234a1222095c23f0e161e02068c343137a04ac4e7834301a206ec0768875033a0aac3ab89c30ba612a420142ab81da21d40ce89ab1e2e1cbc37a8f9f09c906ee09589cf06861e542e984a91362178c17982eb0292220a068c12b139e0d0c17b86e10562140424091e91386174c4d989d9081a373c7e481490e7a1cfc8d886730db206ec068843b05561a0c0a542f78256273c1a1881f05ed276617982eb029240da40fc9b3135612942068f170e4a1b5c7b580ed10e90bde0958481139e0d0c17b89b08c6301ec29044c38c061c9c392870b1e3a40c47c4837109461272095c343025618c426184110bf21b3c0ac89b48eaf10448fe91ff0ead130e318812b068626d467081590832428c17591b1093e131c26182fd002600841c7908f214118c61a1863113b20d0c4da86190686056417582f3103e26c2359c1590d66428a095c9fb0c3204ac31e49fb8f2a0d0c4ec89b50d7605648be86b293b31e541a186318c6226d24e7c34316151fee18085f31f3918c60ac86308d67131c41c463185d6104c35d92530c621b3a1a1c0f106861e543598251057e286c2e985c78b8e17fa128c5d302b20bac17986030e4e1c943668f1d085209447c446b394061acc1a187950ff6174c62b81d107c91fee4fd84a913921fec40646b386861e5403e8a0302b23d5c15782ef047e174c35991b305a220e2359c159093a0dc43594795868601f44e18a090f2a28f41f281d109051e5651e89d90f233c5c2e3c7270df6446a291c31309a30a5c1498558868704ac4e0812b068628a2255c41b0a2646aa205c34122de148a1a1c5c7025601f41a180eb1486221c0ce840b143e129e2549250881704ac0ac82eb05de3d5c8d882f3055e073416285cf083213421f8c41b20e90f9616882ae8687171c03e812b0686290c50f89d709522034922873c86870564175883905e646cc85184d084a3128c2029064837f0054511407d837e01f400a89ff1372005412889d11e2e1c9c3668343075f437c50c4343a2fa21245064337a02e117a128c3010be60eba0dfc07d019700540958a3080fb06fc065807d04a245f42f88a25142e102419b89cf06020f9219bc0cb00fa09448be8a1721c206fe03e89fc819743b403ec25122fa032c03e81bf066e17c44da89bd08120d0c4d583e5a39e472c0a4823f094e3ada1a1cf170e4e0bac1748149047e129a19bc30105ef26d487089aa837f09440658b0b00fb12ac205807d147245f4255840b05d20bac03e823f029217c450e8409094e1c9c78b83af13a901f68be82e9047e42f450d807d037e47f443f80fd033a0bd6302872f0cf6048a03ec5010f221e544e683430bb23c5c17a82f7062a1c9c8ce869d0e160d0419b83f107ca01f42ba463f8d5e1962205c30105e645f41a1867d13a50d0e85e834280f71ba403d4343939a1e542ec8f1718ae1c948ce86a7066e0d0c84c85c508160aec31f81bd2015220e81a90a88f1b0bbc11f90ca8cfb176465185fe895704ac51d917d084f43a450f40cb9362171c12885f10256109c06544838cfa1812065d17d0be2032c17582e9029208fc50189fb139203ac43d819d1e2e1c9c397870b094e1bd4818848309c1129e36f870b09121e0415ec4a30b1218d2065d17d05e627ec501878d139214042ec80eb10f6067478b88830e4a1cbc39886a70dea1ab427284e1063a129c05884ab0b8a0af415d8103090615d40e080ca89571764280878d033a3c5c44187270e5e1cc433986f50d5a0a9c27284e1063a12ac25380b101961e042d88a04819709dc0654f27816216c413d869e8b8f04ac503442786020ebe1688f9c84a30ebc2e38f270dc247d48da8159239e26ac4d98f17080e1c9c366842704a20d044d74f27875e2c2e09589c08dc30c042f991c52411171e1d789b084a305649238fa119c23d5c17782eb2362171c18281cd211e094233ecf2721c50ebe07583af0cfa1b848db920916163f4450b51b78cfa43b60958a288dc327f433ec0eb21da0ebc09592090cfa052437089d7139a40dc4e546e18dc217648da46e1943e221c2049207142a) (ReplayFast.packedGroup 6 0xb3a3abc75706e63cac2e08faa8eaf0dcc3ab52dfa27e117a96ec5110b014a462c5929122014b6e28892d98b361602936c29924d94b5e2228f46a5ab0b24166819101b6447408b4647893e191c24c4ca39dba328c76c505ba106416a969c24b05dd4b462cd8554a59f3dbc011524ba4961492966c3830e951f3619c87cca367063c8d952cb8bde166c2ab4c798832444201bc031006d02b605480ad016231e201bc033006e3172964c5f9021e116a7b0c5d7094a3d827bacf5b080e3dd2963c58d0ae145de8bb82eea58b1a4c32181d2a10f0eac8434bbf81aa2efa961c58f0bb63d8a6cbc05300a2365a94cc5f506864a6401152c18522098295fc3cf06b9426e2e2843c9ff316ac7fc85ac8d17426c2dc465f8d16197a95ecca90242357a95dcc9b0242355295cc01d01e54ade2cf82530b0105960c682e702c94ad60128004a56712040b152b1818a0ff2957c083012e0ff2956c05300a233c2955c983033a21aa954c897112612b4451502181764082953c5090ac214a20c5c0d903154a9605d81b6a547046c4c5c08300950d7e1ea832706bd21ce4c5819d10e520462848810a5433e5c119529f8706127a25ec4bd093504be097929d81a6046294dc1910235051e08781468c9b19347ad52998a260d4c2ad40ab880e02ac214529781c2008a94ac5cd0936127c1979224a5270fa419d90f78b6643dc28f5291873216ca947c205251b17dc2888556a5173c5421952898dd61d02943c38b09313ef63f78fbd109949b628086e90dfe49b42904e019c0215ba813c4c5204d465e37e91971eb54a1629a8e8ea50709541238014a50305b40b1527f84ba09640e6857ea4fb0eac03a527b8af61dc293cc50b0b011ade36686b6a4ef386c15a8e70a073144482446498bba19247e44d618b96056481c906483e307c429d47c59ac21f14655527586e215fa21cc407087149ce1b18edc855712a4155527183a2213284dd09b0c0149be0908ceaa4db1e040e8823f04d949ae21885cea4d301c41da476781461d9a017c09f005d0d2601b8348a4cf0dec24c5265810a021c2d55263812a025c2d54fcb80023f2a930c001004513c62788ce4a4bf33f480a83aca4bb044422d908f08b1496e08882cca4b30b2c10682cea4af016402e80891fce43ba92ac00101be008a928c5f7040a4772927c50d0a4d48ce28781dd243948b610982cea44f1724165521d83fa073a90bc1950621382e00091429c0f37dc7038e0aa41703b49074f87810a2162605c17101aa03da5f8cbf11f0e302a904c44b202d481e011815505d52ec620d8330811f01640b3808f00452e562fc8bb08cef19dc5ca5205830e20e28ffc17101ca47fa3c1c4b90f05480e1b9884a997f17d465f51ff80b2008a8fec187201606da8f9c05900b60bba8e3c2f91389381e30d8e06a38b3f9424e91bb87a2135a76fcedf0c363b8a8bfc5cb22fd46de2ac8a0d1e8d46d60ab8bbea34b28348f94be9850a0a2c2c043ff81060ffa0c5c18b022d04560c580d902291d3e5f4874f17f946863549062a267026412c5123851e0982888c32d071943b616682c921d3064408b448981061222865d217093d423e1ed83589bcb10dc6f24e5d86fe0eb272bc38b20e1326664c8e5706c6397281ace711d3a186c750438f8842055c1c79225093d0e3e24c849b071e055c7a5503382a6126a06dc2cd01b6173a805c08501060c427e5c5290a1a143c7d0c0e500453e7e04b835887f70f441fd4f8f833a3e261f384e49f0f12b45f44f7b9d2a3a2c1b28ca89edf17e465f4f6b881a12bc7c34109894604227b4c5f91f1d3c1e03883b29ce70be45724dff835213ea46dce711c9a0c646df4815902a236c25788d091c3238446cc4a511b12bb617c8aec9b9f0f9c5d74d8981ae173a467c5d3119d35be0438097036d35b60c484d68343069c0d0413b827605c2670c0d502e1328e30a8e7c962b0f9c58a4c5b89523dea5dfc42109352e562ea8bf896770f9c5404b1586723b62585c62f0b9d290628587e6947b16347b1407d80fa1e5a51cd1e3062a0c3a512c2f9061d286e00b80f6941b17d42ab49fb9ade316c1b28d6c8bcb17942068373095e032c8e3848688ab116c8078454939f140488a412b8ba6176459d4013802626f44e78013002a18e44e1812b137d203e11f880e93b3056424f49cf802618744e04833834605a441c480f86e215d23d9c08501060c4a3c6c5010add1d46025823a8877177421d401381e2004a3a7c3731729032e25780ca8dbb024c2ff4623820a357a261c289062501f65af8780802701f400989b1137a43a44da407d802601f40ac80d105d60bcc4df89bd101e270a009c07d0026130c06886228d9f3fc4157412b8b1a0c3c7c182f30e4e04ac17446238c4629043d98a1c8c471b3c3118a3c8d9f43a425f8a208cc3106c89983308c47328c7c144c3940603445028a09097f1634407831523c5032e2068f68802701f40ac80d11eae0bac17782af051e004c3a882d12459004e0ac82eb05de0a3c00a8013097e41942e584c30c0a1c9c36680ca8987280c06884c3141116fe2c58832897712e485143f38cc20fca03ec4bb0c3a01f2213c6fb1bfd01f651d80d1140e01f421344bb81a216fc30e8a070976287c4fa86dd147512ee51d815905de1d4441c823f2362008417582f3140e0054367874f0946))))) (q (q (q (ReplayFast.packedGroup 6 0xfb404181891e7e05340c9cde10c2a36f20a6c067033a2aea080c06715760fb444e8435099e120456c87b50f6e3bbc26b808302e606240c9818f24c63cfc6ee8d831b523c040cd8101029a164c2ca8fa69ddf019c55d83ed07be0f6c1e88eef159a159477f4d0f95aa019c2588abb15b23e5456b8d0f0e86331c2598a909a1f2b5456c8067157648fc7e48acd05e63bc416d91728a0b0bcc83c44b1954212c4562850515ae2b540338f95157514162f5850508d628e62b390c08a0b2b5456c8505159a372c3a186f5113a1a5e0338881157514162f585090a0a113c2e745058a1215848aa8d33052a07e2259c0ed1259081e10381ce89632b542588acd1542019c55d83ed1f2a2b5c259846309be2a4488786ee896715940338abb15b248dc778915889632b646e584ff25864a2439e86fb06c2147a19fd397102d0bee2f991cf06023cb214ed09d0c0107e61ef85aa80cf07e418a863b15ae2b540fc89bd0c722b640338a7f053a198c56285d31f060c3c39385b10df61af47f0429d95aa3d7c56641f980ce29fc31d8ad726aa2b52033c63915b218ec56b85d315aa1ed43db939b14722b147c18f910d3a1c9c396872505320a6c14e86fb0c961a9c2d9859303f23f5c321806705f63d7434b83750a0a3ca217dc5c3054e3ca428f833f03a5019e0fc8acd14aa081403341f98c762b5c31c8ad905f612c42f184b31541019e4de83970f6a1edc7eb81f90cb64e7c496806700e209cc1138d0e896318ec56b863915b20bec2f18a6b125a12c425d8aaea7472abc9d0ca6b214624b29cfce19273b13cc70d539b87c224b46bf89bca7270d849c94a398c762b5c31c8ad915aa26f43318acd0b1e28e27f0c33b222a0ea485385051fc200a4399c7330cb94e662c785db21a14e5e7dd851e8a5707742955395852a08ea9c9c4ff0a714cfe99f8ee8989b0a4c78982e89887310c62285971895310e2c6858f188531266248c4f0b163132985d30b193d4e466e28d65024232ba9c7c3d308014b160de8029258940ce1c185850b0617343138498898f131c819538d8b3640ba9c5c5110a2a0982944c4ff1b964a2427544278b1a109c88c42918b0a15fc14885aca1a343442d950f78b1e43da9c4c41108c210ca9c3c5092355115622d80d308a94e162c787ef251214ea9c1c257039d4e060ac91b0a6ff36bc6a68121190d0a4e1498208a6fb063418942d585aa0aba9bdc1d123094de6262841920dd439e27e85bb21ce16029bbd3310b9a4a7a8eec02123b94dd619e833b17154dce0908c54a6e33dc4079536f88260e0c323532f8a164cc4992910b038a099c9974c7f804a00a40158c7ea6db405c1ab536b803a03d29b4c0e50c814d9e15680f68f0316343c053658176444a84ac3c521294d8e0fe8f68a167035c859536185be1f72341d0750d0507a682981e90a594d7e06a8162a6bb341c1ce8dd0a6b702d403a5359a02e0d6a342c4a90d094d5e1f683e7172d4b969728a9a98672fc4619535587d21a729a9c02104b2097c14885a4a6a304fc798452ba0a614aa9a7c24f04e135661f585b2865f0cbc1c94c0d98263034607410d821a35629a6c3410a3d0b4e1699078a697144c1a98554a6930b4c7b4534783c60f929a2c01f01e54d0e2528c029813302476a8c1aa683338c673861b196d4cfe990836719994cf6288850b0ad12d4628b8b9489170dcc5a8848aa1ef13fc87b52bda57a36fa99dc58b0b651b6620686d8a6730e2c2bf533786e249a299ac19509ad4cce1278584a6630e0c2c2532f946a021405c8f6504b54cb61d6932b876a4a0605c8a34a387060c06a91c28cc707944084181877e060433150b1852e42c2458c0d52501229645282f9116140460579010a653138c2d683d90b094c9e02b9206896f137425b53258a1614b27d8c0c51f6107ce15a81f2a647126c1ca513985d609827e2c54d0aa6173a7d8c28b1f890eee861826086ef0eec1908376801300240f94681816216c414f45439f62117a0a5d1390d02052a29fc5430a7d4c869908cc106ca3b62990c36106c6336a96fc41125bd4c7e17c8ae6a63b0be4574444b889611042e751c7a38e27b25bfc53304792bb65768b7e96573c5c595531b89fe14f28b3c5f908b1121e20684869943459c650531982ba0baa98bc2ef031a0ba20d2c1a509f54c560e884b4a4af135492b809aa6270d941b08cc4a62310448d5530f840a08ea920c3eb09c9434e02b805b21a5003e86e800f00ae006c00b801901ea47fc07b448786e649042435257811a495a89ec05d00b644f2986d0010b054c2e6db81211aad4c2690780f2a46f17b491b530780fe012a178c05b00b20c04178530580ba016c2c252d18bde1444968530399fa40541d953019f2e09ca629c27104e6314c7d652ff80de09c41258022a5fb099414482ef031a026a97dd2f525f3092c17452f7882610cc2798e5ca5eb008c0af82eaa5e70dfc1da4ffb8a16007c12790491ff60bbc1ec815f07194bc602d805d1ff54bbe12784b504e2455e05b80749f7f35fc9349157079a3efc7fe87e69f7f35fc03886bb02b205c409d81891f7d4bb60f1826ca5d70d0488c46558caa0192971d2e3152905f6887817ca5d30df42bf52e78abe15a2972c3ed15454b8e1a08a82a5c31bec2924fab8b124122470c3ab01720f341fe4815902a23844724f2b8bee) (ReplayFast.packedGroup 6 0x317a9a5c06b22c914ae000852aa67f092c038933f065a0ed299fc00101ae008a98fc0010e924194125877a9f4300047d04145828a17fa98dc0d3022d38ae1b18e2a8b7f141c2df45359d16386c29a8ea0a62b0e641cf8d38a62712b474e52e798c20ad465b4dd386c6374a19fc33d09fe0cfa967c48107194b2e31c847e853b175414e52b7896a0c4214ec58b05394ab60388272a4ef49dc6af5289a176173483752738b0200528f4c77b1ddb095c1774cdf88263c62005c00b19be49cc776503b98863b2a668c21125cd002e005931319a13aee1f383ed168928e623585eb147115be2b785b29c873b2c75d856d1c85070e28781c30a51004600f80111fe60f920d2c4690349392e146826c8fd301643f44d17a3d240ec55440a5814a34940588d16814b028c0528e4a87ab0f5463c8f46a50b3b8477983611dfd36ce0588db299f3013c02a8cf8892312441eb91109b6702bc6d9527d811247cc18843c987922e526edd35d1bb52c5e2eb8b16972b2e5496743c780a20f1a93dc5cf0ef7108420f80228eef1dec93d88ff123a41242cd8776a4f7247447f824f0ef6412493e927b265149f62cf8776a2ef4ccc1ec90488ef714443bbc92f125623fc48e824f0ef61ddc8bb850b05d24c5c494927d12624a142c4858f0b0624cc181918503a212d49a780b701360df49775285926223fc48e85d5053a461414c9314a4fb45dc49592850b1e49f2942c91d11fe093c17482f30a1624a449592850b6a0a6425a81d11f7a49f2942c2f30e263c7485a927d8c6e24ca8bbc91d11fe4ccc82483d90b1224ac127892f0ef61ddc91f892922ee16d438a86fb109a074425a934f17d202dc98b809aa2ef247447f8299096a07448c29177126149ee48e88ff2072166c49985890a22093c174917705e60c3c498523f948223fa8bbd1772092093c17493170e5545de999824f234617b48ae91771e3241da90ec33b0f35475631c847c993b32742d88cdea35f14641268580a2ff139c1fc5165849e09ba616c88918591d1602d8744a2b32e1c19e8b9ca2ab020c04b8400a0772b042578a9a8adf0e642b74ccb9eca332c8374f279f1640ec8fb4d499e4e3d0a0bfc17902fe35226a8c033006a354222cc41908b1450e2b48e9ea26f3a9c9428e1ea147061c0da509d9e8e157a847c413084203d2846c8390619312606284008d033a846f98e951d161a0470d4c4398863122840c24f24f141e61a0916f2699416e03891368d6f3d6c35b8368a04313fc88a4fe1849a146490e4fd7849a073a7e7d36d0abd3f2621985cd0a593eee1268519039d18862ed84a90c413ed61ac845e8d431d9c3508fb49f4f008c28c911c9f2b0c8c8494f5d87b20e327a9c66315a53cb618890789e4f423c1e44f0d83b2008a053c2f91489001e05380068e07389c3818e428f1f142c2b3878e954306744a5417582ea2a82378c6f113093c067898209052a49e2778d31f16e52c5e2ec85d3162d3bbe2808ba2983b2fc460e4ecf81c6008a0f9c28103e53a262ea931a9c9b02e493e438f803a0e3a535c5cd14d50dde1cc83769bcb03149c7403980724d925bfc2e323a92d462fa934a95b304fc0254ad7818a4032096c12d1ea52b5628892ca959b145495b413382664082562c3d924f519de2fe8676957705bc9ad4aaf809e4ab21e3c3c71bc92a861e08f2694ff175c8c34a6b883e45fa065c5dd01951ace8be86b28cef174c33b40dd892e037239cc57f0b0a0f7439c467196fe08ea083c13d1e61002633886950012041a01dc03b00b607140698023051e06448208fa316a2045a1a3c1bd258a0d1a340c1bd068e1a54351828314d61a047264a6b86ca32a41178e9e913b063484648578b960b323fed321267e3b3a3dac7fd1d111c762e493588de7039c32046f1833a21b22c8c34120b512ce8d786ef0de21bec39490812229019e0338ad482030c6c42b40678202019c2598a910b22101c2048aa1155e18f426293a08b23040456b84b321322a4214dc29b0b2216d2282c58923d512ce28284b3113916de8b1904e8a0b040456b80671576067401ec605007a1cba0c9c29907c216e2080c63702022b3456a806715760fb456c81930bb6163c7b185b30a0a12b4550417d89fe45947dd934c82032b5431b8a6b125a019c55d8ad90de62a441f6871d155e05640be8a7f252a0ce48348aa121461064251810123461ed20bec06715760fb449689bd00e216dc0b88ac5032e05f238ec067137a2aec25491530b6e2b12379c06715760fb456c871d00ce2aec0c984df0de61bb43258f1d0b720c547e491d308c62a8238eca6b125a019c55d84a309521aec55745b78c6e2b6456a806715760fb43318acd09c6163c2ed871d0b6e2a8425681010ace3c3238ec6130c223c2a2dbcad50c6e2b642c785050b6e0a642b381e51e163c1411e846b1e61141656c806715761c4c38e8f1d0dea42d42728ef1033a141444e4ddd895a4562687d24f0a4e143c8a1419385b2064a17ac10505e91ed62ef8a548d2f3f3c78d4595838a4b022c9c5df096312a48ac419ba21e3ada0c9cad900ce2aec0c984a3095a12a49d18aa083272b6452a880d0e7e1d0c39486f50d2e22741718f1715ad053684b872682032b5425880671576343c0808f9515ad04060338abb07da227421a8101029a135c1e88d6f033a064a0a6c0671576)) (q (ReplayFast.packedGroup 6 0x4d1c2fe8531061a392c8ee538b9f064f3439651dd9c7a3b147048ee1037a0a0401681d307970f2c0fa4e4b83c651cc9c5936b08fe4774130808505422b64725538ba1a6078c956926926d20a8476891b6a3bb078c86993a126d603d485980d528e21e0c27994450ab118be9a385fd03c614c423d8e091c7a06f4770802d03a64a743448d8b1f5209f40f981f5228a391c76282751e164e2c18682610c5e4772a3bc46109e60eb47a3800a8dc3434c07494730dc217bc32093c723ba51aa370d47321a617f40748641278e51dc21985cb0dc151de218847d28e246dca3ac4f3075951ce0f1828d042609b2a38d265009613cc7cc800aa8d717bca35546f867a0cec59f546d96b20be4571546b8c824fd2a34d1f328cf03a49e352238a26488a93ec08b24f9519686484190d35518e2fb82d1040a0b3408883f11fe151869f891690c81517e8f9941ca8873a7c9eec12f1b15426e082909b1eed2f9e182830386064282501d3dd055d0de61bc91da897b280ca2b8a08825704ac30187270d9a2eec7e8842917ce10140ac84bd27a947060ff944284072af444f8aa3033a138434b84a30d762ac20fcc20324c607e48e0545d91d62f3ca2d90df0d663042a2dc19d09c2048c2518105263e2ed45f1d0df17c5516600a89e2a8af163451254558bde49eaa29c06724722b4aa28c5131761513e61d8c37187e51362cb8a24a897214c81e883ea893055c3c147738ee6019aa23c64127e14d9616e9364a88b3d541d654438496073aa20d3b11e292fd65e7871917e950fe4b3884912e519361a0864ca87b163461c543b8b9617348ed53b184964ec2a1cc3d30b551cae0c6872a97d7437c4248beaa86f0bac17481512506026a0aec15d23661272a1ac15d093d392e725823682b70ba4175824702b6026a98ed1b310712dde98e8b76a30717648c1542d8baa50b2a19c0e720a53fce7f982aea863131c20c91b523814f9e2ac916327cd50be4d6801313714f9e24c85cb27cd4df600a89ac8c9f2404486890905f2193a820c2af20824df47ab5041855e41041745231851248c2a16c5d70bb22c3a095c639025550ae7cb8236831f063c26b5429802a27a2a13c1e70a6d509625183e11bfd508e0cc8ab0a8430ce45d0541f810a080c3a8541d85ba0abc0ed80e10c8246aaa0dc6410aad50660c59258a82f06bc27d5415810e0a92a09cd8901e9504611e82c1046d445e2629116a81f107492e540d882e502e0ee9260a813143428793e8a80f065426a540583ce0f9292ec5f924b9500e03a826ea80314346a453ff810e025c0da4f719ee23622364c6c918693dbe7b88f6ea7fb03ac48153fb802a145c5ca520381e2240a46eca69268e279245bc8e911ba23bc90188b6a7f3104422f44c78832131a93fd27f0b05191e2098646a7ef4c6c16653f59e2a173a9f9c083010e13523a9c0830ea54fc620985cea7170a3c9c553ef85fa0bfc04d53ed8866105476753eb8b9a10ca9f4c0e924c14f9e2e68556a7cb4e5c00a53c58be60c049e282faa7c7034c16640db81b643b29f0c1fd03b608e28d5d0b323554f7e20d869a96bf1c9478e87270e161e045af8796a7bb3d5c9edc0d501e94f661c0932ca7af1c9478e87270e1605648f9880d094641943a4874b047e0dc4818800100cd4f560ac846d263e4f4e0ca8838a7a311fc08a845d08ae0d4c67e4649820a19229e7d08500cd4f362c6926ca79716742cf809a800b009c002509da13a40ba9e4c18f05d54f1e208869aa78b4d6c7ce53c385420a8c04d53c1809608da9dfc07504d53cf60428f3ca77b17bc2cd8634a7773a3c74c93b986c23a0a0d7c087012e06ba9dbc4cb01354ed67f68586873b0e741cdd3b507360e6468f53b59cf60e7c691439d9a4a3a4c1ce8e7ca7670e0c86c4193832635fa6dad2bb1b694ec60ff91489f3f3e7c7d153958b5218d2802c239200a08d28f4c28b27293f3e2e68fce800300048f4474580021d123f4c0010fd10f2600083c8a4f7000493d477b80021dea5cac00117293e9e0008fa69f0300047c04f0d80023c32767c0011d9d1ce600087388de70004379489d80022272687c0011a1d07a600081e8a167000485946418002190234dc0010d354da600093688d070004341532780024c9a7d7c0011f5d3ec60008fb0a163000485852fd80024bf297dc00125f54bd600092f4a0a7000482952578002495a97fc00125fd330e0008cc2a5170004945529980024a6294bc001252d481e0009206834300040d051ff800247fa0dfc001037d3fc60008ff0a22700048894fad80023eb2850c00121411d8e0008762835700040d54fdd80023f727f9c0011fe5026e000809a9e2b000478a539fa1c607449cf53af82b2473a9d6c51724454eae16e87dca7533fb48244697894a1a5a819c24f20ee40cc9d3d31726bd4e9611f829921fd4e8e85784e4a74301c4138526d8c9649b42da539f9afe49a495680c522994b4631d84769dcb463c75b4ed7a5a23cdc9c64da59dca3b5c2428da4816f2fa405b82a4a7370b741574ff79fee0b9c94f4fe787be3f9a7fbc3832662160c2888ff682cb41bc96685cd02c94a1e000815923d241920b2c3832662059424e402380021dec9438022a72f173c7f6c0011fd94e3e20f8498a6cb0384367535d8b3640e2367c0010d9d4d6e00081db1fe2145c93d5355836a) (ReplayFast.packedGroup 6 0x144c0e88913121e438c62b87010b7a17442eb85d30bb21b4c93d891908520bec57d412ba75603f2093c5c70b7a466a07ec0fd024e279c09581d103ce120c4f1412b81fa049c48180f113ba0f944e285d90bfe1c9c887881113c5049e07e80ab23e6519c093801323e617d49b480e50c0a173c8d58727080a1b3421489ff0ac614aa093c0fd015647cca33936b27b646c207ec12701fa198c302872f0dea04ac5b388ad033a139433183ed16dd04ae07e86050e5e1bd439386fb080604ac09388af22324e7ca37440381e204ae07e894f0cc62534093934710c22a844a589350c0a1764397919d0cf61bd44ef4127815603f409393470cc6181439387251e3a04ac5b68ae716de176431c857282574d1c8878b5316aa18e44a84127882203a4869869a81fb02ac09581270bfa1814393872f0cf61bd4366812b28d2198c2fa84031302259c4348429080a03f42e744038d9a1beca34812b26d64d1c2fa8403231e437c21484050b9e179407e8863087a219a07ec881033a128c09180fd28e11796a34812b26d64d1c4aa897d087b4f4472f440392d625944328a2d223104ae0f191f326d203949d841278c0a1c9c36680ab0cc64d1ca34812b024e263c49d899128ae18e44ca412b8b7a17642148938824f17f40558663268e51a49b581270c7225c2093c6391cbd02ae093897f024e02ac2f2801515ca02ac09380150bca47cc480890d10ba24242ec819d0c9e100c34b89190946242c2f79460824f22f40558663268e1b84459812b0bfe1cbc37a87250dae1c9c366812716ce2d3c4568ae716ba3d6c203819d020a10f41b084e4824f04ac2ff872f0dea19ec39386fb115622bc88c9097169a22a4571819d020a13941b38126915f2dac5a988af1dca06749d18b42915722ac5a58b5b033a463c27290af168122f60558663268e1b84459812b0bfe1c9c4a6910f128d22ce07888a7926a25244308aa105e91b869a386e101e2181439786f50cf61c9c36686630156229c459884911862f1c4e88b00916747cc4698bed28b62c32453c1e323e61b849b491c11f4202ac2fe934701e211e415786050e5e1bd439386cd0df64a7445e85d71092258c88c88b315fe229c0ce8403242a128c98f8afc9167181439386cd10921c9478e86df168a23048df88cd0bde49ec2e788bf065a3d847889269073222ca5a2c6050e5e19ec08282f5024a362c18d8041045a4aea4b1cbc9160a274446348bd8dc203c430287270156258c30287270df64464078910f0c0a1cbc37a867b176622f4516c19d13bf13941b3812892c7443c5dc46e18c0a1c9c36693470cc602ac370943f0d9a258c4248965127221944e8c19d05e9258e88789628dc302ac8f981e3288217f48fc40ab81561b844bfc90312fe17dc10282d105920b3407290e892ff240c09580f10bfe1c9c4ee909713bd1b862f280ab145a18bc4bf80130dc22fd44e894570c7228ca572c909120231444834a2d81e225fe0558913122a179448094570c722462370ca2d0c5f158ca1345e58bee081416882c9059a0bfc98d412b8bae176457240ab8c7204ac055934703c6198c2f286e10fba4ab4116862e92af255c5aa85911689255e4a8859115c2515c5a4495196b2515c57146e1962e17fc3928f1d0dc225442b98bf492a351bc8ce46e1962e17fc39386cd16862d4c887921317e51796078812a8ae73bc43cb8b7282574d1c58b80ab0cc625344a7812b0b8e251a095c663015625340f1812b12a24d1c4a78b170bfe1cb493685890e4e1c2c3ee94730dc208b4136823f20620dc41d683f509e610cc2e58fce82574d1c58b85ff0e4e1bec05586630256198c4a689cf128904ae58b85ff0e4a1a9c39386fb1eed02ae31c81e3055e4d1c2b986630bfa255c05592ad045a084ca3a40aba3e64f5458b86010e4e1b344bf812b0bca2fac0558be28bcb2e144618bd3176a2c042f28bc0825747cc9ea8b170c021c9c3668b9316be04ac42486d917892e4e58b86010e4e1b3437d8beb139e2e3a4bfc7270d9a303c4bf8beb015616445c9497f97ba2ee436c8bc292e318044bf8971233a25b41a0895c92e32d7c4b0859112e125fe4c7895b0b2225aa4abd347162e18043928f1d0e4e1b348f9895701ea4f4c06a897f05d60bcc3cb8beb12e1255e5fa910f12d915ce0f191f30cc603a4a2086412382173c9f4946b0ba2078c15786010e4e1c2c078934712ae1dfc97b804b086651dc279822d075a09b41b8823f12fe15cc81889950b1a26424bfc7250dae25fa4abc6010e4e1bec4ab899f12ba273c4c849578c021c94353872d0c961c9c37d8f7728f2255c878858d132951e63008b5f233a0cec4b04f77931e24fc4ad886d134625dc88a82f90b863ddaa3ac47b1c1238f40de87328eff01bc3bf53d18832131481393d10d0d51c623f8f429cbf47cc31e93d30bea03d48d580d501a620e404b84c11cbe51d47a1544589e60eda9e9c0f5003e03545df93d325f5303e61e8bf30db2303a4bfc9a310da24fc4bb80cb12fd4ec68d593b10d35477619d8b88a33f4c5c8cf4cb99d7232e41b18eae9cb309cc72c82709dc74e849568e59854209825d8c3531761392e76c8e590b623b8a399c39700e234fc014873300d118be0f185310bfa51cc317863908fe38f47048ee123ba06f401681d30d123ea48a286291e1518be0f194730c5e))) (q (q (ReplayFast.packedGroup 6 0x192c37587270d9a17644248a13141e21f4283829d0b164cec18d853906ca04a20a2c14500d2134c08d80690156051414f8f170e4e1b348a881e7045a09b411f884912f23c9c4ba4503a1ea3f2a14fc0e503d1051603480ab02363c5c39686eb0bb204942fe847b0ad2171c0a2829f2316510a14fc5fd228615a478b872d03c6075c434894f020a4f720a2c14528423b820ebce09255a1ccc10981bd1c790516770833922b216fc5c84069824a03ec09285fd08f60b9474f829f0ac63c5c39686eb00d2234c4dd4069824a17f423d82e51d3e0a7c2b1851d023607946f985fd05ca3c5c39786f50e4a1b5c396864b0e4e1b3423d8145072e01c4693802900d2197c0eb41458bfa0b942ec85030c72100c9098145153d140e2fe82e508f60fe43698e951abe4b9495193210cfd0a7e09285fd08f60b9474f85030ad1046e2ec81250bfa11ec4c780ab10d614f4082895527ba089c118822d0436046c50289971401046e976823f053e046408d90612536007404a9138853f352c6aa8d4f18c206f413c871b01521a243468fa90d4607d4793829e931f049407d8125131e26c24cbc5070b16461c4fc498f824a17f4172847b1d3e3c5c39686eb0bb2263c2b181e5152609ac547498f824a17f41728f170e4e1c2c37d85d90f0e17f423d88c312aa2ed24bfcf170e4e1c2c37d85d90f0e2a324bec849139525ce62b850112d707443704287850e08224a7c97912ea25cc462c58b24d921ae5dd8bb71e4e0a7415989f890d31764437886b10d23c9c14e8c5710ba08fc14c916c8a7b23144648f27053a21ec159c23f05324bb2066c507019a0d2c29e82b30cfd080e00a89e683e3141c2cc81f0824b080c4b5894f0a0650b42ff872d0dd6049452585bf14ad25c638586fb14a2438c4e781d10dc2291a4b5c203024a140c529496583ca2576a19852c840704944ae89650406140ca1685ff0e5a1bac469412581e204924b2c203024a140c07889ba92bb080c09280f11379255694e8622840725542fe8503285a17fc092894f01e20b941018aa312b20512101c5070e5e1bd439686eb0b7e29fc53687730c72080a0a2c1451545256679393a50539051628385ff0e5a192c375858b267609ac29c814503a207941b090a71721255628185fd285a17fc396864b0e4a049407882e51e3a2b3c534945312aa29f41f485b9020218e455c49559f7e47548a1495184da09cc78992a0929f0494478c0f100cd234e4d985bf137d049646981250a0650b42ff872d122223c448a48f58a5a43aca0448f18dd616fc48448d3824a244a45fc19d130d04962fe88bf05ca0494281942d125a24bc0f285ff0e5a1bac495826b8a0e3c9c2c5829d047e14ec14c826b03da4a8245fc1250ce703a40f441258a06234c2fe85030ad20494172942d0bfe1cb437587270df624b487181d10ce624ac551834b1d1207b480246738bfe1c9c37d91190e5a192c37589491255049628185fd0ad250b42ff872d0c961bac39386fb03c6049447a8673036611f46f386f12232273c45f877f11e123d65938b23164a16fc586467383c617f42b4942d0bfe1cb432586eb0e4e1bec3399119139e22fc3bf88f511e3012c21984f1082a0d6a45fcaf712922bca339cb2d166618e458884ff23922cda092c0e90232140c2fe8569285a17fc396864b0dd61c9c37d8125036611f46f38d8b0de2193c88c92ab129221bc0ce810517dd049607481190a0617f42b4942d0bfe1c9c46981251d3e362c45f85010866101420a867306b60acc27882191c7922fe2fe856901d204646c5942d0bfe267c45f810511e20d2c779894b86b60ca421948d3931e50b42ff872d0dd625cc4c885bf1319049628185fd0ad250b446988f50bfe1c9c37d89cf024a257247ac1e30efe012ca3b41258bfe1c9c37d9119139e1cbc33d872d0c961baca2b89491296049431c88f4824b0414092804128ee25624a5c63917f125262c593932675234ea1685ff0e4a3c74460c99f132e0adc31c89a2917f1c9478e8bf7056e18e45ff48bda6fa23fa0adc01702b522ce2849400915f0bfc9e448ad85a24f82387d0ef263d130604f870e896f0efc25b41a5898206921c7c01f071d22ae0288cf8915301fc97f402f804a00ba433c05725f90d26014834890cb05e480844b782f212da176c2ed25e9218e8758d0e83d343d40f445e185da4bea2dfc5e10b7d218683d8ab6901f18e421e47878a02438c4e785c703a21b8453946d38da6227c4479201112d1b4e0828aa314ea020454d45038a061a5e2b181ee8a5718e44e145038a0603f434b852a8d3b18e455b4697a3ea1814397867b0e4a1b5c3538697158e294444c8a9d020a0bd418b81250636426c1b2869c8d2f1814393870b0df6140487189cf03a21e1c34b86e10da51e1e00989ac8da729d4369888f05ea067453c46e1a742203c934469794ae1a5c52346d38c72100a281c0fd00cd0cce19985030a3d1a5e81592ac8a5703f429580fa8c9f21a40ce89808bcb1e1c493452b81fa14ac47f4573925e515c499452b81fa17f4331892d0c0a1c9c37d892921c6273c29581d1123e11f4453843321d65102295c6050e5a198c49789290c724f34499443d95962944a2b8ac688072a045239457150904ae4fc89c90c4621ea07ec0fd02564ff409580fd05ba47cca2f80ef26ca0abc075904b0042) (ReplayFast.packedGroup 6 0x4a4018808101fa01a414f81d515ce2b8c5748aeb1dca256457041d58bfa0a7c0eb86b30c0a1c9c39686cd0e16192c0ea90df08522c6457885bd0b210756583918116062c045779291233904a60788080824b00544e24081806226ac2fe82e50062181439686eb024a02040f286630c72254414c8a57012609ac4f78b30824b00c430287270bfa0b9409281290a3a0794331895108fe0a6474f8df3045e085c6548e1b004e06f40ea86891f5207dc14e8a5682531c2c37d8a510a02438c0e886e114924d345234125a41e2594040c03114a21814393850112e100c604080310bb217fc3928f1d024a03f4460899f0bb217fc39786f510da41ec4c24081806217642ff87251e3a1c9c3668069010210f407e80f1040618e409484bd13ce12ec86f8c19056e305225ec5d90bfe1c9c366864e887b10f4040c125053e04940f180fd097a01a401885d90bfe1c9478e87270d9a020431c81290bca16442cc92ad0532193c857868a8c9f2de425d90df182d179661d8c35056e30f22cccba9174e0adc5d5412997b604a45ea40818bfa02040ebc1e3255a0abc116847f03ad02062ec85ff0e5e1bd42cc867d11d230ec6108081173d16664638bdb171202045e444bd81e2049221ec031137905367b880f4824b00c40334045867a10ba018c5d90062011407e85ff0e5a1bac325814d024a245448885072676162c2cc843c824b05342ec85ff0e4a3c74396864b0e4e1c2c092804503ce03f401888f5097914f61f689f0897b245448889050cf64cec31c83eb121905362ec85ff024a01140348727097a1c2c018853d09a603f48a8822d25da08fc31c814d28ae47dc4ce453da1a6079c2fe847f0a5a22cc0699052897b04943398044887b31b448341f1a3e64fa2022c03111fe17642ff872d0dd600c409285fd03ca198c172892b04d624ba018c1250bb201a42ff87270e5e1b3437a8031053e07c407880fd087a011425d853d28ae12f486f8a208a7b281486f8a1c83e30494018829f0bb217fc39786f50c720116a14801510ee41ec4f04031806201140a2c9bf28ae270a022c145006317f417285d90bfe1c9478e872d0dd604940f286630062176402281818ee6427c56e404584d6514a018c5fd05ca07943318951053217642ff87310d5a1cbc37a872d0c961bac28e86390a7a11fc74f8df3045e085c6548e1b004e06f40ea86891f521764018826b228a16d2018c0310f76227c55e8acf008a067444081f1063a0604272453d8c72483c4b2453987da4cea0a2c639117904960a281250cfd066647f891501fa17944884125828a0494034853d285e03f432785d90bfe1cb432586eb0e4e1b344f18a2b145e45f4283858b267614e450c8361033119fe29e890e8cf7240c48891ed1231193e515944d146510f64f2944d13d905160348f170e5a192c29e843d01fa0514a279457187226542c58f6d12b20dc433f8d5906e630948128c12828b10f407e853d024a10942fe8569028a18e423f81b30c9e379a0a2c639087a03f42fe856903c614f4092842508fe450c0eb83f90cf6051477f467b9e2e1cbc37a867b0e4e1c2c36684250d460a6418d90d325da1a7411f924123ee307a351cf170e5e1bd433d87270d9a10942ec86a310821a72351c68b053a0fac60f469d984651745b7467f974a51345ce443d8a7a10f45638f170e5e1bd444c907b0d3917962c5933b0b330d8429c453d8f22049629e812513fe14f4092890700262772092c53d024a03f42ec85991e2e1cb4375864b12ce46744b4894912d91666092853d01fa3c5c39387250e5e1c2c78e86f50b32230c5e5850703c62d3c8f68bd30dc22e147c78639178d166678b872d0c961bac393870b0df617648ce8973139e2e1c4a48b8a8a7b049407e85d90bfe1c9c39687250e16192c78e853d01e225344c8898d23da4cec4ca83ed0c72260229ec5d900d203f407885ff0e4e1bec88c93890e5e1bd433d872d0c961bac29e8949255641644c1453d930e28b4437414d934e51344cc4125824a50bc47f4125824a25fc490412580d2049449485d90bfe1c9c37d85fd05ca446487181d1271217940d98dc3029a1dfc2b4853d009631ca29ec36306ce36ec6de83550801053637d89cf123d049603485d90bfe1cbc37a8125101e22644308ac6828b2e841f68b98824b17642ff872f0dea1c9c38586fb12e64e244e78a8114f20fb4447905514f1046e26693b681573cc41b18cac80d302ac0348b11024a1c6458240ab80d202ac0a68a108157046c055942d00d217fc3928f1d0e4e1b340928145029a2fdc5b090df17ca2fec15b8bff12ee1c3c315846c829b0494034811b015650b42ff87251e3a05340a2cbb917aa258c5ed863902530adc5ee411b80ce01a60928069023602aca1685ff0e4e1b340a2897d0251051608d80ab285a17fc393870b0d9a01a4092812910922c4c0a28b0e856708b49564145853a0acc8fb411b80d204942fe847b05ca3a7c08d8563028a272c52b86050e5a1bac2df8a52828b17f423d8e9f0ac650b428e86050e5a1bac0f28145162609ac58741458bfa11ec6f98e9f12a208bc10b8ca91c36009c0de81d50d123ea40fb855d0a0e166453f412995f62c0c3c98b068237181439386fb024a01a4524911b212e2c32034c11b00d202ac0a28128819b101c2ec80cc82533c5c397867b0e5a)) (q (ReplayFast.packedGroup 6 0x32b4344c3671d0519fe2c690d087df1ed41f79161194d19f61fc87fc8cf73c2c73385b11dfd19ae21b8e90898f32b474c83651d1d122624484c68807100c73f464f867a45bc88d45c787ce2eb2263cbef186212bc60444899daa4d0c60443ef9dee0fba21ed0670b71100e65483631d1509fe1f4827e855313fc83c429d98fa37ec63d427f86720d2c35b426ba0a644720ccd1890c01060624484fa828b4ab49d08127850a0eea092d0270d0e0dfc0ab9260819b0494066893f006300c407580cd14aa04960668127120209fc0924127853a049606689ab019a246c09381250062431c06f90530fcd049e01880cd024e03ac9d58900824f03340928181024e294448d89ab0552174c31c8a5a824f294430281270e4e469c57740e3a1d614b40719052824b05140668031275604944804145833206040a280cd117a09ac48d8a4514921acc85e8a4c84d747d4398891a8333051406686050e4e1c2c37d8a51117a140487181d10dc2246a0a2c199028a0334018826b0cfa2402135c29d0333033448d80cd0c0a1c9c36681810bfa2914524884921be292c2018a4c83030334018826b01de246a0a2c181019a051449b893b1dca24e20a2c64f0289060601880eb028b033448d80cd04d629445248ee5148d03360a280cd0302244a0a2c27f0289064e0ac9294830300c40758145819a019a080c1d10a41033601881810d3a040401880eb032618e40668144832700c4066843c8303176430080cd03021cb432586eb121e14040cc919c830300c4075942f019b00c42e3867d019a04062ec86010e4a3c7433d8688819b00c4075810100e200c406685c70ed6064c26391270832432435992f30cd611a431c9449097206046ff85f507ee3e04629466b8bb229b433f8a648327176430087270e4a3c7436681930c7219ac54b9239152519ae335923921be2ad2335d0df1561064e2ec81930bb21ccc85e8ab08327064c54945c780624eac01880cd020219ac3b589210cd617642e389288cd71764154866b01d6299a335c0ed0d6603ac54690bd15550aa630082a90e4d11be280896b21c50aa638589728203176401882a908de03bc0758101120e1804393924512150406066810108de00c415480eb08d2409425c841922c618e47e689190cd62892237c2a911fe00c40668101055218e423485d9138626fc2378600855300c49d585d90c021c9478e8101055219ee49792390cf50aa60668101055218e42ec86010e4a3c7435184bb0eea176430087251e3a1c9c38586dd213e48e433187728dbb2b7455a837322023d4a351ca71247229b2154c0312756040406693890dba033408093890c720aa42ec86010e4a3c743518775950a48e454046a38bb218043928f1d0e4e1bec97586a324722b1a154c2a914e51b76490891f0bb2180439386fb25d624a2351c5d90c021c9c37d92eb159519ee31c89328ae708fc14c915e88df1c9478e872d0c96163491794250b650aa62ec86010e4e1c2c3d18a8d14be14048ce8f29005a0cd423782a9151111be8be93d7152d040606685d91e2e1c9c3928f1d08de040445e870b0d9a00c448289030eea03bc483859121be243c485857308323d5c0af90530d36453c33d446f84fe04042ec8927123e1b4c49742a986e60aa40064101806203ac2ec810114f219fc540410188de3c5c39386cd019a17642fe86a30806368c554935702022ac2237c03101da176436e4403a2fa18f213fd3ab0061033601880cd08de100c13f469d83ce4e6a2b9d1f301c214ae829852c84ff4eac2ec86010e4e241c84b8908801b40f43c6903104fe0032237c64f0199100e01880eb019b03342b980cd080626fca2b852a880711bc06684030c72198c0c0c5d90c021c9478e818112b2514a201c69d019a176430087270d9a18e4201878728ae2a9c9098a968f0f2a8c9098a92819b0334344c5d90d110336066869d08de176445e87318e621cce4ac873283272a2c0c981008e67198c33f8ab88e632a8c38c8a92819b22f434e846f0cc6176436e86010e4e1b34398921301991cc654d8a750da62a8a36eca8b14e61b4c54940cd8bb2180439286d70e5a1bac5398a75019a29f234ec0310d3a03b42b9c6390ae51b4e1f581008d4729b45328ebb020111be23786a30bb2180439386cd1242212449146a38d4611bc54e8c5115191a8e23785d90c021c9c38586fb0f0e50ba237c69d006211bc21987f1082a03b448e88ff01da47cc2f28ece8d3b00c42ec80ed0d1324bc493867f87da0406080868a8cfb03840f4464f81de00c22f2c24b0b7b4e9c1774599a816204225ec1d1025110f607588bc853b03ac018426b81da00c2101c58d21e107de2e0909883ab1424988419387da2a2a040c19d13f901a607390eb20a500c60188069127e00c4034808101fa2cb40c9829f13a5064e2ea8b330c0a1cb432587270df62c9442681d101e22c142c88af513a604a60c992ac810300c452a8069806202040348900810300c404080fd03c601a449e89411f16162c793872d047e192c87e826c810300c448d8069806201a404080fd0252075431c86dd0e4e1b344e280f10976075e4e490df139907560348081025203f4018829f0c721b74393870b012603c40ea8ae712e6255a0eac7270d9a03c425d81d521be2c6c58c8b5f163d07565838b0116be2c22094c031024a) (q (ReplayFast.packedGroup 6 0x3d480181e3001e012c04180f509cd1b3e1b08eae89cf240c0b1d3db107103d6007804b017e1ecc7cb8083010a03d4157883905d21f740ed822901d2058c4f6825a84b32ce40828c0081eb003c0258f97017a240c0f18272801f003c31d88510e7647cc007825909ce03d443080d510720bac04b91b3030e13ec36783570805139e42891f3055e076c945825990a20abc0f381db0fba47cc12c80f508f603547ab883912d602544f087d684b321440078461055e47cc0ed93e90fca139c1f78cff04b2405a3f2c4610fca205627983ee8fcb03a48f982af03b64fa43ee8327202e413c2fd855313be151c4f0823a8fb303344a947d78ad219c2367cf4308ba1b3c65f90148f273bc457689470efb3b944a2475f89fe51bc28f460995da310c73b44579d7a32dc1b28eb488ab15a476242598a8e1a8a039d2af07fa026412c8772801f06cc039807f23e6012c007877d011a02240d984d50ebe1f143ec87d70fc901ce3ee807308aa280c481445580e6240c157904103b603a49f480950132277c3f884552262182431e4455a09e135c231863c888f0214104441d8aca18f2122c0992829035e4bc8cb680e71f7403940a380963e5c05e827280e70abc20e844701ea035c06a929f003e06e40ed81b3117209148e98455107231340418097236645544f0807300960d6495e80a288ab474c07a80d7003e06cc1868a0f08aa2884798881488ab17ac22a4245855e076c223841d037222e407a80d501ae007c12288390106025c8d9915500e6012c1d884570f25091622382af03b6079c20e81b9117203d406b80d5253e15ac0d9914312d609144f748b981ea035c06a929f003e11dc23f85eb12d62844507845f1e6a4fcc02583ee883b22e422382af07f2284c8e9841d10c20d6c510c7fd04524a1220ec2af088e22e450981b923a6076c2f5886124c2107406a8a11141e1152509c2af1172111c0ed84770bd606e4430926112d6107406a8903142320e404b91b31f69283e1ac913f19fa026493f49fb810a273245cc2af03ce111c0ed83f9037203d406a847f0ad6450c288896b2826091449c85470ff909160ed804b0452083c04280830f66091441c8258888f0abc0ed93e90a2e007c78a84471206173c45c804b01061d4c01189de9173007c28b8f1511720e2ca1a802309ae0f6c19848b9803e04640d989df012a025c8aa89e123f227ec2f485ad0ce2169430688b8848b11f412249fba57a18344cb49ef861a11f440ad2bd114a2052223c2af03b64fa428b801f1e2a079c48194690b9e17ac2b4844700963e5c05f808313be27b68858e99122a0fa44824447855e076c0f3890328d23c549f485170b9e17ac2b48c4d003e08ec4f089df088e10ca4f0c09501060a924efc16310711cee08a873b05d5274e65b83631d69205626788151d8527461ae9133078d273612c887c93974c145ca49c98a2e21bc7a585ac938b0e042c245878a2e161a4d3c6fb1099268e2c5943c888f076c9ad84470045267e865849a83f342cc94c85f512d607e45a8499d979e437c6084999871240a2474c8e9132f32b46e181211ac509465f88c33183a129460242459c7a391c6c582451d8904aea16812b1f26101c1288a0a9323405c22d498f8ad24f7c7f9498d88fe450a4c3cbcd06722e7a4c2c3b1073a2e624c1c33b067a2e0a2a1cfeb0a85260619e8e6c92ff3ffc4b54549847a1524119497d88fe112c19592968b6f11142db47958f2a007c1c94007998a3abc6e88e2f12a2001a29bc5290a6e255a4bccebd06ce3ab24bbc541089525d62fa80f52166504c069854108bd25ce22784fa92e3121466c496d8896002a471c96d11c60d8c1b38eb292db3aac65883651d5124de49b8c6492d714448d549698bea1444225855a92cf0fe449c496599fa44fc838496386ce0d9472a49598a224c424abc5cd0b9214344598f9f08a925561d68cfd001525466e88cc5024235d24a7cced26e634124a4c0151283095c174478781ca4db43c3809904ba073a49fc3f91e8e0f3c1da893d80da100249dc3810b4a0ed403693ca92733b8477f836719c91c1e1418706926f361c1b38d74922710549f448e399660d8465a48b9899e22d440a8efc916b22e447183e911690f1e7a383c68dbb3d1c8569070808727ec36e804292173f1c52148d791ae237c25788fc8087010c62e48b987ce0fb445c48e9902a3a8a469c05d07024d92463c5cb0661230e6c38d75073e33ba460cf4707dd1dce1fe83d31f5e02349da43c7a15a161a051c7731182230c6378ccd18aa326c6308ce3014609e41e348c386ca3a2a460ce6119b6360c7748da91dfa09e468d83c691032e6c5d68bdf162a30ba43ed3290b0121de7a3854520e121be2c0858300ba3fb2436cde719ca04846c5486b80420d5a3bac7751e5d21064208c8e8ee7323c71983651c691cce399877290d33b8467284f106ce4afc77f4861803e03d2420ce2d06c638ca407d1f324f51eee3c3855a8f6b310c2718f0a8f470f3c624479386ae1ff23c8c5f727ed1e362a38787a02e3d2c9b647758a8e405a3b9cc8d19120d8464547338e660d9c1b28e288e6738ac7184731992a0d8464b431f8e620c7c6378cd7212a338a398ccc9199e31ac19090948dbb0d9c1b18d788adb3364649856d19d510f61f6843c8d6f327467546aba0e61aac10146a39d32) (ReplayFast.packedGroup 6 0x2d448a14835831e003c8f98ff30fba005428b80f1116e03ac23f4761831e003c3ee801523e63fcc36485a50a2e03ac15781db01e2088c11488350ec20fe445b847710aa231c1ae87fc918f026489448b78836463241ac18f055e08a400787dd002a47cc7f986c90b4a145c07281e703b603ac07888350ad12156175816911b50ebe1d789fe906b46ac3c683f914051b26007818f23e63fcc3ee80150a2e0abc0ed80eb01e218f436487610fcb27b402588348ec3474c8d584768d93003c0c7863d0fba00548f9856513da1d8417594370d9205b41e991088ec33fd414b91288d93003c0c7863d07f20abc2b289ed045247cca1b83dd07dd097e02e805b061a21545768e42831f003c0c788c684a335bc3b0418f831e09442d2800f0042107412f86c9061a279c73b475f8fca2f5c68646c9801e063c12885a50042471c20ec1e31dc5097e0c7841d16a2094400785a500620c3412f8aed01d611f4762425f8a2628ac1bc893f07590946128897d06561b245de800f01e20de4010818f116e1d7c529830d04be3abc7658e43130e0cf468687e4916f25f4195800f06f2063c2bf425192fa0cac00780f106f2063c186835307f215fc018825108ea29fa364c00f031e25f41bc80f115420c341948ae314aa31dc4f4875f13020de407581e3014631dc1fc80f101ae0fe482b8477093211344bc8c0d14fa437c368864b0d9222dc985816f073a26145d08539173d1b263648c35187230dc3b28c1e94fb2f2c5e9858f179d2606007897d01e2063c1bc8aa115c6295463b89e901d6078c051875f07f20c344bc898116a61f942c68b5493d3003c0c7897d06f203c45508ae313d2003c0c78a5518ee471c18680f113c651bc75649e9801e063c4be837901e22a845718a7c93cf27a44f3858b13c92b8e195857e95430cac18683530aca0fe423a857f006229fe57688811d79102e0e8840a92fb25f400780f10fba0abc0e881e7081529f63078a5580620c345768c4301e203ac23f8ec694a7078c07589fb81460a1a4bec3f912fa003c00589fb03c603ac05149fb87f20c348e386cf9d721b3c75f497d831e145c4be8a2b0042003c529867d045203ac02580a313f51d7e778946d16ee0cf48b7875e94a7183c4be4a2b8aca34ca4bec8d3031e003c4be8a2a946734bc75f839f1d5d28ae07883f90ad2002c942813f08fd25f628b80f1145625f42aa4a2b87f203c44be855f01d60874501c47f0ff925f62fa82af08ea25f20c7c00f031e231e7f981a581d6483a0c7c1a5001e0f740c788c709c616ac2a2828b01d6507a463c32b06f20f74148825181e20d4c8e980eb08ed063e00781a501e20ca41bc830d118e00c42718aed06a6063c12848c7918e234e0f39324918f003c075800f034a03c4194847f1f32450a1bcc05d064e3fca0d2c379034a003c31e88c709c615942f484e321d60eb47f983d30a26476a463d0eb24d219867f9851726a627121bcc1a5001e01747f9838106fe138c31e85650bd20de20c7c499093e0f7c0c741a5801e03ac46981a5001e280c9078ff30042007c33091d30c2e2724463466181e21984a2884769407234c2b289ed00960fe400786610ff927b604280870b59198627180f108ee0abc0ed80e513924c143308ff29393138c7f6857901162722469c00f01d6234a4bec3f91441234e4be88d3145525f646983f90ffa08a415748d39fbe003a41ad1e90b5a505433841a5801e03ac0d245779de22bb4a36833d0126429a0d2c00f01e20c342bb84770349102ea2c89dd13ce102c4ed460d9ce62d922bbc577001e01747f9913101e219842fa847f07b216b4271809507163e8c7e1845c834b0fe43fe92851e9e27b2007c00f27560694306932c8fcb2f8441a8bdc8c1b069442891f3001e4d9400f93ab11a60dfc820809513bd0f0e898932c835b0db41e185fe834b003c428869d01de18340d68a0312fa18ec8f99365202e0ca4193801f275606942fd8fc506a228b402483fd0fc928b649c92b10475069681289df255e06924bec60d035a280c42891f3001e4d9480b8329064e4eac09f897d1f8a08ec00f89e113be12648bf86a28fcb245448789050fae1f945094a0390a247cc0079365202e1a742a3863b0ad125f623484730bf506b600788510c1a06b48f99365003e25f42788049250a4abc1fe89df079a0f449c7497d827e2056279800a835b183431d8851055e08a4007869d0c1a47cc9b2801f004215a4a0e881513de4abc4ef8c5f083e06b42778fe3093202647d7460d801e21449d591f326ca280c4be860d145a0cac67e90170bd60d7404c8087012e1ce48204a2d87f2002c09f8a2b87f24a12509c3e91db9183615791f326ca08a450990170bd618341ae8087012e4d52330c5eb0cc1284e1fc83ee92fb0fe44be4a0f87160cc24bec85123e6003c9b28021140603bc34e8a0f228604fc23a897d0015283e501800f0d3a15a2501c00f10a247cc9b2863d0aca17a48e983f9202e04fc00549ef84521e343fe49ed845e236a4bcccbb1d620d9c76049458ad240ea128c475099e094476148c99de22bb40cd946c91731f9445c8bd08ee71dcc00543798a263d541bc4287847a0a1c11c48b986720cf45d147e586760cf45c647d7921e241477289068ceb3bc4576918516ed139e33a842f119103d6179890f123224547de8910801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238c40587b3047e4efa0e0c461253a10c42798733008613a41d580cd253a010c39988e310aa194424c818d06e20c4c405827504fa070434986990481215606688548693003c11682270436009c16f82dd0fca12e423084310a7e03a48f9864124d617442a3865d253a0d2413684f3047e0eb41b880cd0e66010c40582b51285202e427880504b2202c59a810517f9201647b87d7100a23b21a4c461086213cc066929d0e66010c1a488e30f6628d4883465d801e03a416f84b5270607c42d2833106e20e2c4ef91b3255e197442ac915121e2414485833b07d23b6a427cc05109e23f232ec6050e4e1af448a890f243a241225cc47b09720c34464897709e6238a25cc47b26d647cc39d89770cba12e406a931d12e912e62fa88550b9a117c8d984b913bd21562fa85cf2296106493189de8cbb47cc23d936b12d50eae15a890083eb38947298df704f206f40fa92c51a5a0eac06b4027801e086c113822d0fca0b7416f80270cba0c349c48855019a2bb444080210c123cbc1ab83db282d220632e830d001e0b7c16e87e5044e086c116802710aa033457680e927121e343044855a7d64c1494581cf049a240a41ac259106a3014427c105167920d67b1858d1341197600782df05ba1f9411682270436009c32e80e923e6190435f91c1122d1f5e47b88f90b1a23f235fc9130865197607491f30c8203349c1928a863f0a043464027804e0c34464865d0c11009e9b591f3004e0c7c45c86bf22e238b46608dfd005e34c235fc7fd0cbb15042a394128c8738b46b88349856a275a18fc0270e762184298839706920f8432e836d0fae13e427682731c9a25d49ed8f2f109e36d442081bd04f207d434986bf0c861c6c18f8cc08faf28ec503864f14610db647b88f911da23f41b684268d1b213c4a781bd258a07d232ec4b5122d0db6476833d11950d263fe85411069009e06684b5004e1f5a153c7b3118e0ff20e9d2e7056a0d8c6bd4027819a12d4288883507c213e49408397019a12d439d910b27b620e40b981d318fe34240138c5483a7074c1a28841054e40b41b18d31069237f2153cc8519360d2462a41d38c0a1c94353872d0d721c9c366836d10ba213c4a78db50ece19740eb868d0bb21c6c0e98db1054e0c6415d48358ffa0eb48d58f468f6b03343da47e5801e0b7c31e47b99c861c0a3ced1f301d24f1c94581ff08661fc42e589df012e498c7e74773861a035ca368ef1231e0cf42918e4b175d1d8644088b91db1024ea368ef1067a2ddc5768ef11f4a024c852418f8a32063a33acbe9054919b689892608c13274c756437989c6033418683788b3b0c3446486cf19724d447624577819a1e722a1c47b1d59148e17c8ae088a745341da437995da251212ad1b9054a03141db418f9fda272402d886e83030d3c1484077a02e3d2c906400f80ee0de4157800f01d61cec0c7883303ce1f740c0803120820214025863b0ad2265c4434181831e148c12a800f06f2039415791f31fda03ac0c781e70fba3fcc03b863b0ad206042d2845300961ecc73a4453855e076c626823b2462114a12ac18f04aa148e31d800f01d60abc0f380f100ee11ec8a1425586f20bcc1748255001e039415791f31fda3fcc03b81db189a03ac0c7883303ce1f7431d8569030216942298f31088e4eea229c7dd0ce20a9404380c512da28b2223c453089613ea1bcc18f0c7601dc1bc84e3001e00c4186860886f3063c31d800f01e20abc0f381d101d601dc1bc86750ee50de600780e5055e076c03b818f06f23fcc7a5805900ae4c140b885cd0b920d642a14379801e0abc072801b01e2079c0e8830d00ee263c2bb8e7486a70a1c0fcd005088e012a0c0c7e500ef063c00781f90c760d4c07887dd01d6412c94e883300ee00c4820808508f6012c00992bd11d901de0fc818f0c76003c1a980f10fba03ac41991f31fe61b2403b929d08f6221c95e804b1e62060203bc00f06a647cc7f9818f055e03ac3ee81f9106a21542ce85a506f220cc2ac820f253a136c03b85228b3b0d4c157904b001e03ac8f98ff301e2063c31d81f90d921672291c2eb02da1d8203bc7b30a4601dc82f459d8b3a2c5c94e81d108f619b43d9804b0f71215641a800f06a647cc7f986c9055e03ac078818f0c7607e4179847b0cda21541bcc379205d21568ec84f08cdb11ec17581510b3a4f2c26c866d10a920d60fc8b17001e0d4c075929d01ca0abc0ed81d1209647cc7f980f1031e18ec111822908f621543d988c70f7216941fe89ee8f730bcc2c490b1061e4af446687b911dd1dce186847b1ce11d8664f8db71aae4ad468e4353801e03ac1a94551811a022c01885ab04bd0d4e0fc8353031e18ec00780f108f63a7a1a9c00f01d6003c2b2856303f203c4186847b119239c20fcc00f03f247cc7f980e527bd07e60c7800f0c761f7415780eb03b60394a32876103f23fcc7a5808f00ae01fc0458171054a0d4c3a8855110690d4e045808900fe016c2fa85430b9a50ec2ad90eb041e1dca0fcc01b06a607e23b0c00f01ca0abc0ed904b0fba17d40c7863b131e016c00d805700ba022c04691ff0ec2151441ad13d00621e723b0c63b0a8617348008cd0831f1d840c78e9e8d93056420f838b093d063e0c7800f01d603c423b418f906a063c00791f31fe61f7400a8517116e0abc0f386c90ec2) (ReplayFast.packedGroup 6 0xf3c8d581ff039e1dc450640d780e6001c00787e5004e00bc0f180f105ba0b7c8f993d526d247047d091ab08f609f427883cf1eaa405c9348553255e0eaa039c007001e1f94013802f0062078c078853105be08b410d92ad00e60c3457688b9196237d47118e510e3606f413c83ca80e7003c3f28007004e00bc0f1822d255a086c01882df01ca03c429882dd23e61cec41993d526d247048d5847b0f1a1ff41f082a7255e0bac458860910820c7c1b6402f83c603c416e82df0a223ffc017827d09e613c40398fa1202e0c9c2a7857e80e714440ff8fd6805f3ffc28880e503c603c416e82df045a09cc95692ed00d609344b5847b0f1a1ff447092af279615fa013c007004e00c4078800f05ba0b7c072802f00e60c342bb8aed1972150476284410d3501ce003800f05be074a017c007001e009c01882df01e21f9426d82dd045a086c03981d3061a15dc576936909e60ab43048df71c4a32dc2a38f4d0f0e11440178d6b1a5a00140b78dc680e70394156803103a60c342bb8aed26d2238c2a285470f0e035c80b835528ca25dc0b78395076201ca0e9c031031b004c51840d78a8e405c06b847b06ae0f6c27d40d79e9a25dc4b94073861a01cc57680d680e71dcc75b4027801e0b7c00380f105ba009c0e9807308f606342788329064e12e2039c0e5055a144407885f50b9e106c0fa824103fe3e8403f90eb00e5090611b8ad7141907d628885f50b9e106c8f9824103fe330a0e9c027000e039400782ad05be03c43f282dd045a086c0e9830d03ea11ec3ba860915da1834a36840704bd07d618685110bea51942e7840503ea452c2c4825315da13cc304425387c2144412f8f2304a507d628885f50b9e0c34298854512ee0f3c8179111238e07d20e9c3e101ca14448f9873b10664e0c7d091ab0f1a11ec0e98a430626169445c82a70c86150a189c58906260bcc1758151127622e43214313919e434451f41d390821b2439d83e10a2214c430287270d9a0c4c29f83310b4a0e1c84382a7255e0ff426c809d03a62fac50441d38c120a049a08edf1c0e1a340e9869086271814396864b0e4e1b3442086c90a2214c420285cb0abe1624129830f05e60a04175815102da24ec34685b309cd094e302872d0c961c9c36685b317c23e544ce4027801e0b7c00380f10a220b7413e8007001e0ab407887e505be0b7410d802704a611ec3fe85451e8e40ba129c30d0a2217d42e7840504a6238c576825f9de23e54a3642538a2217d42e7854512ee0d54227913d0b0213ec8d582530355009e072851123e64e0c8d5878d08f61ff2003c25f06261f94003802727120d44882454b96520be462043aba78608da1a8c5cb0b9a1054797943b07a615521a4c21325d9097e00383ab03c61f9400782dd27124a7407483130692009c16f8939001610c47a38351061a2bb43238f991f8a097ca0d82370ba2152c2a6ce431341152e0058f47047e09941da854a86a3001c3f29389004e002c7a383ab03c624e4218800f05ba4a74074831306920b7c8f98f991f8a1904a0d82372382174415093e9233e0d4411f826527860ed427b9435126e152c427825905e62c7417581490a9a19742c6926f1bd5197617c8b348a9b23dc3eb88d70eae22ea2a5c937109e202c402874f020a250a1d5c0070fca4e24013800f05be0d240058f4707560c3457682ad127210c47e2823723720eb40e043ab800e0c4c3f2879d086203a400782ad2712009c0058f471f323f1411b89e1075a277c27493e686271f94003802727120eaa144c1ff270507065198904800f001c186800f05be232401387e5038213cc76241c18512003c16f82dd004e0d2400382ad03820c3446485410bea32e4298893904fa11042a6854b046e25e415083bb134a26a42c687028513001c48141c1861a23242a085f50a22504a003d1f3001e0b7c16e80270fca2184003818d09e61cec9b584ed1e8646aa0c6c47b1e5e13c2003c00f05ba4dac43082ad05be0d2401387e51272002c13e847b06aa11047cc8fc50a2208dc49c847b0e7647cc49b818d05d603540e084f71172001a0c6c939001611143d982890ec60c4c0c682a52172219c1d888b91dce25443eb454188f63b1225ccf99205d0d26066834912b2009c3f283ab875613cc2788433079e172c9b643ab92b2144449c800b08623d1c7cc857e86930334288800f05ba218401382df0fca0d24278827d079e3d44a09434989e609f649c800b089611ea120d1f3055a0b7416f823704820a2c13a84f112721c1456b824f262d09d64b4847a848314448d2904904890706879926081ff251c3be894c804f009c007821b0fca0b7c16e84b908c24a7407f830d03820334576824111c60f8413a884f04b2233c33f89a0848315042a3926a838314449358547061a118494e84f30e66010c47182b5126903fe00782dd0fca009c16f822d044e086c25c8461253a10c4074853123e614fc320926b0ba2151c32e80cd069207048e081f106620dc412082f305d60ba407f823f04fa0f841d586930d32186c4d446999ae6318c1b18d7c8d2735dc6c0836318cd0eae066884f04b20eac41a89a10c361aac7778e0084b3096447c43ab91ee1aac45d427d8e66010c15a884f166a2ce43558af88483033494e8241054e0ba411f880b04eb359c62c83631ad10906066929d0086)) (q (ReplayFast.packedGroup 6 0x17fc39386cd075e1bec290884d0b821b342148a0084a717cc3fd91cf06024eb4a0c42419f063e2c61c420d82560abc0e8820c824b4354092420d9d6e1bec4f1884d13c90706040812b0382083410281b922f5083609582af03a201ce03985d51221075e99d8f211ed9074e27f853a83830204095890323e64d9407081c103a617dc10291730c82405c179855f0b120c3c48c41d38256020448180e103820abc0ed81d123e64d940eb80310a2e2e540e941fb87be0a420ebc081120647cc09582af03b61dec07081c103a24d940e985f905a6043c80b82f320fe128c2f1891883a719dc03941c1855e47cc9e24081800618e409580cd0bfa02040e981d7038207d60d2866083e71d5496d41d781e2074e06685fd03a505e620880e902f1074e040890282f33fb48a7412b85a205e406680030bfa04aa0bcd20302f107361688639000505e616880cd0bfa05e44f1819b13b907064f189dd1dca276a0ded1f301ca3fb415685ef0b36001480b8f9b043615520bcc003025718e4040d1f3000605e415f80eb010203c41578ff31f461b249d684790256040e28b85ef0b36405c7cd82110aa902060bc91f3000603c40728fed0002020450289d521c22872040c179000647cc0728fed000203c407581bd0c0a1c9c39687250e5e1bec36686eb0c961a9c37a81d702064eb40e081cd05ea1c6404041cd9416437c4fc41c190fe437c43d41038bb247cc0728fed01e20ab40759261000a4e0c12b894903da086c17782f305760ae40b4816d0b861714019851f0c6210a401689fd10f62804369819d02060a6c29d84e50c8a341a0dec323075d00066b081590002173a0d6d1f327b24fa20bcd1f30006243c48085d902f20abc0e881db1e5201cc27e85ef23563624484946b0e32241a0bcc9010bb2245416e860110ba1cbc37a907b1219058e113820d15a9058639786f51f1d041e0ce898881af0b7c48b40af8b7a0734018d1b100624d7a049cfed27e101e6215832506ce374a018c09504b64c5a001c00f05be02bc066800316fa035c00782df015e03340018c4f1672312c6218c45213e141c39e870b147e433c03c40038062000c00782df015e041c14f8092820f00c4057800f05be1f62018c0310006079c8f980e50a5500c605780cd001e0b7c4d480af019a003c16f80d71886000c0f380310ce623d451b810705f22402083c5db21a20fa44fa40318062134c00140318006079c00782dd10c202bc06682df01ae310c2718031046214b42e685c927b620e41758a11012e46cc0c3847b26463c242508de919ce363409088d681af18bc00140cfa24e0e0c14840af91a6000a049c0cd13d501e60f1919f054209b203bc1fb233d01ce3008727121e269c4884031822a20e40c882ea804f14548e04007818a19d2002d1f31f42144414440038006003c16f802706f2001c0188c4309c615a43f284db05ba0ab4419873b1c1a37ac6c8800519d608ac0258e6b0f660c644a240278fca001c00782df00060b74013822b044a08647cb856901e203947a78107009601fc04387b313da3fb403b80930d9e01cc1ac407781ca3fb4078817104e615a40ac93831f42169403992850d9e11ec85985cf0ba201dc6e883191cb501de45c807726ea0cec19e8b8f15de45642c78a2480ef27fc7e88a1880e7111c1ae4027800e0394078800f05be000c2b487e505ba063c13e84f3004e13c2003c00f05be000c2b482dd000e03342718379188601cc6758f97044a08646a18e0d1c821cec0de92c51b22012c0f987b3128901ce001800f05be001c0668c4309c615a477380cd1886138c1b183670f6a3be478292bf0083482480a402799fa0f3c1484007801e0b7c00187e505ba001c083804b00fe020c0438569004e4a1402080e927123fb42fd926a8083058c2ce402786b20d749c48860800f003c16f80030ad21f9416e802704263c4c00392ed00f24a044aa40079e2615a41378f13000e010400582a705d2471c65c40419e2601049c4871d078d0106430936b06b200be04c8208804f003c15682df000615a411b802700ae46e413282a122ae467c43e85170a324fa492f859c804f003c16f80030ad20ab411b87e505ba00bc138824d269e15a4003802709ee13cc005804101d24e242fd8076808315a40059057061a218423d8793227e0d642268df91b9225e45198e271a5e3afc76483b91aa202bc0bc8283019d00be2b48007004e2054017808706b248241ae402f99fa40341528099050a161c1ac402789e224e41e792b0800f51141da8cfd09e1000e3f2800f05ba0b7c003823104560864001802700623e5c08380f1009601fc9329369141a46dc23d83b10cf62eb44138bde804f3e5c7a7810701e20394025817104ea13ec7c69285225e40bc7cc832914d6113c2114003801e0b7c16e87e5000e08c411582250432000c7cb804b00fe021404180870f6649941398559019a14c40138aed02c209740178f470f7100be0668aed141a1e0c7fe854c804f20e417493db04b6519c43540039f2e09cc7cb8041020e012c03f80830f66240c7d18511270620e48d593db26be03543dd93e919be442c2e8838b27d214441988345000607042a589050676230c50982588007000c0d693151209001e01381e3000e03c43f2800f05ba0b7c017803100e6035c186855115da4da465c854104fa) (ReplayFast.packedGroup 6 0x514010841920b50a2601d8289021b0434001428985120a9c007839704be078c0758071255a1f7431c822b045a084c23c8e3d1c12339469f871b0052027c32f806285530a9c007863904be09560d281e304a90a2607882a68257079c47a40f5a2620ed2055d32d21d619b2040ce8f1d0602ac9dd40398ad211f46f3400f807203d404091f3055e03c47f987dd01d6076c072812b0512003c0bc863b27f50a7e28b8014851318dc095c0f500721f74157803b03ce0aa2040c0390512003c07a83e502564d1ca0280f10c760204205429b841e090402541798bda18ec5b490ec825700e4144800f268e097a040c0f5007202040bc8289001e04ac1f280e503b6272c9078fec851300e43ee863704bd08361fc847f0ec104369a389ea810303d401c810d02f20834007934701d60f9407281db01023fb41fc847713a22882106c20d02f2043401d8637015d08360bc80f5007200ec63b80eb08fa2df41fc8b9b1d2905e601c803b0c72003c9a3863b13d5043607880f5807200ec10691f3055e1f740ed81e7021a1dec14f800f01ea17e45ca81791eae146c80b828927b64b242358916851300e407a87dd0076478448b4179841a00e414f800f055e47cc0ed80f5172a17e4086935b02be0bbc2be8fe481eb083401c82af0fba05e414f800f03ce074401d89170bda03d47ce4179853600e414f800f041a0abc8f9810d051217b49ad80e102f10a6e01c820d055e076c01d87dd0536245a086c039041a1f7415781e703b607448f98031021a0a7c00789cb1fda044407a907c821b083401c82af0fba079c0e88289053e003c2f682b9021a4d7c07a82ea85730a7c01c820d055e0a240ed87dd00620a6c007863b099e17b40dc81e90366083c10888e8853f18dc144429ba3e603a478a8fed0b9e468c2f38002851300e43ee8282841b00e442841f1a68e240a0f4c00f03720b320bcc5ed03720b3410892d1246d04be0fe82011399035e1069260815f11d41fc876080730b4416f82dd000604bc2f880af03c605e48f9873b007203c431c80d71f4242cc23f899081af092c177816d04e100e6168817905ba1cec06b8003025e17c401c84c50832116414f845f229e16dc80b936b0a3500e616882dd01ae000c09785f103d200e4269814c80730b7c01d81cd05ba07a405781e302f247cc16885e5189a00e42de824701ae1cec001812f0be207c480b93f907f2132c2d482f504eb041c438425ba2c650c20bcc2b905be00ec0f480af03c6140c078829b16e1035e05781e301ae096c97740d7815e04bc1688003275a0ae486981e301ca3e847f6824d0692073a057c275025e0b4405786b301ad02be13a812f05a2000c16e817901a202bc908936b006105e601d82d105be000c0f4812f04ea47cc1568179208e0a22154c0f1051106be8238503002904be01d82d105be0b740f4812f039a11f40d782591b150a7e0f484d2835f0fe423e8b9b1dfd00e62de81af23860bac3b18039046d07a616f81e90ad10a6e5ba8b4705522d5a0f4c29f01ca07a414d429f85be15a414d82bb053e089c168800305ba0b7c29692cb12ad0a7e07482d1000610448a7829f21ea414a15dc29b046208b411382dd05be0b4c23d827322e20aea17ac9a11336257c4d289890b160fac6f142d385360b7c339856885370a6c168800305be00ec06b863905a50b0e7d182c301a6403c04a809727290b4e00a89ea857721841ad87fc85730b7c153c03b12a50a7e16f8568851327d451b8289140d0a6e16f88d30ad10a261548a30850700ec48b40d78076035a13ed23b145109d616f825f807627aa07fc5810b06145c1c6403b8076078c157803b268e033400180ff0b3646bc28885ef21a6097c2d28d8924c1097e01d9347019a000c07f859b25ba434c12f8ed70b3646bc288945484bf4e3428885ef0b36086c84e8f9b1e6e0f5426293bd0616126a07fc03b03c603fc1574255a74209347d0838124d103fe12a803b268e0334001863905ba434c12f817901fe08ac2fe847f12721e8c27840ff8076078c9a3827501fd097e01d9347000618e416e82550bfa097c23c827d045621a213ec03b268e03fc16e825503c609d63bf92ed1e264f0212fc2dd00764d1c06680030c72434c0f185fd01d23fb412f82131fae11f435f425f80764d1c16e81e304e64bb4789942a81ff00ec0f180ff055d096e83b816d269d03fe07f803b268e0334869800303c6096c07293ad1fda3e848a7824d0692452212dc5fd00764d1c00180ff0c720b74078847904b608ac116896684b700ec9a382dd03c603fc13992ed00d63c4c9e0825584aa096a12ec3870b4215fa07fc03b268e03340f192ef04ba095407f425d80764d1c00180cd0c720b748698179114d096e2fe856884ab00ec9a38254807700eca02803b04ab234c0664241a0160b22095c0e1025508363bd8a0e82570b4c9a4927d03fa3fb45ca411790de016c7f6933924c103f605f82328103022493e9305022e489a039d017259100ee040812b007601cc2fb820501fa144407792d480e704ac01d82af03a203c403941c184aa08f2049d0dd012500ee040812b038203ac157820d0bee08148bd80fd0592064498d85110076518c96c927c841b020409581c1055e076c0e880e501d608348f98fa104a6096c009938104821c9c36683ae84b73fb43648b950cee))) (q (q (ReplayFast.packedGroup 6 0x32f41ac8099012e0694188826d042e0b3a075c14d09764c948f980010c0a1c9c39686cd0e16192c29684fd0a1e14340779261240e055417982ef047e03ac0f98067150a4a4456941f39836437c5f040ef8a5a143428784fd0c0a1c9c38586cd029a47cc9929261240e055417982ef061e08fc3af80eb21be0ce40778b9683e34c9400089c30c0a1c9478e87270e1626f48f689ba83d343c43cd858924e9079e3f88ecf08f9078e000893283b70c0417682fa839b0004490414d82f200040a6892d123a24ac30287270e4a1c2c78e81cd239608fc793892e839b24b4499891d037b47b449541b9821e11a445941af800226b20d2d22104c1064612b8e0a831b2ac486f8a9282f7508c54941178e5a192c39386bd022d05e699280cc82c71954803415f810e01d20a6c11525de04ae000891c824717d466141178dfa3564081c3710205045600088fe821b4f2c08b41038b1241c2077cf5f258e3052075c6050e4e1b34385842f0ebe15c41878bdc81cb44c493440e18b3649e2068c8df06e622ea057ccfd227e160a055c5112139026e1be809a80773d2480c40398b46168404d40318be2409c262825a801f0dcc700400599ca011c69f400387064a7c24e85cd0c4e42ea000c03b001e00e48f98001268e0b442fb820522f60f94069946321da03ac09891d3122d00060018637000600c401c91f3001e000491180af015600140f180271f4100160078039000600c40009223015e02ac070800501a1038601c91f31fe6003c7f88163243502be001803100021a1c0018031000200e420c914f098a003c8f9811502be18e49e394708157003c01c80030062000491191f30e760a0c0f1802727d218e40559471099a4d7c90f40ab804e488c2f78cc28063003c2f7803923e60b749d5936501d60abc01085130206203c0184001801e000c2f7803923e602ac9b480af000249ec0ed802701a102be01c800f000617bc8f980ab26d2173c07280f10076108c89880e10cc649a431c80ae81c30384068803881c300e400781bd02060aba055c0030156003c2f780e10c720a0c01c80ef0cc6078c01d936b10c202bc3bf93db05da491c18140ef860a4c62070c03923e6003c07494468157003c00185ef007602ac4308f450b9e144428489931342193c4b740ab8076003c01c91f3000603a4a3581db004e245a01cc00f015600e416f863b16fe474c31b8463000608148bd82d50372483ca3140ab801e00e416f85e923a618dc001820522f6034c09890ec80e745ec2fb8073059100e601c803b0fba27aa039c1910f2100e6007803b05a2000c2f782a7007218bc0e68b7101e22d5c12f81e3255a4e8412a8145045a084c11f8b7b080a17342ab85010b1239942b84039839a0a9c00782dd0076097c33180f1041900460f98ad4801f004416f80ab0c7601cc0d28ff3001e22dc9b0829e801f004416f80ab0bd601cc31d800f00724d1c0fa817b05aa06947f980eb0536405c27189e721f501ce00880ab0bd60b7c09591f3055e076c859803901c24d94235807281c3004409580ab0bd647cc16f82af03b642cc2e780e126c231dc007814d27b60bbc2be932c81c300448f080ab80220b7c1578039015603c407580e502f102ae00882df001e00e49a385ed02f603bc070810d0c2e04fc45680aa821b043400885ed268e0b7c00782af0592076c93e83c3252d03be01c80ef02f60634091801081df00442f6934705be003c07480ef21da07f4055418d8c7600420bdc637002104ae0f88038824717b416f847703d248dc086c21107c902a664c89630e6100e600886370005004601d810d23e600e49a3940507ca076c0918b95015200447f6818c8247043401c83e505a250149a391f3001e00ec05480eb01e200447f98253031a3fb42d283810c7a0a441ef83d308f644240b784fa815300ec01c9347122d00e6001810d23e6003c01c85f1015203ac15f812303c61dfc03892ad27421f749a780e505424f0c125933f0586046c19b8f4a824702a401c8003021a034431c93ad23e603947d0894904ae18a443740a9800600e42f880a9021a47cc007828303c64eac3bf873b0246053409185f10822445c8a785e50b7a146c123901702364fe2091d379020f093c2de40398152000c086800f020e03ac15f812303c61dfc03893a101e218e40db817108f20c2c22a83170071048e0868107015200ec095818c820f00ec09582832756000c31c80a91342266c4a189a510e225ec4c9858b020e04149368679024504ae086800f025605ec0f18071269d05ee086812b000618e40bd41ad80da0ed20bdc0eb01e2000c8f9803b01ca3fb40008a07143e466421486cb0dae275c50a827d110d04ae001810d02560a0c9d593db20ed04ae007810d206606b49968257070616f2054c003021a47cc00781e70d3a04ac31c82af08fe02a42f8853712ae08b410d914f282642cc956938301a102a608681e7055e003c001863911a602a40d782b3002902a6469810d03ce1a7400780030c7204ac01d936b10c23134141877f01524f6c176908f0c56126a054c5bd048e08fc0d9847f0e7625bc8cc84290da21b5437f86ad0512351c6d68db104b24f6c02582eb05e60c1485083b9063a31ec6c980a9134205ec02891f706e90a264d292ab23ee1bc2086c03b021a0a2400782a70be20aa412f81e3083a) (ReplayFast.packedGroup 6 0x70627381c11f2e3cc41db41c1840207f40e081eb047a0a940628f8c89cf081410e829f08ee0d7c20144d988fa450a0e0c20103fa07ac0e044d389a60f9c1f48a2689a714f44f9429f83fa3c54102856903fa26b414f91a2899b145c705429f91fe0a7c70544cb87a616b2264d23d1445036e2e580da898b41747e9826e89734cac1fc42078496081a250ccdd1c6e377c73186571b09126e2548884890f17e492d44798bb64e12234c2290a590d7e1af92bf0759075e2ff872d0c96075a22cd00900cd11562b18509249e4942229c2131f92503421944518a1642ea223c71d0a4d110626f882b1b9510be6638742885b163c61e41fb871607ec18e442b8116022431b91f31e5910a699b8e0085fb114c1fc4179a08a0dbc83b82fd084605e4151934a884705547f643cb80020f2c07b441da2620e4a0b5c16b04dd102e2f680db8b9a036a203c33d14e5035e0738fed01ad0f960888fa6831b104c0c643df8426382a1e5c0d305a90f1e203919a86f30de429c43c3a2160c4c49e8f6487673d1c1da43b18a2e35221bcc6a50b7d0bee17d937506f20cf419d8983171e2e041d7c3ed095a4b0a17dc00105f50eae4f6900c86f3147419d915886eb2e6c2e38c2e86df0c04822415ba7de056a1a8c1d91fc10d2623891d2864b104c4cf432388e248da18fd06f070607ea17dc9b7138626fc4dd83ed21ed0b56102917a8567334c033428d849a0c720cfc01d03fa43b20c8c26d051a08ca05bc381075900160c880cd051202dc18f8005033e068e27c8d7e833f084c86280e71c163c340b9c24d2741001614480b700e200040c880cd21d6001402381a309f2442417d404780e2302a002c31f051202dc038819109b603341cb811f035205c406a8fed1afe0f841fa83f70c720c94276860505aa1cb40b386b902e6011c09e82b30009011e6938dbf033e011c015836e863f0a2405b819100e2511217dc1ab2786092487f40b7816e0c7c10980cd0bfa0a240c8834906ea3ffc0d786391c162b3412b919e816f03342fe828903220d2428e83750a220004172831f05f64ecc27983b71f2e02dc1bc832285f7064418f84610bfa0d2400082e5075603342fe8191069214741ba851100020b941f083f70cea0bec2c4804b06a10bee17d85ff0e5a192c2d98a6c86a3144400085810eaa0d4411943ab876e3e5c1c3c8c107590de62888001075a0fbc1c086332116152412b81ea86eb0004172851d228614742b484f3076e3e5c4aa43238a22000405b832304790db61d9857f0b0a01b43a24351838a07aa1a4c28901da0c7e000831e83f707ec2bf41918002064219bc38124c10c8e28880b703d607fc11d419186460a240c8920f019a17f428e83490c7a0cdc9c6859b070246bc70543378a3a17f414480cd064606441a4920f05ca15a41a881d103b20cdc8c28a68866f093c19b4351a7423c4c802434980e20b944c6863d271a0df46058fe91afd0d160738f0c83230c7c19180cd05121814396864b136e26b44df920f07da16cc2c485a50322382c00e886e866f094c705433180060b72192d165269e087c111822102c50c8e2fe83230c790b7616f85cd05b90c8e14480ed019a0a242fe851d219a0c7c191859b235e169492a43238ad2001409f9143044a08ac956400580e2047c1cb80050282058a18fc6050e4e443c4d842b3844e0aca0b1ccad02c634a2001c15900050c768da80228137144404d431381320df4181927e8617437c54c43058992499a181c37d07a60eb217dc5d914890bd69318fb11da23c1a178c0bf1f190bb62d2858104ae498204dd3cb01350b7e1c189d8813716042bf928301350b761c190bb259a05640ae8fe685ab0e0c85d82d327960a42169c38302a61272168c941240d0afe01c92e8851300040668289057e23fc48e935d05864dec49542c3849e4d3c037805705d24c5c5f3803906fa160a15fc0cd123a24cc47f892f05720c3c15dc2f320890ae647f85890b1e40e449542b5849e467a157c589207105961c19333208a17340b24109882642ec837858902110aa612790390b3e467a153c1d1067601ec292429b80020a24075892885130a24000891e851300043bb892d00f6273a141c4af090d0a06102851a84fb0d04216425f8be6166c10280aa84bb1444835425b8a324e0a12cc01f281d002615a8008840f145410342558a2e0972129c5171389084e20a8432841b00044df41f5a3e64f520f9c0011f7107c602d933e804743bc01141659fee05920dcc5dd1bb900261408008831b4ebc9294179849e412498b93cb10f905362c6856e81df104c83540eb9022053407580ef24162572077c14d03724c9407780eb02f217f429692210b9a14340f8818d1cb214ac0f980df08fd07ce1fc925d06b6037c7cb87fc83e314b4286922106020bc490341b9a64a03ac0d2c001117903be88180eb8c72053499280eb034a03bc4ae818d8032015c72c40efa3e62572075c0ef029a0694075932502f200040dc81f10a5a488438e8e591f2e19dc30087270d9a17f423d818d14e21ff41f08f9111b907c60a690c703e106e61c790d70a5503be992814d037203ac33b86010e4e1b3400080ef17d62a5a0f8c52d0a1e143492a41b982b24a5429641a5800207c44d640eb81d605e42fc9325000226b4296852f0b9a143c28681b914364984088925d09d2)) (q (ReplayFast.packedGroup 6 0x2a8c3928f1d0e4e1c2c3de91ed125e2b3c0d18509197e0fc427680ea800726fc07780030a9d008e285933303be3fec1c592608007000c011816105ba03ba011c63902c242145518f1b0e4a3c7407784510b122b74536915b0946008a0b0c0ef14da24bc0d180cd0213220c23640ef958e03bc55180ab15263c6c39386cd102d03be56380ef157a02ac549833d0c0a1c9c37d86cd231e446c0bd93cf150103be07780ab15262b1c302872f0dea1c9c3668ee51502424c19e8405199605ea077c0ab15262b1c30287270e161bec7728a8100ce140487181d1125e1b844df40ab925e02ac54080ef157a03b444f81610c0903be0848ab101de0bcc536846d125d03be31c8add02122ac405580ef01d61ef418785e30b12128c82783f305660e2c1e0927887e703bc1f9863915ba141418743f387e618e456e43f382122ac405580ef01d6295c3de80cd144a0be428585890bc6160472b84a307830714930916914d903be0848ab108262b1c0778a5705123c5c3928f1d0c722b7440684a320ca29b2077cac70c0a1c9c37d8109156202ac540911509fa13fc0778ace821318e456e8f8308de4e2455140ab800602aa047c0d5011d02ae56e910327121ef449783f302122ac47c187250dae0f0456380ab000904262958fed021102ae55185d31ed62b3c10280aa87e724bc00183f315b902ae2fb8aa3015617fc56e843b0e490f061e0892e87ef0fdc7c6446f8db229b21f9cf830e4e1c2c37d806707822b1c237820c8783068c4df4003925e0f0475b8a93000649145584003925e0fcc066800314d90fce49793af14d90f0631c8abd01da227c0ce863715b6181439786f509ca0f846bf89be873703540b680f287330bcc822888c872b21d403383950a02141c44c866311350e564468f830e4e1c2c033839505e60ba411f92c7113d0e567c187251e3a174c0338797113d06662ea81990a750dde0008a8a85f70b9c891427b89020e5205ec00101e500ce70d8e1304f64e740198e1b15b2386c7098033017a43e47998e1884f7386405ec03315b202f213bc4f5025902f61b38c86813b000407d403f80b244ac0b688b127de449c03a40339c36387c2ae84c11c32021c04e82fb0a8a384c21a844d088a155c67e8d4d1c3a02f405980bb1c2e0e6c01f80331c22342c6d7855b0cb21abc373886506ee12dc13b856b0c3216bc707409d9c42384c13d8e1d098238641e0809d06ce321c05e80b3017638446858daf0b620e7c2ad84dd07e509ee2608e190782157404e808701064b5c2228e131c2e0d5c1b380550732007c6438143017a02cc8a38daf1c22342c6a6855b04f600cc0bb8fb68abb130470c8e1506c2384a2adc767045237b2260c0b9017e342c64384c1017e030c70d937f0106047c98d844d21f1130680386530cb602fc64380b90982342a2abcc871c320d9c70944298a0201c41db83e108511556038910a8aa7138c7534551849e1d222a7c1e501d514ae0ab8421253d0bd61988014851b155c2ad83dd0ee10a2e146826c835306a414582f483534ab42ca90fe804745a4285933104ae008a0d3c0011261068e0d381a32036035402c81a901ca13b20d4c1a32036035402c852a834f17243f341a39afe068c0d481a70a9701c417e41a38346152a2a6c22d042e1a022a5c12d1afd0c7e7f6831e8a930dc4999842320ed151e2ef84a91479150e0008ad087cb10441f291668a8317742c691d68a7f3a943358d648a7b3ffc9e5429589c60a54789887c813f12b439140638002019a012c025013e425431f80628a6f0dc42c4907100cd144e235838c8a07162418744f9819a473479343c386de0f0a278c2d922e50d26171834889db077c93044e78b9248b491344d984f2157222dc45b08ba10649f94431a3e61a0a205cca519561214634436d9272405427842df838a00040f5415d87060b7c966815d0b9a13b41b643c382ca142c840824f05d20a5c83b9317056a3c64585438d8bd6185a17dc54521590b761c1932f05ba49a41e142cb9ade27b442c85ac854b092413840ab8b3602aa134d20505d50706898838c825b35bc7f4410786ba021c0254073820e01cc26c812d020e102c13480fb03820a7e7cb80f71e9e33820e0c1c1080509a62f6826927c603ca096c10700e6041c23e85ed08ee04b4134c0e721d904b6134847d0bda041c09682cc84d3041c23e840b03820a7c307823b04720a8c13482fd27750a7e2f6819f03d608cc4f093f683831c748d14107840a13640e0863708620a7c08382a4853f041c1fc821d042e084414f82cb08ee3a5445a827301ee05bc06992bc859707f410284d90c1e4a2a14fc21d07f2081414f4107840a13640fe82fb246e0b2c0838431842a083c98042cb88ee13642f680e701ca4982083c20509b20bec91b84770bda08049a2843109ce45548dd931b09f23c347b982cb06222efc08344f9a2aa0814100823d0efe37947d782fd04ca03cc2c18f7289cf4d141ad84c685f7081426c85ed040207f410b8211255a03ec17d915526363c540798f73256e0b2a17dc205043a085c10892ad053f4d141ad83ee8383081426c81fd03820a7c91b8477054a3e5c17d8f4f01ce10c40b8804b0106021c1ae84e701ae22f2273c5ed27ca059a17dc3f9268a0d6c9dd42a587f21a8a14fc2a50382081414f82fb13710a96102863709b1) (q (ReplayFast.packedGroup 6 0x447428c8517021601d41248959197a0d6404b8065022217e418884e724b209ca032c05b223a145c1f28cbd12b20d640438ad901ce4e2428c8ecf03624054231857d00ea0ed408885790a1617e431a933d0d46019410f829b06ea09d46f0407581ce447428b895900ea32f41ac925f02bd01d688e850b12b201d405980b9202647842228569001501d60739389223a15f403a8f3f075905fe0ca85170a320c4482e84c520163f4c04580992256501c930937701ce500a085c41123e641dc1278ecf01aa0e6c7c08270819317e423280f30222118c230925904da15e406490e508c6118423285f90c7a18d40408449059e496410c820104e6002c05c811a8193111431a863c80cb0004160846501e650447b780d5019211949a284610366118c2fc82b1086a41dc2bb84f10ca232f492f8f37202a02bc1338483094205fc49b810b0cde196c03288bf02421ada032cd0718fa376c03244f1832a18ac90b900b098a026403a84f109a915de39b819525bd128615884a106ea15dc6c78e3f19d2195c73445879c9239bc18c8dba8aef181439786f509c2017a2b9d2f9002915c60428fda84fb4d342e0827c8adf106478c45458a22151479b857e805f0d6c1ae8021005d157e00083c28abb4c9411390088ab72f9c174439987da0e622a9d0e300cd153e0008a8e8a772224613452b82aa3fb4174872b0b0112f691b82d90ace01ca172c00105c9120e000888c88a7153c3f743b18a220ec2215c2db085510f6875845285af0b5c9b1402783b2009a1e1c0ef15b5063e288818e85ef19242e282f683af17540eb43a396420be4615407b8c961b143749115067613f40f4405f87862ae402f8067157a10f44db807b0a55017e49389b707862ae429589b7157a10f453c83e90676017c1d1924b03a24d3c26043a3936e0a648b28a6480bf10f453c833b157a0fa41e18ab900be120c55f863d271a18141b887270d7a0e8a241c9b700d610f453c833b07862ae428887ad0c6e120c532917727de4112241cac1087a0fe455e8a7907d226dc1e18ab9149e177c17c90d10b1240e41868eaa855f48e484f82af00cd10f62a9853b0aa6156c30287270d9a10f41bb892714ca437c9d78aa8887b156c2a98abd087a2adc1e18ab9136e1eb449386050e5a192c2ae8067097a120a2aec59b04ba46bc78a455b887a2adc2ad8005157d156e31b85538aa62b0455e83c3157226dc4938a6503462adc1f882a900cd154e5608abd136e154c033892703460fc455b4553936e1eb4493817914c914c62b2928e8a57198c55b443d87862ae433189b6878714c421e83c3157e42dc393870b1582154c033852b061e162426089b70f5a412483b85cd0b92249c2abc155272d154e28385970ae20c3c11f9193098110f61e18ac10a622af42a987ef098214ac03391ed0e161c5418a843c8aa70f0c5608abd0aa6153c55b45538e82192c39e870b07862b0455e858f0a6226dc2a980670a0e15c42b9843c8aa71e3c4db454f89fe163c39e873f0e821bec37b864b1f4a13ac1b085b28a5726dc179904514c90f0e55e8a65136e0f0c55b852b14f2153c4db82c303a22134374872d1f1614ea295c4ff07d20cec81092930e021bec2c4858b0d8e1c5403385b9049e0a642c1916506e2017c1d143c3878629e4295853a878726dc1e1854f80ce18dc27c8abe8a7718dc55f43c383460f0a295c9b7072e153a27ac6370aa513c6209910b26de05b494f407b94f213c42c68ac10c6e140453c8abf00f64452278c501252513b67d286f91e3a0ada260c00114c912de861827088df163c8f1443d8d1e16d221dcdd91ba20d8c63e43998b1a027a1cac03927510d06000809181220d0425b409181222264007c395001d0d0631b800f8682227c451800f0732225c1f6843c873318ec007c8a1001e226421d800f08de22621a0c4ed1132003c45088910982223c1a0889f07d20e641fc8ca287330e64276c4c10123223c44f84ed012221d2276c66310e9130625b889108762264260889f114649248a985890b1a128c25480672512225225bc8a1001e226421dc43b10bd10f68f092a9096e0c5421e43998732226225bc1b911250e66007863b11410e5600786371141003e2fe8395113e0e64451800f10ea0dbc446400f8bfa0334002800f111d0e662fe8398801f003c451839990ea0e64446400f9142003c3a3889a801f22840078895111a217c43a8159239e1544066400f8c72225c1f588a1001e12dc446903910e9003e2c4859b00ce140400744c18c76225a1cac8a1072a228c25bc6391d6e019c38588bd10be1bec87181d122321404370833b111d0e561ca88a0873322841cc830f1f06162439290391e3a226c3f7889e8123226c25b80910c6e228a25bc39711421d1c2a78898812312dc179839905f2019c446888b040613c438a87130122226a25bc3e9072e4e6444d85650cc6226419d863b07f23b72237c0eb03ca21d221dc1a310e910be52f8a5d24262982156c2ad01f1034606888f68853143429643f382b246543c043f18b1a10a21e0c00114ad0b760008a4a83c3118c1c6417b885e46fa0b0c1a30a9d03be5368003937e03bc0018a4100cd000e4df80ab02c215ac30287270dbe033455e8003156203bc549892f0556068c56e8a8103c2473a0b0c003156203bc4df863915ba15ac0668f830db2) (ReplayFast.packedGroup 6 0x154418885b10461f8483186e30dca1bfc3a182eb05de41dc179826728961884953876c80cb05b4038827503ea01943fa83e7034e0bcc17587e0834f01c40fa806b00a201540298da71b2a36841338265051e069c38783d7032a495a0d3c1a7242e0a2a032c07100ca01c413f83eb0fa109fe0288d9d0c2236aa0fad08907fe4712032c04d0aa20e3c94a8065083e468c0fa427582da01c402a8053106220dc13a84c10aa21c3c94a882d0922163483991a30dfe1f2c3a0909e84eb013424f8421083e0194260426b874a1f42121c7d50d52014402a90630fc5028e0288055009e0e9405186c123422082112c05100aa013c42d882510060e9482190a8843f01443f6882d106220dc245881a84371b9440386b523c20dda10cc05100aa013c42d882510320e948218fd4842f085c02a804f074a028c36086a90e41085e02888230f9e207c4094201824e05640d341db80aa014c4168831106e41cc37f8741247213043e581590bda10720d8c127034f1f840b7c7df01461f8a093c0550fea1fdc3f987650fd605643e840a380aa013c029906d0749028600087be80f717f414480cd000a00a405080a3019a0004302872d00f626fa051c2890052001405189c713e21764300872f0dea03b443c84d320a9028e1448029000a03342fe80a18102482c8de8417082610540519260805300a40cd83768053066c014406194ba26bc2a88a76805300140b784b306760f9c302836b024e1c9c396872f086a1bec35e86b90dea0ccc29283a107520da47c483c5014200a403086b1069905be0008a72824f000400280cd0512017c093816f14ba29d42a88a77032340dc0bac14920ed05be8fa86010e4a3c740668ee5150e297c52491bf152e4d740b741738002297a0b7c0cd0bfa460c1e183eb1dca1a2c5478299230a074425a8a5e8257104c929412793623b944d741258b660af426f411182be0eb2072c1eb047903465638a9d151a09fc53d405b80b60174045808d2619032600080e8810310440408432815f01c417e8d7e810311848f080310c7901d606282fc8063020405780ed0c7200c490793ad0be2000420880e7073601d47c08666810302bc07686390062483c9d685f10002104434380e700ea3e040b98080815f04ac018824f26ba18dc31c85f10822039406482c304a63d2417480af219a382c31580d127f10396018824f26ba18dc31c803b0822404c23282e507f2453c9d6933d015e4eea068cf1f20ed00c631b8025807603342f8803b0822069c0768025006245f40a28f49024900960d380ed0c7217c401d841105ca03440968d7f06ea1e5474984331cfa470c55d8f4f06423674692839d194e0fbc01284451d2d034608881a701a2049c31c85f108220fe495680e701ca3e02093c1a70c7203441fc811b818a152a068c1a701da18e401d84111afe0dd42f8879500020b946de80d1033a2afa088c1a701da18e4907410b9fb209ca074c931051224a205ec0011591028e01080818a3209340854065a5a6498201fc569010100ee05e85f9007e00ec1138065218a0d141129017001602f42fc803f0076089c03290c5068a44c4934938907f1019601d80bd0ed600fc2fc9389241635bc1a29131202e089493480a28077019401d40a38e3e002a032c17f014647842b4403b807e05fc20885f90ed60194051911d00760cac04040bd81461dac0bf8065223a00049b840a3882241d42fc803f0ed64e240518f81241e02f2051c17f223a13f401f81d123c203a407389310c6224a201fc76b02fe01942fc8411223a046c01f81cb050100fe08d80a3024e00fc88e806502fe146c1aa84111e9a435c93080e701aa4fa49c491e1022206c42088433075a111499141118f4608da01fc127022217e4167911d0236028c9c4817f23c20ac4208851521860d6467e913f202a09c4043809707720eb455d803f0ad224dc6cb817502de254445a8edc82eb324c648856d048505be1b38e051bc238e43838f04824f0444093411ba23a0444195811b024f17e4167938923c24fe4315863c823704442fc80a3223a0cac01b93f9226200849c491e100ca0ac421a8001268a49a408d88af024e4364458806b02de064417782eb07f61d14028814b225a0b046b28d451aa605d46ae412784e6085c093419185d60b046348d9b06c6366208dc20121ae3964035811b0c7904460c881db27121044219844d0892028c10c811124d2049e1fc800a822301942fc811100e21072088c11102fe01942fc841104e209cc093911d0862092c8b54219822604440bf80650bf210449f8870f28ca1264328916b225612da0edc11121ae05fc8f084110d0615a20d8c29b1261064608880bc82ff079486b817f022209aa0bfd11d116611840f2817f23c201942fc84110a5e086c11682cf0c7a09b41838301077505fe2089387223a079486b826b04b21184243876b01464784032817f042e14ba068d02701a23a4a0bfc1e521ae143428781912866076c31e415f80ba0cda085c5811eba1612064d3790c7901d6984926080cb17e4000911d0a32145c032807524c2063c86b8639043e082c9058f6901e501d620890e5272d019688e811107624e242fc8001223a146428b810b00ea0194315817e80cb447428b8959197a019405740758002447407381110bf241f427382cf04360322032c5f90002))))) (q (q (q (ReplayFast.packedGroup 6 0x322101c0010bce17bc2a185f1154a172410186d11091080e32588c50b663eac03342018b921f9c2f38001138107ee04b82be83eb11a480441f190920c2a0efcc07248a0dda090cccf1afa04846eb41d5830e130a0dac089011a135a0cccf3d27fe1fa40da826905fe0baa071c47501c611f20aec001153d02c62c784ff056218140cc87f908de4614187872d09b21bac325869509d6477c1de80b1004504260ea88ff05ea057408441db840a45d40c58f2a83ab11544dc89b1136619344d741c19e2a077c10341b188ea19f20d4c3ef09e6100a0d3c9c3040626ba0a2c1451359068633188bc822f0ce408b419188da26b20c4c4af23ca150429b8f0e8047008c3b7418180461a7a0b7c47d007611fa0b6c2970995055e1f68b3a82a74b742a14139918e4cd2093c33b080d043600089b481bb18ec02f40a38c6e01a2050ce4f1bca3a6203ac50b19fa25940c090ac80d3000455a406581d601a4296405581823eb2029c5ed246901460008ab2809f49146bf86ef20a1008e0328eb7014600043c4816d00461c9478e805300ca0004027805f0ef202042a887a703221ea2027c053049e01942fe93890c721e9c1e187c30bae0aec09c404d86fa0c0c2bf40238046028436f804d009e0004093404f80a605940b6404d80021e82011c04f0142015402886df00ea1ad41cb802300a60194075829b103a15443ed4023872e000436f8053009a1ebc09380230f3d013e35e804f00e9014e029806500c63b3481e405380a620f406e87990002068c49640dd80ca014c41e80eb03ca1e62029c0651d9a037403280cd00a61db40a9810d209a1414421415380ca033406e80530eda17dc0288055107e216c2848f830e4e1b7c914815310461ad43ac87ff03aa204a0a9c06508324fc440987190ffd014e02a805302ad03760a980dd0eda028c393870b0d7a0194029816f1e4e1e6431c882d207e1e140d187f282df0154029885302af141c2ba415381ba1db40328053107a3c9c41f40dd81461c9c00087af00ca033406e91cf00ca033491484050dbe0004028805502a6128c249848f0f51054e03280cd0e1600047e08589209a1eda06ec065019a0154029922923d620442b181dd2582391406e8d96828b068c48e404f80aa013c1d3412780a2015409341398c3e1fbc2c492dd0ed9049e3d286b50f510436032805500a61e2c7c140a38c0a0192050c0010f11019603280010ef101d600087a480cb028431d80010f1205b40518065010602ba032c065021a028c31b926900a2013c029807519e2406c12781f11072014402791a319e63ff409c8d6e80eb0194027805300ea0b9c68886131a2901d697c80a300ea0214057407580ca04340518d7f24d20f347d782f100ea459482d8ffd01ba44c48d185e90c0e182c33840a380ca0154027814502a6028c16d8d2281470194027805502a6014c689824b049e22ac17d8d2b02a2043405184a30c6e1354267821f07a247840938d35044a0fac17c87ce8147054c02a804f00ca34dc0298d130496093c45582fb0c6e34ac0a88145021a01340ab80a308d6495445b834f1ecd028e08684890436028c17c87ca82a704340328051009e3cdc0a9824f13ee0cbc1c9832d234633540b78cf719ea0d8467d416f8c6e05ba0a9c145021a019455781510312054c8228637072633540b7415382a618dc4634189809e014c16d8d1082a70e440e091650bda179c2614145828a054a0abc04f00aa014c689877109aa34ec69b861b0436216a0a9c06500aa013c69186111a7105160868065028a054c31b8157065e0e4c1968cd5234605c40b7c10d03b6049c10b821882af0134127917708462aba0a9c04d072245941278aaf02a24f0a0a2c051009e014c8e18d6f19e2093c1c8410d80ca04340ac855102a618dc0a24153809a0564455805100a6013c678824b048e055c000804d02b222ac0b8805100a6013c678824b048e0e3c0b790bf244a054a0b7c1a1070a3d2a0abc15902e218dc1bd837f03423e840a2815303123f747c6925682a746d407b4145a3c2069a086c001021a18dc2aa8a71021a18dc032804d00aa013c0d487df028a054c69d4145821a18dc3ef805f00ca05bc24a849706fe18dc02681a902de055c02787e10b1a350425687d30bd63c340a2416f80a2013c02988ab19e20e0c5628d0114e21f7c0a9c58d0fc1043631b8065098204340b887e10fa222ac028804f02de0fac1c4871f19f5043602a84c103ea0194027815300a6344c82e8d2b021a408c681410d89820c640ab806500aa013c0fa8d230c1607ec08681b083eb12540fa820083f7106402a804f00a6344c68c90c3050a098402a804f009a014c689824d24c2145c5d881fa83eb04344cc841900ca055c02681f4821b04343a9808702ae0194026824303eb12641c5831d021609348d78f3903ea09c2121c065009a01540278053092e344c126877a821b0134032815702a6063c0869261021609348d78be90a7a21f2086c157031e054c010810d03f507d62f48f80834f05c43288189064905b6000879e80cb18dc0b6807100ca069c10d81f50982015402782430d8209aa10dc05100aa20dc41287f7043240fc8f086c118ea200a0fac16d00ca069c038805100aa014c0fa881b20ee20b410f9073095e086c38841f5a0ee028e02a80a30fd61d943f941a780a2) (ReplayFast.packedGroup 6 0x1cb432586bd0676445427e80cd03d202aa050c0a1007903fe01e80050232033453880ff1385046601e828900f629c4074c6bb09d21fc206ec63905ca39fc23d84bb061a148c73640a18c7201ea01ec00114a2037409180a101d202040768a23145e132401e40e981ba048c2fe80010142039c076811905ca11f454e86230121037631c80a3800226e40008929000229440508081162e000406680a300020be456540a38c021c9478e8a67153a15445658051095e3df2050c0010bfa00440668a8d01d226e4533855101420144922872681433e0c595406983863c02028c00100d2028c0be805101422aac2f48561218101a655680dd028a01a206ec1531532014455883af01b9051631b8050814705f40a98a9900a20514526847308e2017c544817b014505f602880dd02a60514526809100a2136c31b817c82a70144051805101422aac51c8051012218ec02f819d01422aac55883ed028a293427286ed136a3c74531909f055e29041594145800205140508aab156215ac028856705b238ec31b8aad09c6162c75341458002019c0508aab0a163dfc02840a18002065452680510c6e01a455880a10b12163c2c68aad0a62019a050c195149a0144558851d028a028455685650c76017c9248a890646054a050c0511562028431b806909fe06840f6831508f106860ca8a4d00a22ac416c863700d2114c02885ed034102860ca8a4d00a22ac416c85ed0c6e01a40508aad0bb6163c2da87170e261bdc78e81d3216a07b40d0c2f3059102860288ab10c6e01a41028565014216242c6928d00cd02860288ab10c76017c2b282d907da02847534195800226d40008a6300a218dc1588195034203fe12782e9233e231c14b80fe834300040ca8a771562014431b806900ce14042c69292832b0514038800115620ac4028863700d20fc403382b5054245920bec06905f22a6468b82f682ab163403341538aca0b6490781e100e501ae035934e821b0bcc281405180a205140868161021a01440a986050e4e1c2c37d81450002019c0aa8aab03a214044e786e114ed05562a98aaa82a70004558805102fa3e0c3928f1d000204340aa8a4d144a0adc2c4815314c5055608680010f5605520bec00100d226d40008145032e298a0aac14502f2298a0a9d039155905462c4858f02a505160008924824b0004565412385620a24000892880270fc4009411d832a227484641118222165c2c58c3e822f30d44d18c36822310b461d40e184922fa4137404f8952013a035c06b208a4fbc83b842322ed01f60ab805e803f163400f40298a5a039ca05401f8e1a1cfc03e4011803e000449780290022007c064c001125a247427c892a805317f400f80c900510346111854c8193007c000923e8023032406885090222166c89e80e120e23bac1938f470022095c091401181a2044408b85630021045e33180d08223034431c80010341034600f80011252007c000819b124100a600080e901a223fa00fc125019a17f400f817d0a1614a4408802881eb01b408e8170807300e42bd81ac80534cf42968568803f00a409280cd01ea18e40a281df019200047ac81eb022e054400f82551fd204420a8c029028a03d47ac81250c72077c00081eb019a142c86680c902a1045e28590cd02e201b46c481fb08020442014c0c9024a03340be850b0b9e18e4014811707f217f420d832908ea288208bc0c9024a03340a2800103be00a408b817d0a1605466c4940a8053049431c8029028a077c00080eb137103d60a2815102aa016409280cd01923fb40d882ed007201b407a41b183ee04940668059028a05547f6817d281607d409280cd0c7217f406493ad202e06c20bec1250c7200a40a281df02f907de0a281250c7200a40ef80cd000207dc4dc40f582aa0164295825701ea49820fbc05902aa3fb429641df819a065e83b805722ca0a8c02c819680af015c0359077032f05540a88394828b06bc0b08639024a00a4094c00114cd049609281df06de00044d881df024a0c041b793af0c72181439786f50e5a192c0648001217a285c10b8ab0824b000409281450002297c0928001032e0744302872d0c9626b40948a6c832f181439386fb14ce07dc2904125800229740b980010c72080402f81df01923b9453386050e5e1bd4396864b000229b41f587352482356409284a3032e1624183830924f242ac0e28267063a4492100c00101d6080a0f8c00114b9077e0ef81610401077e0008639040207c49d783010c0a1cbc37a872d0c961c9c0ef821915261b3437d924d2236305a10cc0c9221e085c1bb41df800218e410081f1275e0c04302872f0dea1cb432587270192077c077821787da04920f8c1f114d9080e5338a5f1dca2972100c639034907c6302872d0c96297c5338ee503e207440948a5c83e3181439386fb0aa505f600089b8822f006497881ea81a30dbc48e40c98c72032406885f3005217240008a8d0fce26c2068c5f3019200a42f785f1000205f408b80d11585045e2e880c90c061c9c36690df0002174406481f10c0605f42f9805f019a045c030891e83e3032400080ee82fb17cc06480cd02fa00042f885d10bfe1c9c36681f08193179c0008a950786080406489c082fb17242e590bb0c5a41ba064c5e70bde150c2f88001154a2b240be8a830be629bc10183e11afe)) (q (ReplayFast.packedGroup 6 0x5844d8801f002200f4021806b001e142c769922120124c9402682910422089c0af8487019501ae000816100a23e0c39389af0d9a368a021c03d00a2007c0b0800101de00047c187270e4a26cc36f8f1d031100f600f800101de004401e84a30ff220bc0338001003e058405b403d800203bc01e804300cd00f68da90ef02c2142c943831d004207742cc80eb007a0c7c067812f08a20e0c16985cb093a1cdc16786650315010e7c187251e3a174c0b080010f2e0bcc0c8402d800604a200fc0030002299c00880010006049400787b1137205e4051400f800203bc25f8066801b000400189b8800b00441b78038800700b4054800d001e001414d801f00d61814396864b0e4e1af437d800100060cec88a84fd03d229b200fc6050e4e1bec0008003139e019a007c0a921ae003615380038162001400680a90102000c00780cd0c0a1c9c39687290df61b7c02190e3003e074414d80f1150a473c9d7814900a249b42c48fc109463de453a405b83264fc2021c00d001e23c4002895a801f1474021800f015218e402d824f22ba41dc0bc800d19be10cc000911e808702a42fe807b06de18f2001c001000a000a006c00d005b1474007400d8c0a1c9c37d86cd001a09f4016800d008601e4058c00503e101e605486050e4a3c7439386df0df60014822824f20ee0bcc0a4830f21ce16242c183710d6a01442a881010535010e01680110152016c00686050e4e1b7c0028b4920ee05244b0855100f21d74028402d800a1814008800d1dca1ca40008a5d00ce000c542801f8ba6007a001c00314b90036006800517162cfc0088b8f01622e1c2e986050e5202a400f8b89208a043481c400d808607340b980e1001a014400080670002004430287270e160fcc54b400d839a05cc07080110c0a1c9c38586df0df6032406f880117ba140488c837321b600b419a823f001a0bbc20791e681bf074405491f30c0a1cb432587270162037c36c8bd51772081c2558fa1152103260e681730192038605491f30c0a1c9c36f86fb20ee01ac2a8814900f2074402883710e9a1482064c6050e4e0014970833d0df6438c8ee92e0811f4ab49d0824b07be35fc279811a800b001430287270df60004047855303a21c2c03380a90a021b842fe80c912664e2c2af40c98c0a1c9c37d80010aa60744385806701521404370891d015200442fe80250002473c18080ef03b60322047c001011e001448e80ef0c0a1cb432587270df602a412791a922ba0bbc0b2836f1e32097443e84fd0a42074413682990b6a0ae4499408f800a02a404791f302f1023e2fe855f015201c400283510c0a1cb432587270df60e5c28e85fd011e0044018863904be482c1ef847d0ad2050409f811f02c5023e05480710bfa016c31e80e103a24ab415282990b6a16e42c483e10aaa169488481ab011e05c2070c0710a4213f40708d7f076a01340d581bf02be053c0b840d589320142056c65100a1024e9d7812b01ce17e404940a98002147400786050e4e1b344d680ad11fe02a400889c3136226fc05889bb01aa493402840d589760422056c0a90022270c47f89b1135a26dc45e86051dca0aac0288331135d02a600088ff135a147400791f3015222f4056911d0a321332054c00111fe26b407480510c7202a2056c07b000223fc4d689b3015a063402840ad800226dc03d89ad0152474481b40a9935a270c8f98f83015223fc4d6807b136e00543028c8309521b6417981bb13660bac20285f90aad02a64d693890db226ca03cc4232665015e02b934e806f00dc0008ac6806f00dc021c001152500de0f28037008608b42974043806e47cc0bf8127027a10a43e38ecf00860d6c0d4816f1f91010e11782150456401201bc13d23e609cc0a280370ace0b6411e4037a3e6049c09e8273028a05fc214835b00023c54767814d034610cc03780f301aa034c07184f309ee056c1758037035202a402180ad00f20ee41608177030209e4399414d81d62b6a0a2c4291d9e3e5a09ec24b2465049e8f981c12451048e7408e7b090a366208cc13d01ed03fe038916502f20a8415a40df8e161bec280814d2231037631285ce80eb151479b807520e1032e01e800f03ca00044df8039002200044e18605019a003c3928f1d000226ac15b80b79376158c8044039807a0004007803903ca23fa050c1e5007901861d983cf105100e6076800f019a142c01c803d0bfa0b9405083f9201208a41f78c8108960182050c00f2712033480480610bfa0b9401e8229035100e60078863019a02842b18029a1d650cc0268029016e0e042d2825322aa00e414840a190c64e2407683f70aba012c0d4806190ee1b7201ec0cd264a003e000803d00f60a242fe800f00c200140658f830e4e1b34050833d0f9a493406e80508143003c52485fd007a0184065800f000a0b9400882f9024e29cc736830d118e1ecc00183fd07d239f2030c00f007a01840078011019a00f414480df031e00140658f830e4e1c943668f1d0142427c093858906d646bc8248a6912fe10ba065c03d000a003c00880cb03362c22065c0110bb22a142c88a968143066c52440619356176400289af0b2226c2007c03d051203b401e8005023226bc08c803d014203fc7c187250dae001414480cd0102291c0078a750196018208cc03d014203fc7c187270df6) (ReplayFast.packedGroup 6 0x47cc9034117893629240848592822b000c00080f102230b8c048410d8002027c02f410985f22922081c0030bd215642688ff8805300a419e875e8203027c0d940f38c1e000a078c0031d2a183c74c40ef823e03ea069c0d301ee00f44c5931a81d70fb46e740cf812e021c04c83d1019d02c6001843b0c2a02c414e83631b7103a60008ac081cf00f44a5407785b2000a012c0770049038e2ed85dd02b903862b3800281bf12a400740dd87da110206ac0030bd6128c254845f19fa035206bc6370005033e7d7801e80a347ec1fc403f807e36941b38050819b3a1474d83611d2101de03b812281973cfc67f83ee8193004417540bd80022b3a054c0a911b22392054c4af015102de0ae8b21095a2cc203bc40b06c601da054c4a911a1028e2b28002813f18ec0014065869612bc090400380ca000c0544095a6361f1200fc01f01a9019e033801f1e91024e04a8f8481033d1c03083ac80f3102c1b280779d1a366c2428e8680eb0b6c65680751d1e0d8c741407585b6144c31d80610d123a62030c06107f100e601c8cac80df39b41b18e6e80d7327c1b38e6c80a336ac78184851df500f68f080a300a203c401e4051a3c20142033c01d1eb2071498b92b280c7113c21f87fc80af0074010851900ad016e0a492190021015e930825710de16141ec92ce80a30194001c0010005010e00780d4807f33a44b88c7080771ecc463840080730d9474c403789021352018c48102cd009624e80508027125c028401182b20142007c41900a100160e48004801b18a40b6400583fa01da001c00d000a003c31c80130062004402b8063034645f400183c70085004e006805100260044204800f00ae018c0d1919b0005004e00283c3001e18e402f83ed00ae009402184a5081a3c941b892690019003e02b8063000a0f0c01f801300be0fac007805106e600dc01291ef008500de01f806300a248ac008400f800a003c8be800c801f00dc021801300be003c001803f078600e40088067232d00e60098093001900de002803f00ae018c1b8837300a20034236862b0e95003e03c803f0786015c031800f0022004c02f922b00a200dc8fb823f0e92003201bc05700c60f0c009805f0e161c5429c40138c720012007c0050786015c03180250c72010c1bc805e800b0f0c01c8005001e00dc001803900ae018c009800c800b00fc01b800300ae001405b40378786198c01c803b001e290403580630a0e163c01f803700860a0c028805b0da21d046e584a300de484c008406fa09e0dc41f48e0080b71bac2df403780c601ac2c7803f00de014401b805b00be4e24008406f80d61064037837113b20032037d19109464194006405b8a0e0dcc9218e03109500de006803700c6068c01f83eb18b600440408043013e040c8f74037a3e200fc01b803b8346003201bc037002212a48a98002806f0fb41cc80430076151c01b40578786003402d806f0a92015a037c06f032e003a037c73d049e016c03a909f02f200da02bc06f00a21bec36f8057001e44ec0218081002205d435a40579482000c9ae805724e201aa05bc3e9001e0cec2138063016e0bcc8228038816f0fa494985bb21a101be2a880a2806301bc0188413060a02dc00e824b0bc2156c06e81c7115101be1bf92f3209e01bc79f8e5c816f43740f3406580020192058cdbb0c2a3752055d01706b102a600080388147000400640a1826e4a92049c4132379023e35d805080f70be40dc40798cc601aa001c003017901d6001815080d7000c2a1406780064b8a032c0031381016e00187c08087000c552403f80062a0a01cc00314dd00de0018a588023000c54a400f80062b7a006c003126100160018adf02aa0f0a001c005001e10940008003125223fc48e81e50cc6028452080eb125600dc0eb892c800b003c00080030bfa001400689b914ce02048f9808f03b23c5400891bc805b46d402840298222045a00fc41300a10046007800521d601c41a28415220d0036002800f0002058434b800d005222f2006c00f000a01944318229044e10f49c484f3070d001600780390022007c2f9800500ca4bc428581dd27e9001600f80110002000c006800514cd007e0078001003e00b401ec081135900b6008800f0072440c016850b08aa1b742ae81f5035100b6016801f8022003c01c91f302f2007c20b8415001a502c032401f802247cc007803902f20004001801f223a142c4dc401f801e17f48de801123e6007c007803902f200340329009044e08a403a81a8803f003c01c809321b205643c18f471dda035a008c01f001e004401c8001000617f4533846d21b2016c07682c522c617dc01f401f82c2007c00786050e5a192c00080ab034e019a00fc011001e05840008039275e26b2008c051003e0044000816123e626b200fc00f003e01940ee8f15007a173c00f8161001e00e430287251e3a1c9c38580010be617dc4dd89ad138647b44de403da866003a00fc0510023000c00780390c0a00044dc8a6701022a7436c80110292473c0924011801e181439380030002299c4dc8081153a1b6420686df206e123455b8639174a0dcc61e400f801e00040018929001e000448e800f003e079430287251e3a1c9c38586630022000499281bd00cd007e0078114802300440f1800f8022003c00f800102c2270a007c001003e))) (q (q (ReplayFast.packedGroup 6 0x2654477804d028e01460878fef0791010e06b800f000239fc01e833d152d003e0a780050052027c000800f00bd00a604f803d00022a4c02f803f029e009c04f800501e2005406b8dbf033a014473f8029067a043c475400f824e110425184a9001e45e40214051879e33f40284029824e116c79f845c804f035c04f800501e200ec00a8dbf062e39c200ec34b1d150016000809f00be035c00083ed15ba0fb400e800505f20f02010c3a307da311c17c8b2e800b027c000814f00aa0084093801d029e035c73888c70156035c0a7801d118e3fd429a830d000a0a4a012c0931a79008600e83e1002a053c06b8e7f1b7e0d84745835d19fe0f744638e9d09f640d426e80e8803b00940a7801d0042012401f80d71cfe0d8474580e706ba33f41ee871d011a025c39c80291d41009600e809f000205849838020803b053c12c803d000203dc04f814f04b20f8400082d7021e05541e49141064e0eb403e401580a6007400a809f004e015c9ff8087004202bc07884ef079a0f3c17e91350049015e0298015013e009c1fc8c80804f04a410e81330599005600e8099029e035c00a84e309960c0c04180f0802b39fc00e809f27fe035c4638057007e053c01383cd07f249a400a83f9079a49a4043857f0b4a0c4c17e8519264d0056014801500ea3b1a013ce7f003a035c02b803f029e03c404183ad19fa0df40134083813e000403e406d9d1a3a4430d8e6e80af007404f8d6f01da4ffa02ac05f07da2b3a00ec055003a03c409b8020803b014c02b8127013e3fa4078801d00da0874010406d859a04cc010cca906ce39fa00ec057013e3fa47c380d7029e00f421a801d04123fac036401d80420d6400e406d81ae019c0d981691b3e357c93b814a80af053c06b800106ba015402b809f05963e1c6b6806d0112061c0c28161003a082493b8e9d0a6a02da036d2a50ff9015e080809f0002015c907816080af015c06b8055029e0d7403680bb0ff901b68fe8d6d1f0e1fa4056804b08ae030c060860c80af00fc06b8001020247cc04f807300ae019e3d9901e80af05a41754055813e3fa2029c09f00a635bc7f480531f6624e2029c121029a035c04f815100a601540a782eb05d2060c78980a104c5015618687b3118e444c0ea826902d60662029c1210b92054404f80d700a6015418687b3118e444c93990a280ab054401f814f035e0ba41758f1303060b7c11a824500a9014e02981210b9205440a780d707560a5409b823a80a7027c6b7814f1f0e054479d80010ce202ec80f87e905d626b201fc0e1024217242934037814e29c200ec7fd250a08a49108231043a00dc12d830d003a01d473f40378ffa4a14118821d09c61a02013c4e306c200a477a401980420064088401d9d6a3af41b08eac8027004c0138001003a012407b4031804e004c000801d0232004c05f80870042056c1ab9284804f021c00980bf013e00f4010835701660004942823101e20edc03e4013802600c412b8019003a3fb4013808501ae21f2018c03100264be400088ff25f20592018c03101ae1eca018c031007a00dc009801d025201dc0fe90ed046603b40334037818a021c010802706b200dc04180192786035c1d580d0806f009c010836c80270084009802706d9004e009812900ee07f406b82408027021c010802706b2004c0b687fc8027020c05a8031007a00dc000809f257201b405a80870042009c1ac8013018e08b47bd4037822a317a009c0e1010e004a018c0870042009c1ac801d0ffa00c404f804d07f100c6000801d01f1009e0518019003a190409285cf01ae04940138053013e006400e8641010e020c018800f006e015c0e481c528360a347dd857b007d015e018803d004e052400c801d0c8207fc15681ce807f12e401f4031810e00840184053810e020c010856f0061009e0438021004e00c61ab8166804f008405a8019003a03d404f8083007a003c0188001004e031405c810b002a03dc12b80530a55009e041801d0062027c00c80271f1a015a013c027002903d60438171017201b43fe8357089e0f5401f800e81871f2477e40c1894a12bc07440b5816a030c05d80c1010e0214010801d003248843fe83591ea20d5c05181ff2836035c11b85ab076e3c340e281f318f24c32026c15f24420134009c4010172455462480a301ae04f40958051021603d44f6801301fa072c00285a6802700840e381c503e6160413d801282bf0134010809f0802312405f836d03fe04940a7823702be4d9a026c04d02db027c1fc404d879a0fd406b804d24d206920b3c12501460d0a026c18f009903f62008c4901f9018e3fe843307b6018c9b64075a8da0cf4778400380ea000a0b2c61d0005014e029800282c713d40014161897a000a0afd0c10005056e1c6800282b30d2400141558856000a0a9ca2b0005054691b8002829f474c001414d85c2000a0a4cf410005051623580028283119c001413d8c22000a097c60b000504ae3038002825317b400141278bd6000a092c5e90005048e30a80028243185c001411d8c26000a08dc47100050456171800282230b442b9402d800603c4000811100060454000810d0c3203c408f80fb05b2045c18687b3118e004407b82ef023a00b208ac00301e20b640018001022a029c0788ebd0c2a3afa08ac001022a047c07d9091217e) (ReplayFast.packedGroup 6 0x38c0158025033a009c01484e317f6165c3428dc516c606cc128808e805303848044027800a0fb42c780f104ee15c42658dc4804b057446a83ed0b1e03c42b884cb01c23a9a00ac0150ed2001c0008072802b001c0008015108a01ca00ac015000e04a4000819f0042008c0398017003601fc044808b011a4c1c4049141224206dc0324023800a11dc0038001015a01640394021800e00040da8072802b001c000883b00e5001e00280f3000e0014010844d028200540119155098d008e0038005004205147d14021800a001c098929d000d00560038005026a0004069400f81e60012004c00507de04b40584007800e1a5c0038027001e038404f80050052047c00a8221041e050c01780230ae203c4012803300420efc004402f886a111a011c029002a01240028007004e050c1078221023e079400780e1013e00cc01780f100420efc0128009806a0d2c73a8d5b1b6600240114035813e000402a4025804e0054107809f000e038406b8001118e3fd489b80548043003c21a800701c2035c04f802102723a8a010c007004e0054107800f086a038406b809f006a009489b80211ce900d600380e11d4500be06b800122aa3ebc26590711179005600380e1005e131c003802703ca038404f80148053001c01381e501c2027c014802f098e00562b88014805f001c01381e5001e10d4070802f06ba091411d4029801e10d404f800701c2035c083804b1f2e02fc4f687b30ea60edc078803f277201b2013c00701c220448d6828703f2001c0708811235a0a1c00ec13f0009005680e8670801f001c07081ef000e003c0ae802703ca00044dd400f801e005400380e101ae027c0028127028a488401f924f003a009c01480350526082c29980991f0e15c405580390b0d00d606b823b075609141ac91368053035c7cb804b041e4c0c4f69136804f001c0709221000a05141a9401d800e03840f289fa801f001c04f8005000200540a2801d004e26fc007805e803b001c07080d70b1e3a9c0b189ed1482142c03486750ea10056003809f00022a6c4d98923001f068c00e4007800a00040038029002a0514007803502ba2a8c54e833d09da0b7201ac09f0052003c0038005002a0514071800100be12b401a83af06963dd421c833d0db62c9c3a191be806b00d461b8b2307da01ea01ac001067a0154834400f8052003c04f8377000e001400a814500022a1c2a783af152500560008091013e000402f8043005200d40078007033a005427086ef0d9a013406e8b03008a2c8a026cb07008a2c9a021c0350052001c2ef82f9021a067400a8846806b027c007802b88ee0012007c00f000a046c1a0400f800a046c01e8007013e003c6b7835d00563d3c1f7402b800a046c04f812c801f00140079351007a001c002811b001e041c078802b27723a3a015c0f1007a001c002811b001e041c7cb80290c3208741178229006602940158e79007a001408d81071f2e347c6f7834715b227b4066402b806a0d846ad8dbb1a4239246f88177073e00ac13c86a107c61c22007c005007a00a430c80071942003c07883ef06ce415c1ae90ad195632bc463861b00d5003e01e8005000e4afc08d80290c32027c8aa85710076132c8dd800f2722186c04a402981ae00a201fc0e907f203ac07840298052001c04f800500022b2c52d803f0122046c0a28a97067e2a9a01fc4ff01d200040ce803f154e00f454b8add067a0fb428f86c320a900fe08f8435069604146ad8d451ade0d72014c0070002035c5694027800a004601e81450139001e08680d70002009c1f6800711fe247448d89330552177c49682f90cfd001e05180d7013e043401383ed01e200ec8aa801d219a000400380a301ae027c086802707da03c401d8001002229c40538e748023001400e80f1005215c486680d7000203fca1c801100b600fc0ac8145150e013c553403fa19a000409680470de600f40408152805301c409d812d2035009e04f810d003a035c000892f078229b456e85df05f2009c1f0803b09620322013c001137e35fc497401d80020fe40ab80f0803304b40234007935a22f400c8511000e026c05f80e4802b037c06a4013800a046c1fc88b501e1003600680e8801f01bc64f400d8a76163c6164005801a035c00280f1013e455400791bb029e4afc00080131d163a7400a8c470696300a00ac4ad1545004e006800501e2053c00792bf013e30a400e8bee801b035c00280f1013e455400791bb007e053c00a8001002600340ae8dbf1d3a009c256805e804f010c61c400d800a03c40a7800f257e003400e8026801b0014078809f029e00542c78ea1001a379446d402781ae00045534013804e027c0a7800501e20fe48668001001e058406b915523764afc0948029009a4fb400981fd080200cc16483d3019e1d6c17980c127322a9a026c00100520014078814f001e4afc745834b150d00a606b800501e2027c8aa800f2376053c0ae802906ee4c4c5ec4029801e053c0ae8027013e001407883f9219a00040b080d722aa46ec9f680130802033c0608e9c801f027c000805f001e00f40a7854f0052003c013809f007e053c00280f107f2433400a8dbf033a010c473814705ae0142021c33d21060c6c886400f8086009c04f80d7001e03a40a78259007a00fc00280f107f2433400a8dbf033a)) (q (ReplayFast.packedGroup 4 0x240968f4f1271000e09e8002801b04bc001400b823a000a004c1150005001e03b8002800b000c3fe81230015000e06b809f000e002400680030012001c16a80070012081400780a3001a08e49878005002600447e982c723e641d42888669031603642268f0d048a040a009c00700020224089869700e5004600381290591003e003800501b6110c42b40038146000a006c009000a04fc34b800700024c1c006803d00e500361e5800680130034004800f195900260028009028a00f4000829f000a0044004400d801a00140048041000a03c41b38012801b00140068363002703cc741400d800a03cc7474009800e0014004800d01e6000a006c01d0013003407880090a3a001c0948001033e0084039802300b2005c00d805d260e450403c400d80121474003800107f243340394009800a0054012800d08ee00241f680f1257e09dc1fc91550ae2132c98d91bb0a7e004c01388730b1e4aaa013c0e110c5004e6dd8dc1086e3512004c00d004a004c0138c47007e06741a5835f1b763ecc0044027804a009c1a580bc804f009400684ad002600140038129033a4d6474682511b75004e0028477001a009447988fb00260d2c256835f1d1a1d4c56c80ca801b00540148015001a03840b14025802a00940008a9a804b0004553815d000a) (q (ReplayFast.packedGroup 3 0xb454b8a85033a0ce46e6400b8002003c08f80110026002c0068ebc80270f846bf807c80230014077400f800a00044d8800f000226e419e800b1dc1003e00080d7041a001c04f805f07da41543768f1d1356270c91c8458801b001400c83f8800b002400293070006002c02580312515001600480110026001401e800700164a7404f800d1e8e003c45a806301ae027c005803d003e02a477e400f801e000c005886c8027004401e809f001602043fe4011800e004401e800b00124a74007800301ae027c006803b22aa0fe403090cd06860f7c219860919be20e443688a48023002c001821306d9003e001809f0016) (ReplayFast.packedGroup 2 0x180090002024404f800501ae000400580ef0002017c0038011006e0bcc00680c9094e003c56e4011800a042454b400f800e000417980370192003402f83ed000a017c27281170dde491454b400d833a017a005c005023e001c06b800b00ce0004007803b001a011c07d400d800a000402f80d700fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31698 : (runProg 6 (evenMask 217) (s31698,get4 s31698 0) p31698).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h44 h52 h64 h66 h74 h84 h89 h96 h98 h100 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s31698 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4585,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),(R Z5272 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5814 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7548 u44 44),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4778 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R (R Z5370 u26 26) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z6799,Z2295,Z2295⟩,⟨Z3445,(R (R Z7745 u28 28) u98 98),Z3445,Z3445⟩⟩,⟨⟨Z497,(R (R Z4922 u14 14) u22 22),Z497,Z497⟩,⟨Z1592,Z5467,Z1592,Z1592⟩,⟨(R u57 Z2512 57),Z6931,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3782,(R Z7845 u44 44),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z725 7),(R Z5036 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1903,Z5708,Z1903,Z1903⟩,⟨(R (R Z2767 u118 118) u125 125),Z7277,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R Z4094 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),(R Z5291 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2128 121),Z5839,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7596 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4797 u26 26),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),(R Z5386 u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2347 u125 125),(R (R Z6840 u28 28) u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3546,(R (R Z7765 u28 28) u44 44),Z3546,Z3546⟩⟩,⟨⟨Z551,(R (R Z4942 u14 14) u26 26),Z551,Z551⟩,⟨(R u1 Z1666 1),Z5489,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6994 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3835⟩,⟨⟨Z785,(R Z5052 u14 14),Z785,Z785⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5740 u120 120),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2865,Z7365,Z2865,Z2865⟩,(R Z4271 u26 26)⟩⟩,⟨⟨⟨Z141,(R Z4684 u120 120),Z141,Z141⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5311 u22 22) u120 120),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2217,Z5862,Z2217,Z2217⟩,⟨Z3319,(R Z7632 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z368 71),Z4861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R Z5402 u26 26),Z1372,Z1372⟩,⟨Z2434,(R (R Z6859 u44 44) u98 98),Z2434,Z2434⟩,⟨Z3671,Z7790,Z3671,Z3671⟩⟩,⟨⟨(R u74 Z588 74),(R (R Z4963 u14 14) u120 120),(R u74 Z588 74),(R u74 Z588 74)⟩,⟨Z1729,(R Z5533 u29 29),Z1729,Z1729⟩,⟨Z2642,Z7035,Z2642,Z2642⟩,Z3884⟩,⟨⟨(R u1 Z823 1),(R (R Z5206 u22 22) u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1987 7),Z5762,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7450 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4308 u26 26)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4737 u14 14) u29 29),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1075,(R (R Z5331 u26 26) u29 29),Z1075,Z1075⟩,⟨Z2269,(R Z6760 u44 44),Z2269,Z2269⟩,⟨Z3380,(R Z7723 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u74 Z469 74),Z4882,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1436,(R Z5420 u29 29),Z1436,Z1436⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6877,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3737,(R (R (R Z7813 u44 44) u52 52) u98 98),Z3737,Z3737⟩⟩,⟨⟨Z646,(R Z5011 u14 14),Z646,Z646⟩,⟨(R u36 Z1819 36),(R Z5555 u29 29),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2694,(R Z7254 u28 28),Z2694,Z2694⟩,Z4010⟩,⟨⟨Z899,(R (R Z5228 u22 22) u29 29),Z899,Z899⟩,⟨Z2030,(R Z5787 u120 120),Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R Z7481 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4411 u29 29) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4600,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,(R Z5276 u22 22),Z969,Z969⟩,⟨(R u57 Z2089 57),(R Z5820 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z3103 128),(R (R Z7562 u44 44) u52 52),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4783 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R Z5374 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6810 u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,(R Z7749 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z515,(R (R Z4928 u14 14) u22 22),Z515,Z515⟩,⟨Z1598,Z5472,Z1598,Z1598⟩,⟨(R u121 Z2535 121),(R Z6955 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3801,(R Z7850 u44 44),Z3801,Z3801⟩⟩,⟨⟨(R u71 Z740 71),(R Z5040 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1911,Z5713,Z1911,Z1911⟩,⟨Z2825,(R Z7287 u44 44),Z2825,Z2825⟩,(R (R Z4191 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1012 84),(R Z5296 u22 22),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R Z5844 u120 120),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u10 10) u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3246 128),(R Z7605 u98 98),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4816 u29 29),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),(R Z5390 u26 26),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2404,(R (R Z6844 u28 28) u44 44),Z2404,Z2404⟩,⟨Z3575,(R Z7769 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R (R Z4946 u14 14) u26 26),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6999 u28 28) u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3860⟩,⟨⟨Z797,(R Z5056 u14 14),Z797,Z797⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5747 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2874 u120 120),(R Z7388 u44 44),(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z4283 u26 26)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4699 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1053,(R Z5317 u26 26),Z1053,Z1053⟩,⟨Z2222,Z5868,Z2222,Z2222⟩,⟨Z3333,(R Z7690 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z387,(R Z4865 u120 120),Z387,Z387⟩,⟨(R Z1389 u89 89),(R Z5406 u26 26),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2441,Z6863,Z2441,Z2441⟩,⟨Z3696,(R Z7794 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z599,(R (R Z4970 u14 14) u29 29),Z599,Z599⟩,⟨(R u36 Z1771 36),(R Z5541 u29 29),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2649,(R Z7200 u52 52),Z2649,Z2649⟩,Z3935⟩,⟨⟨(R u65 Z849 65),(R Z5212 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1996 7),Z5770,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R Z7459 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4342⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R Z4745 u14 14),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1114,(R (R Z5335 u26 26) u29 29),Z1114,Z1114⟩,⟨Z2275,(R Z6769 u28 28),Z2275,Z2275⟩,⟨Z3388,(R Z7730 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u74 Z476 74),Z4890,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5426 u29 29),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u128 Z2486 128),(R Z6881 u52 52),(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3756,(R Z7823 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u74 Z679 74),(R Z5016 u14 14),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z5567 u29 29),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7258,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z4028⟩,⟨⟨Z908,(R (R (R Z5232 u22 22) u29 29) u120 120),Z908,Z908⟩,⟨(R u36 Z2042 36),Z5794,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z3046 121),(R Z7485 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4610 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1000 84),(R Z5281 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2112 121),(R Z5825 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u128 Z3115 128),(R Z7578 u28 28),(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4789 u26 26),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z5378 u26 26),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2332,(R Z6816 u52 52),Z2332,Z2332⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z535,(R (R Z4932 u14 14) u22 22),Z535,Z535⟩,⟨(R Z1603 u96 96),Z5477,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 Z2544 121),(R Z6972 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3808⟩,⟨⟨(R u71 Z748 71),(R (R Z5044 u14 14) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1921,Z5719,Z1921,Z1921⟩,⟨Z2832,(R Z7292 u52 52),Z2832,Z2832⟩,(R Z4221 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4663 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5301 u22 22),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u74 Z2166 74),(R Z5851 u120 120),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3256,Z7613,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z344 7),(R Z4825 u29 29),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5394 u26 26) u120 120),Z1341,Z1341⟩,⟨Z2417,(R Z6848 u98 98),Z2417,Z2417⟩,⟨Z3644,(R Z7775 u98 98),Z3644,Z3644⟩⟩,⟨⟨(R u74 Z576 74),(R (R Z4950 u14 14) u26 26),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R Z1706 u98 98),Z5502,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨Z2613,(R (R Z7012 u44 44) u98 98),Z2613,Z2613⟩,Z3864⟩,⟨⟨Z806,(R (R Z5198 u22 22) u26 26),Z806,Z806⟩,⟨(R (R Z1973 u98 98) u118 118),Z5753,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨Z2888,(R Z7419 u44 44),Z2888,Z2888⟩,(R Z4292 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4707,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R Z5321 u26 26),Z1060,Z1060⟩,⟨Z2230,Z6724,Z2230,Z2230⟩,⟨Z3351,(R Z7697 u98 98),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z404 1),Z4869,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u84 Z1422 84),(R Z5410 u26 26),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2449,(R Z6867 u52 52),Z2449,Z2449⟩,⟨Z3712,(R Z7800 u98 98),Z3712,Z3712⟩⟩,⟨⟨Z628,(R (R (R Z4976 u14 14) u29 29) u120 120),Z628,Z628⟩,⟨Z1803,(R Z5546 u29 29),Z1803,Z1803⟩,⟨Z2658,(R Z7225 u52 52),Z2658,Z2658⟩,Z3955⟩,⟨⟨Z864,(R Z5216 u22 22),Z864,Z864⟩,⟨(R u71 Z2012 71),Z5777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,(R (R Z7466 u52 52) u98 98),Z3018,Z3018⟩,(R Z4379 u29 29)⟩⟩,⟨⟨⟨Z293,(R Z4749 u14 14),Z293,Z293⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5339 u26 26) u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2284,(R Z6777 u52 52),Z2284,Z2284⟩,⟨Z3425,(R (R Z7737 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u74 Z485 74),Z4894,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5456,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u128 Z2490 128),Z6920,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3760,(R Z7827 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5020 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1871,(R Z5575 u29 29),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7268 u44 44) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4042⟩,⟨⟨Z935,(R Z5261 u22 22),Z935,Z935⟩,⟨Z2050,Z5800,Z2050,Z2050⟩,⟨(R u121 Z3056 121),(R Z7524 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4535⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),(R Z5286 u22 22),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2121 121),Z5834,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3211,(R Z7592 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),(R Z4793 u26 26),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,(R Z5382 u26 26),Z1182,Z1182⟩,⟨(R (R Z2342 u110 110) u125 125),Z6834,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3519,(R (R Z7761 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z543,(R (R Z4936 u14 14) u22 22),Z543,Z543⟩,⟨(R u32 Z1614 32),Z5482,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2551 121),Z6986,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3829⟩,⟨⟨(R u32 Z775 32),(R (R Z5048 u14 14) u120 120),(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1925,Z5732,Z1925,Z1925⟩,⟨Z2838,(R (R Z7354 u28 28) u98 98),Z2838,Z2838⟩,(R Z4239 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4675,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1020 84),(R (R Z5307 u22 22) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2210 u44 44),Z5856,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7625 u52 52),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4856 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R Z5398 u26 26),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2428,(R Z6854 u52 52),Z2428,Z2428⟩,⟨Z3656,(R Z7780 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u74 Z584 74),(R Z4956 u14 14),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u36 Z1723 36),(R Z5506 u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2634 u52 52),(R Z7025 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3880⟩,⟨⟨(R Z810 u96 96),(R (R Z5202 u22 22) u26 26),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1977,Z5757,Z1977,Z1977⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7445 u28 28) u98 98),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4302 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4726 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R Z5325 u26 26),Z1070,Z1070⟩,⟨Z2238,Z6755,Z2238,Z2238⟩,⟨Z3372,(R (R Z7708 u44 44) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z424 65),Z4875,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1429 84),(R Z5414 u26 26),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2453,(R Z6872 u52 52),Z2453,Z2453⟩,⟨Z3719,(R (R Z7808 u44 44) u98 98),Z3719,Z3719⟩⟩,⟨⟨Z635,(R Z5007 u14 14),Z635,Z635⟩,⟨(R Z1814 u100 100),(R Z5550 u29 29),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2662,(R (R Z7249 u28 28) u98 98),Z2662,Z2662⟩,Z3971⟩,⟨⟨(R u84 Z891 84),(R Z5221 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u71 Z2019 71),Z5782,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),(R Z7472 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4396 u29 29)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4773 u22 22),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u7 Z1135 7),(R Z5366 u26 26),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2291,Z6788,Z2291,Z2291⟩,⟨Z3436,(R (R Z7741 u28 28) u98 98),Z3436,Z3436⟩⟩,⟨⟨(R u74 (R Z491 u66 66) 74),(R Z4901 u120 120),(R u74 (R Z491 u66 66) 74),(R u74 (R Z491 u66 66) 74)⟩,⟨(R u32 Z1560 32),Z5462,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u128 Z2500 128),Z6926,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3775,(R Z7832 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5026 u14 14) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1898,(R (R Z5581 u29 29) u120 120),Z1898,Z1898⟩,⟨Z2758,Z7273,Z2758,Z2758⟩,(R (R Z4059 u14 14) u26 26)⟩,⟨⟨(R Z942 u20 20),(R Z5268 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z2077 u100 100) u120 120),Z5810,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3060 121),(R Z7537 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4587,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),(R Z5273 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5815 u120 120),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7557 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4780 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R Z5371 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2306,Z6801,Z2306,Z2306⟩,⟨Z3447,(R (R (R Z7746 u28 28) u52 52) u98 98),Z3447,Z3447⟩⟩,⟨⟨Z499,(R (R (R Z4923 u14 14) u22 22) u29 29),Z499,Z499⟩,⟨Z1594,Z5468,Z1594,Z1594⟩,⟨(R u57 Z2515 57),Z6940,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3784,(R Z7846 u52 52),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z733 71),(R Z5037 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1905,Z5710,Z1905,Z1905⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7283 u44 44),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4639 u120 120),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z1009 84),(R Z5292 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2131,(R Z5840 u120 120),Z2131,Z2131⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7597 u98 98),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4798 u26 26),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R (R Z5387 u26 26) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2401,(R Z6841 u28 28),Z2401,Z2401⟩,⟨Z3547,(R (R Z7766 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z4943 u14 14) u26 26),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R u1 Z1674 1),Z5494,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6995 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3854⟩,⟨⟨Z788,(R Z5053 u14 14),Z788,Z788⟩,⟨(R Z1947 u54 54),Z5741,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2866,(R Z7372 u98 98),Z2866,Z2866⟩,(R Z4273 u26 26)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4691,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R Z1046 u22 22),(R Z5312 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2219,Z5864,Z2219,Z2219⟩,⟨Z3321,(R Z7658 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z369 71),Z4862,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1373,(R Z5403 u26 26),Z1373,Z1373⟩,⟨Z2438,(R Z6860 u98 98),Z2438,Z2438⟩,⟨Z3672,(R Z7791 u44 44),Z3672,Z3672⟩⟩,⟨⟨Z590,(R Z4964 u14 14),Z590,Z590⟩,⟨Z1732,(R Z5538 u29 29),Z1732,Z1732⟩,⟨Z2644,(R Z7036 u52 52),Z2644,Z2644⟩,Z3885⟩,⟨⟨(R u65 Z840 65),(R (R Z5207 u22 22) u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5764,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2946 57),(R (R Z7451 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4311 u26 26)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z4740 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1103,(R (R Z5332 u26 26) u29 29),Z1103,Z1103⟩,⟨Z2271,Z6761,Z2271,Z2271⟩,⟨Z3382,Z7724,Z3382,Z3382⟩⟩,⟨⟨(R u74 Z470 74),(R Z4886 u120 120),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u84 Z1440 84),(R Z5421 u29 29),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6878 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3738,(R (R Z7814 u44 44) u98 98),Z3738,Z3738⟩⟩,⟨⟨Z647,(R Z5012 u14 14),Z647,Z647⟩,⟨(R u36 Z1822 36),(R (R Z5556 u29 29) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u84 Z2696 84),(R (R Z7255 u28 28) u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4014⟩,⟨⟨(R u84 Z901 84),(R (R Z5229 u22 22) u29 29),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z2036 36),Z5790,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3033 57),Z7482,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4419 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4602,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R Z5277 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2093 57),Z5821,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z3104 128),(R Z7563 u44 44),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4784 u26 26),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5375 u26 26),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6811,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3489,(R (R Z7750 u28 28) u44 44),Z3489,Z3489⟩⟩,⟨⟨Z519,(R (R Z4929 u14 14) u22 22),Z519,Z519⟩,⟨(R Z1600 u96 96),Z5474,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2538 121),(R Z6961 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3803,(R (R Z7851 u44 44) u52 52),Z3803,Z3803⟩⟩,⟨⟨(R u71 Z742 71),(R Z5041 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1914,(R Z5714 u120 120),Z1914,Z1914⟩,⟨Z2826,(R (R Z7288 u44 44) u52 52),Z2826,Z2826⟩,(R Z4210 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4655,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1013 84),(R Z5298 u22 22),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z2160 u10 10) u44 44) u58 58),Z5846,(R (R (R Z2160 u10 10) u44 44) u58 58),(R (R (R Z2160 u10 10) u44 44) u58 58)⟩,⟨(R u128 Z3247 128),(R Z7607 u98 98),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4817 u29 29),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1256 u26 26) u29 29),(R Z5391 u26 26),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2405,(R Z6845 u28 28),Z2405,Z2405⟩,⟨Z3613,(R Z7771 u98 98),Z3613,Z3613⟩⟩,⟨⟨(R u74 Z573 74),(R (R Z4947 u14 14) u26 26),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u65 Z1701 65),Z5498,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2610 u98 98) u122 122),Z7003,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3861⟩,⟨⟨Z799,(R (R Z5193 u22 22) u26 26),Z799,Z799⟩,⟨Z1954,Z5749,Z1954,Z1954⟩,⟨(R Z2875 u120 120),(R Z7390 u52 52),(R Z2875 u120 120),(R Z2875 u120 120)⟩,(R Z4284 u26 26)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4702,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1054,(R Z5318 u26 26),Z1054,Z1054⟩,⟨Z2223,(R Z5869 u120 120),Z2223,Z2223⟩,⟨Z3335,(R Z7692 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),Z4866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1390 u89 89),(R Z5407 u26 26),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2444,Z6864,Z2444,Z2444⟩,⟨Z3707,(R Z7796 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4972 u14 14) u29 29),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u36 Z1773 36),(R Z5542 u29 29),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2651,(R Z7211 u44 44),Z2651,Z2651⟩,Z3939⟩,⟨⟨(R u65 Z853 65),(R Z5213 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R Z7461 u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4343⟩⟩,⟨⟨⟨Z287,(R Z4746 u14 14),Z287,Z287⟩,⟨(R Z1123 u94 94),(R (R Z5336 u26 26) u29 29),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2278,Z6772,Z2278,Z2278⟩,⟨Z3390,(R Z7732 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u74 Z478 74),(R Z4891 u120 120),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5428 u29 29) u120 120),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2487,(R Z6883 u52 52),Z2487,Z2487⟩,⟨Z3757,Z7824,Z3757,Z3757⟩⟩,⟨⟨Z680,(R Z5017 u14 14),Z680,Z680⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z5568 u29 29),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2719,(R Z7261 u44 44),Z2719,Z2719⟩,Z4030⟩,⟨⟨(R Z915 u66 66),(R (R Z5233 u22 22) u29 29),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z2044,Z5795,Z2044,Z2044⟩,⟨(R u121 Z3047 121),(R Z7488 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4611 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R (R Z5282 u22 22) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2115 121),Z5827,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u128 Z3116 128),(R (R Z7589 u28 28) u98 98),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4790 u26 26),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5379 u26 26) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2334,(R Z6827 u52 52),Z2334,Z2334⟩,⟨Z3500,(R Z7754 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z538,(R (R Z4933 u14 14) u22 22),Z538,Z538⟩,⟨(R Z1604 u96 96),(R Z5478 u120 120),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u121 Z2547 121),Z6976,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3826⟩,⟨⟨(R u71 Z749 71),(R Z5045 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1922,Z5721,Z1922,Z1922⟩,⟨Z2833,(R Z7303 u44 44),Z2833,Z2833⟩,(R Z4222 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4666,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1017 84),(R Z5302 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R Z2183 u98 98) u110 110) u122 122),Z5852,(R (R (R Z2183 u98 98) u110 110) u122 122),(R (R (R Z2183 u98 98) u110 110) u122 122)⟩,⟨Z3257,(R Z7614 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z361 71),Z4849,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z5395 u26 26),Z1355,Z1355⟩,⟨Z2420,Z6849,Z2420,Z2420⟩,⟨Z3645,Z7777,Z3645,Z3645⟩⟩,⟨⟨Z577,(R (R Z4951 u14 14) u26 26),Z577,Z577⟩,⟨(R u36 Z1715 36),(R Z5503 u120 120),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2629,(R Z7018 u44 44),Z2629,Z2629⟩,Z3866⟩,⟨⟨(R Z807 u96 96),(R (R Z5199 u22 22) u26 26),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5754,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7437,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4295 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4711 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,(R Z5322 u26 26),Z1062,Z1062⟩,⟨Z2232,Z6726,Z2232,Z2232⟩,⟨Z3352,(R Z7701 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4870,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1423,(R Z5411 u26 26),Z1423,Z1423⟩,⟨Z2450,Z6868,Z2450,Z2450⟩,⟨Z3713,(R (R Z7801 u52 52) u98 98),Z3713,Z3713⟩⟩,⟨⟨Z629,(R (R Z4977 u14 14) u29 29),Z629,Z629⟩,⟨Z1805,(R Z5547 u29 29),Z1805,Z1805⟩,⟨Z2659,(R Z7238 u28 28),Z2659,Z2659⟩,Z3959⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5218 u22 22),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2013 71),Z5778,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z7469,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4387 u29 29)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4750 u14 14),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5363 u26 26),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2287,(R Z6783 u28 28),Z2287,Z2287⟩,⟨Z3428,(R Z7738 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u74 (R Z487 u66 66) 74),(R Z4895 u120 120),(R u74 (R Z487 u66 66) 74),(R u74 (R Z487 u66 66) 74)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u128 Z2497 128),(R Z6922 u28 28),(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3761,(R (R Z7828 u44 44) u52 52),Z3761,Z3761⟩⟩,⟨⟨Z705,(R Z5023 u14 14),Z705,Z705⟩,⟨Z1879,(R Z5576 u29 29),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7269 u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4046⟩,⟨⟨(R Z938 u20 20),(R (R Z5265 u22 22) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2054,Z5803,Z2054,Z2054⟩,⟨(R u121 Z3057 121),(R (R Z7527 u28 28) u44 44),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4623,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1005 84),(R Z5288 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u121 Z2123 121),(R Z5836 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R (R Z7593 u28 28) u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),(R Z4794 u26 26),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u32 Z1191 32),(R Z5383 u26 26),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6835 u44 44),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3521,(R Z7762 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z544,(R (R Z4937 u14 14) u26 26),Z544,Z544⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5485 u120 120),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2556,Z6987,Z2556,Z2556⟩,Z3830⟩,⟨⟨Z776,(R Z5049 u14 14),Z776,Z776⟩,⟨Z1928,Z5736,Z1928,Z1928⟩,⟨Z2862,(R Z7355 u28 28),Z2862,Z2862⟩,(R Z4246 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4676,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1021 84),(R Z5308 u22 22),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z2212 u44 44),(R Z5857 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7627 u44 44),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4857,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),(R Z5399 u26 26),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2429,Z6855,Z2429,Z2429⟩,⟨Z3658,(R Z7785 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u74 Z585 74),(R Z4960 u14 14),(R u74 Z585 74),(R u74 Z585 74)⟩,⟨(R u36 Z1724 36),(R Z5507 u120 120),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2635 u52 52),Z7026,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3881⟩,⟨⟨Z811,(R (R Z5203 u22 22) u26 26),Z811,Z811⟩,⟨(R u7 Z1981 7),(R Z5758 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R Z7446 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4303 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4727 u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1072,(R Z5326 u26 26),Z1072,Z1072⟩,⟨Z2239,(R Z6756 u98 98),Z2239,Z2239⟩,⟨Z3373,(R (R Z7710 u52 52) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z428 65),Z4876,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1430,(R (R Z5415 u26 26) u120 120),Z1430,Z1430⟩,⟨Z2454,(R Z6874 u44 44),Z2454,Z2454⟩,⟨Z3722,(R Z7809 u98 98),Z3722,Z3722⟩⟩,⟨⟨Z637,(R Z5008 u14 14),Z637,Z637⟩,⟨(R Z1815 u100 100),(R Z5552 u29 29),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2663,(R Z7250 u28 28),Z2663,Z2663⟩,(R Z3986 u26 26)⟩,⟨⟨(R u84 Z892 84),(R (R Z5224 u22 22) u29 29),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2021 71),(R Z5783 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),(R Z7477 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4774 u22 22),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),(R Z5367 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2292 u100 100),(R Z6789 u44 44),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3437,(R (R Z7742 u28 28) u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u74 (R Z492 u66 66) 74),(R Z4902 u120 120),(R u74 (R Z492 u66 66) 74),(R u74 (R Z492 u66 66) 74)⟩,⟨(R u32 Z1563 32),Z5464,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2502 u110 110),Z6927,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3776,(R Z7835 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z716 7),(R Z5027 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1899,(R Z5582 u29 29),Z1899,Z1899⟩,⟨Z2761,(R Z7274 u44 44),Z2761,Z2761⟩,(R (R Z4060 u14 14) u26 26)⟩,⟨⟨(R u84 Z944 84),(R Z5269 u22 22),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z2078 u100 100),(R Z5811 u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3069,(R Z7541 u98 98),Z3069,Z3069⟩,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4594,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z952 84),(R (R Z5274 u22 22) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2083,Z5816,Z2083,Z2083⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7559 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4781 u22 22) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R Z5372 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,(R Z6802 u44 44),Z2310,Z2310⟩,⟨Z3470,(R (R Z7747 u28 28) u98 98),Z3470,Z3470⟩⟩,⟨⟨Z503,(R (R Z4926 u14 14) u22 22),Z503,Z503⟩,⟨Z1595,Z5469,Z1595,Z1595⟩,⟨(R u57 Z2516 57),(R Z6942 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3787,(R Z7848 u52 52),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z736 71),(R Z5038 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1908,Z5711,Z1908,Z1908⟩,⟨(R (R Z2770 u118 118) u125 125),Z7284,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R Z4107 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1010 84),(R Z5294 u22 22),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨(R u128 Z3244 128),(R Z7601 u44 44),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4799 u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5388 u26 26),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2402,(R Z6842 u28 28),Z2402,Z2402⟩,⟨Z3560,(R Z7767 u28 28),Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R (R Z4944 u14 14) u26 26),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R u1 Z1675 1),Z5495,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6996 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3858⟩,⟨⟨Z791,(R (R Z5054 u14 14) u120 120),Z791,Z791⟩,⟨(R (R Z1948 u46 46) u54 54),Z5742,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2872 u120 120),(R (R Z7375 u52 52) u98 98),(R Z2872 u120 120),(R Z2872 u120 120)⟩,(R Z4275 u26 26)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4692,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R Z1049 u29 29),(R (R Z5313 u26 26) u29 29),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2220,(R Z5866 u120 120),Z2220,Z2220⟩,⟨Z3326,(R Z7676 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z370 71),Z4863,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1374,(R Z5404 u26 26),Z1374,Z1374⟩,⟨Z2439,(R (R Z6861 u52 52) u98 98),Z2439,Z2439⟩,⟨Z3675,(R (R Z7792 u44 44) u52 52),Z3675,Z3675⟩⟩,⟨⟨Z591,(R (R Z4968 u14 14) u29 29),Z591,Z591⟩,⟨Z1765,(R (R Z5539 u29 29) u120 120),Z1765,Z1765⟩,⟨Z2645,(R Z7192 u28 28),Z2645,Z2645⟩,Z3895⟩,⟨⟨(R u65 Z843 65),(R (R Z5208 u22 22) u29 29),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1992 7),(R Z5765 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2947 57),(R Z7452 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4330⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z4741 u14 14),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1105,(R (R Z5333 u26 26) u29 29),Z1105,Z1105⟩,⟨Z2272,(R Z6762 u52 52),Z2272,Z2272⟩,⟨Z3384,(R Z7727 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u74 Z472 74),Z4888,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R Z1443 u96 96),(R Z5422 u29 29),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6879 u44 44) u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3739,(R (R Z7815 u52 52) u98 98),Z3739,Z3739⟩⟩,⟨⟨Z649,(R Z5014 u14 14),Z649,Z649⟩,⟨(R u36 Z1825 36),(R Z5558 u29 29),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u84 Z2701 84),(R Z7256 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4018⟩,⟨⟨(R u84 Z903 84),(R (R Z5230 u22 22) u29 29),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2038,Z5792,Z2038,Z2038⟩,⟨(R u57 Z3034 57),(R Z7483 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4420 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4603,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R Z5279 u22 22),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2095 57),Z5823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3105,(R Z7566 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4785 u26 26) u29 29),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R Z5376 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6813,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3491,(R Z7751 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z525,(R (R Z4930 u14 14) u22 22),Z525,Z525⟩,⟨(R Z1601 u96 96),Z5475,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2541 121),Z6965,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3805,(R Z7852 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R u71 Z745 71),(R Z5042 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1919,Z5715,Z1919,Z1919⟩,⟨Z2827,(R Z7289 u44 44),Z2827,Z2827⟩,(R Z4213 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4659,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1014 84),(R Z5299 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5847 u120 120),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨Z3254,(R (R Z7608 u44 44) u98 98),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z342 7),(R Z4820 u29 29),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u74 Z1328 74),(R Z5392 u26 26),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2407,(R (R Z6846 u28 28) u52 52),Z2407,Z2407⟩,⟨Z3619,(R (R Z7772 u44 44) u98 98),Z3619,Z3619⟩⟩,⟨⟨(R u74 Z574 74),(R (R Z4948 u14 14) u26 26),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u65 Z1703 65),Z5499,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7005 u44 44),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3862⟩,⟨⟨Z802,(R (R (R Z5194 u22 22) u26 26) u29 29),Z802,Z802⟩,⟨(R (R (R Z1971 u98 98) u110 110) u118 118),(R Z5750 u120 120),(R (R (R Z1971 u98 98) u110 110) u118 118),(R (R (R Z1971 u98 98) u110 110) u118 118)⟩,⟨(R Z2876 u120 120),(R Z7407 u44 44),(R Z2876 u120 120),(R Z2876 u120 120)⟩,(R Z4288 u26 26)⟩⟩,⟨⟨⟨Z194,Z4703,Z194,Z194⟩,⟨Z1056,(R Z5319 u26 26),Z1056,Z1056⟩,⟨Z2224,Z5871,Z2224,Z2224⟩,⟨Z3337,(R (R Z7693 u28 28) u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z401 1),Z4867,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1391 u89 89),(R Z5408 u26 26),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2446,(R Z6865 u44 44),Z2446,Z2446⟩,⟨Z3708,(R Z7798 u98 98),Z3708,Z3708⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4973 u14 14) u29 29),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1791,(R Z5544 u29 29),Z1791,Z1791⟩,⟨Z2655,(R Z7217 u28 28),Z2655,Z2655⟩,Z3943⟩,⟨⟨(R u65 Z856 65),(R Z5214 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2007 71),Z5775,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z7463 u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4350⟩⟩,⟨⟨⟨Z288,(R Z4747 u14 14),Z288,Z288⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5337 u26 26) u29 29) u120 120),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2280,Z6774,Z2280,Z2280⟩,⟨Z3422,(R (R Z7733 u28 28) u98 98),Z3422,Z3422⟩⟩,⟨⟨(R u74 Z479 74),Z4892,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5429 u29 29),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u128 Z2488 128),(R Z6913 u44 44),(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3758,(R Z7825 u52 52),Z3758,Z3758⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z5018 u14 14) u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z5573 u29 29),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2735,(R Z7265 u98 98),Z2735,Z2735⟩,Z4031⟩,⟨⟨Z917,(R (R Z5234 u22 22) u29 29),Z917,Z917⟩,⟨(R u36 Z2047 36),Z5796,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z3048 121),(R Z7491 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),(R Z5283 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2117 121),Z5828,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3117,(R Z7590 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z330 71),(R Z4791 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R Z5380 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2336,(R Z6831 u98 98),Z2336,Z2336⟩,⟨Z3501,(R (R Z7759 u28 28) u44 44),Z3501,Z3501⟩⟩,⟨⟨Z540,(R (R (R Z4934 u14 14) u22 22) u120 120),Z540,Z540⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5479,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u121 Z2548 121),(R Z6978 u44 44),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827⟩,⟨⟨(R u71 Z751 71),(R Z5046 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1923,Z5723,Z1923,Z1923⟩,⟨Z2834,Z7338,Z2834,Z2834⟩,(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1018 84),(R (R Z5304 u22 22) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2189,Z5853,Z2189,Z2189⟩,⟨(R Z3263 u125 125),(R Z7623 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4852,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5396 u26 26),Z1358,Z1358⟩,⟨Z2423,Z6851,Z2423,Z2423⟩,⟨Z3649,(R Z7778 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z581,(R (R Z4952 u14 14) u29 29),Z581,Z581⟩,⟨Z1718,Z5504,Z1718,Z1718⟩,⟨Z2632,Z7022,Z2632,Z2632⟩,Z3868⟩,⟨⟨(R Z808 u96 96),(R (R Z5200 u22 22) u26 26),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5755,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7440 u44 44),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4297 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4716,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R Z5323 u26 26),Z1064,Z1064⟩,⟨Z2236,(R Z6727 u44 44),Z2236,Z2236⟩,⟨Z3353,(R Z7705 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4873 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1424,(R (R Z5412 u26 26) u120 120),Z1424,Z1424⟩,⟨Z2451,Z6869,Z2451,Z2451⟩,⟨Z3715,(R (R Z7804 u44 44) u98 98),Z3715,Z3715⟩⟩,⟨⟨Z631,(R Z5005 u14 14),Z631,Z631⟩,⟨Z1808,(R (R Z5548 u29 29) u120 120),Z1808,Z1808⟩,⟨Z2660,(R Z7244 u44 44),Z2660,Z2660⟩,(R Z3963 u120 120)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5219 u22 22) u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u71 Z2016 71),Z5779,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7470 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4391 u29 29)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4768 u22 22) u26 26),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1129,(R Z5364 u26 26),Z1129,Z1129⟩,⟨(R Z2289 u100 100),(R Z6785 u98 98),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3430,(R (R Z7739 u28 28) u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u74 (R Z488 u66 66) 74),Z4897,(R u74 (R Z488 u66 66) 74),(R u74 (R Z488 u66 66) 74)⟩,⟨(R u32 Z1558 32),Z5460,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2498,(R Z6924 u98 98),Z2498,Z2498⟩,⟨Z3762,(R Z7829 u44 44),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z707 7),(R Z5024 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R Z5579 u29 29),Z1893,Z1893⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7270 u52 52) u98 98),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4056 u14 14) u22 22)⟩,⟨⟨(R Z940 u20 20),(R Z5266 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2058,(R Z5804 u120 120),Z2058,Z2058⟩,⟨(R u121 Z3058 121),(R Z7531 u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4543 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4627,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1006 84),(R (R Z5289 u22 22) u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u121 Z2125 121),Z5837,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7594 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z334,(R Z4795 u26 26),Z334,Z334⟩,⟨(R u32 Z1202 32),(R Z5384 u26 26),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6837 u52 52),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3524,(R (R Z7763 u28 28) u44 44),Z3524,Z3524⟩⟩,⟨⟨Z545,(R (R (R Z4938 u14 14) u26 26) u29 29),Z545,Z545⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5486,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨Z2560,(R Z6992 u28 28),Z2560,Z2560⟩,Z3831⟩,⟨⟨(R u32 Z777 32),(R Z5050 u14 14),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1931,Z5738,Z1931,Z1931⟩,⟨Z2863,(R Z7357 u28 28),Z2863,Z2863⟩,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4679,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1022 84),(R Z5309 u22 22),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2213 u44 44),Z5859,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u128 (R (R Z3315 u96 96) u120 120) 128),(R (R Z7628 u44 44) u52 52),(R u128 (R (R Z3315 u96 96) u120 120) 128),(R u128 (R (R Z3315 u96 96) u120 120) 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4859,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),(R (R Z5400 u26 26) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2430,(R Z6856 u98 98),Z2430,Z2430⟩,⟨Z3661,(R Z7787 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R u74 Z586 74),(R Z4961 u14 14),(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R u36 Z1726 36),Z5508,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2637 u52 52),(R Z7027 u44 44),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3882⟩,⟨⟨(R u1 Z814 1),(R (R Z5204 u22 22) u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1984 7),Z5760,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z7448 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4304 u26 26) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4734 u14 14) u22 22),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1073,(R (R Z5329 u26 26) u29 29),Z1073,Z1073⟩,⟨Z2240,Z6757,Z2240,Z2240⟩,⟨Z3375,Z7713,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),Z4877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1434 84),(R (R Z5416 u26 26) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2463,Z6875,Z2463,Z2463⟩,⟨Z3733,(R (R Z7810 u52 52) u98 98),Z3733,Z3733⟩⟩,⟨⟨Z641,(R (R Z5009 u14 14) u120 120),Z641,Z641⟩,⟨(R Z1816 u100 100),(R Z5553 u29 29),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2664,(R Z7252 u28 28),Z2664,Z2664⟩,Z3990⟩,⟨⟨(R u84 Z894 84),(R (R Z5225 u22 22) u29 29),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2022 71),Z5785,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3030 57),(R Z7479 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4403 u29 29)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4775 u22 22),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z5368 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2293 u100 100),(R Z6791 u52 52),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3439,(R (R Z7743 u28 28) u98 98),Z3439,Z3439⟩⟩,⟨⟨Z493,Z4903,Z493,Z493⟩,⟨Z1590,Z5465,Z1590,Z1590⟩,⟨Z2507,(R Z6928 u44 44),Z2507,Z2507⟩,⟨Z3778,(R Z7843 u44 44),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z722 7),(R Z5029 u14 14),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1900,(R (R Z5584 u29 29) u120 120),Z1900,Z1900⟩,⟨Z2764,Z7275,Z2764,Z2764⟩,(R (R Z4068 u14 14) u29 29)⟩,⟨⟨(R u84 Z945 84),(R Z5270 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z5812,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3071,(R (R Z7542 u44 44) u98 98),Z3071,Z3071⟩,Z4571⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z5275 u22 22),Z958,Z958⟩,⟨(R u57 Z2086 57),Z5817,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z3102 128),(R Z7561 u44 44),(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4782 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R Z5373 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3471,(R Z7748 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z514,(R (R Z4927 u14 14) u22 22),Z514,Z514⟩,⟨Z1597,(R Z5470 u120 120),Z1597,Z1597⟩,⟨(R u57 Z2518 57),(R Z6944 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3789,(R (R Z7849 u44 44) u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5039 u14 14) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1909,Z5712,Z1909,Z1909⟩,⟨(R Z2771 u125 125),(R Z7285 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4110 u14 14) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4650,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1011 84),(R (R Z5295 u22 22) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5843,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u128 Z3245 128),(R Z7603 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u7 Z339 7),Z4803,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),(R Z5389 u26 26),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2403,(R Z6843 u28 28),Z2403,Z2403⟩,⟨Z3572,(R (R Z7768 u28 28) u52 52),Z3572,Z3572⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4945 u14 14) u26 26),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),(R Z5496 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R Z6997 u28 28) u44 44),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3859⟩,⟨⟨Z795,(R (R Z5055 u14 14) u120 120),Z795,Z795⟩,⟨(R (R Z1949 u46 46) u54 54),Z5743,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2873 u120 120),Z7383,(R Z2873 u120 120),(R Z2873 u120 120)⟩,(R Z4279 u26 26)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4695,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1051,(R Z5316 u26 26),Z1051,Z1051⟩,⟨Z2221,(R Z5867 u120 120),Z2221,Z2221⟩,⟨Z3328,(R (R Z7683 u44 44) u52 52),Z3328,Z3328⟩⟩,⟨⟨Z386,Z4864,Z386,Z386⟩,⟨Z1386,(R (R Z5405 u26 26) u120 120),Z1386,Z1386⟩,⟨Z2440,(R Z6862 u98 98),Z2440,Z2440⟩,⟨Z3677,(R Z7793 u44 44),Z3677,Z3677⟩⟩,⟨⟨Z597,(R (R Z4969 u14 14) u29 29),Z597,Z597⟩,⟨(R u36 Z1768 36),(R Z5540 u29 29),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2647,(R Z7198 u44 44),Z2647,Z2647⟩,(R Z3899 u14 14)⟩,⟨⟨(R u65 Z847 65),(R Z5211 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1995 7),Z5768,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7457 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4334⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R Z4743 u14 14),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1108,(R (R Z5334 u26 26) u29 29),Z1108,Z1108⟩,⟨Z2274,Z6763,Z2274,Z2274⟩,⟨Z3385,(R (R Z7728 u44 44) u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u74 Z473 74),Z4889,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1487,(R Z5425 u29 29),Z1487,Z1487⟩,⟨Z2485,(R Z6880 u44 44),Z2485,Z2485⟩,⟨Z3750,(R (R Z7817 u52 52) u98 98),Z3750,Z3750⟩⟩,⟨⟨Z651,(R Z5015 u14 14),Z651,Z651⟩,⟨(R u36 Z1831 36),(R Z5566 u29 29),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u84 Z2707 84),(R Z7257 u98 98),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z4022⟩,⟨⟨(R u84 Z905 84),(R (R Z5231 u22 22) u29 29),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z2041 36),(R Z5793 u120 120),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3045 121),(R (R Z7484 u44 44) u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4607,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z999 84),(R Z5280 u22 22),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u57 Z2102 57),Z5824,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u128 Z3114 128),(R Z7568 u28 28),(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4788 u26 26),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R Z5377 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2321 u61 61),(R Z6814 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3495,(R (R Z7752 u28 28) u52 52),Z3495,Z3495⟩⟩,⟨⟨Z529,(R (R Z4931 u14 14) u22 22),Z529,Z529⟩,⟨(R Z1602 u96 96),Z5476,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 Z2542 121),(R Z6969 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3806⟩,⟨⟨(R u71 Z746 71),(R Z5043 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1920,Z5716,Z1920,Z1920⟩,⟨Z2830,(R Z7290 u52 52),Z2830,Z2830⟩,(R Z4218 u22 22)⟩⟩,⟨⟨⟨Z88,(R Z4662 u120 120),Z88,Z88⟩,⟨(R u84 Z1015 84),(R (R Z5300 u22 22) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R Z5850 u120 120),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u10 10) u44 44) u46 46) u58 58)⟩,⟨Z3255,(R (R Z7610 u52 52) u98 98),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z343 7),(R Z4822 u29 29),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z5393 u26 26),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R (R Z1336 u89 89) u94 94) u122 122)⟩,⟨Z2413,(R Z6847 u28 28),Z2413,Z2413⟩,⟨Z3620,(R (R Z7774 u52 52) u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u74 Z575 74),(R (R (R Z4949 u14 14) u26 26) u120 120),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R u65 Z1704 65),(R Z5500 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7007 u52 52),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3863⟩,⟨⟨(R Z805 u96 96),(R (R Z5197 u22 22) u26 26),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z5751 u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨Z2877,(R Z7413 u28 28),Z2877,Z2877⟩,(R Z4291 u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4706,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z5320 u26 26),Z1058,Z1058⟩,⟨Z2226,(R Z5872 u120 120),Z2226,Z2226⟩,⟨Z3341,(R (R Z7695 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z402 1),Z4868,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1393 u89 89),(R (R Z5409 u26 26) u120 120),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2448,Z6866,Z2448,Z2448⟩,⟨Z3710,(R (R Z7799 u44 44) u98 98),Z3710,Z3710⟩⟩,⟨⟨Z626,(R (R Z4975 u14 14) u29 29),Z626,Z626⟩,⟨Z1802,(R Z5545 u29 29),Z1802,Z1802⟩,⟨Z2656,(R Z7223 u44 44),Z2656,Z2656⟩,Z3947⟩,⟨⟨(R Z859 u89 89),(R Z5215 u22 22),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u71 Z2010 71),(R Z5776 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7464 u44 44) u98 98),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,(R Z4359 u120 120)⟩⟩,⟨⟨⟨Z289,(R (R Z4748 u14 14) u120 120),Z289,Z289⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5338 u26 26) u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2281,(R Z6775 u44 44),Z2281,Z2281⟩,⟨Z3424,(R Z7734 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u74 Z482 74),Z4893,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5454,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2489,(R Z6915 u52 52),Z2489,Z2489⟩,⟨Z3759,Z7826,Z3759,Z3759⟩⟩,⟨⟨(R u74 Z689 74),(R Z5019 u14 14),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z5574 u29 29) u120 120),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7267 u98 98),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4038 u120 120)⟩,⟨⟨Z932,(R Z5260 u22 22),Z932,Z932⟩,⟨(R u36 Z2049 36),(R Z5799 u120 120),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z3055 121),(R (R Z7523 u28 28) u98 98),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1003 84),(R Z5285 u22 22),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u121 Z2119 121),(R Z5832 u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3121 u122 122),(R Z7591 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4792 u26 26),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R Z5381 u26 26),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2339,Z6832,Z2339,Z2339⟩,⟨Z3505,(R Z7760 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z541,(R (R Z4935 u14 14) u22 22),Z541,Z541⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5480,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R u121 Z2550 121),(R Z6982 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3828⟩,⟨⟨Z758,(R Z5047 u14 14),Z758,Z758⟩,⟨Z1924,(R Z5729 u120 120),Z1924,Z1924⟩,⟨Z2836,(R Z7341 u52 52),Z2836,Z2836⟩,(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4671,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1019 84),(R Z5305 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2207,(R Z5854 u120 120),Z2207,Z2207⟩,⟨(R u128 (R u126 Z3291 126) 128),Z7624,(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4853,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1361,(R Z5397 u26 26),Z1361,Z1361⟩,⟨Z2426,(R Z6852 u44 44),Z2426,Z2426⟩,⟨Z3653,Z7779,Z3653,Z3653⟩⟩,⟨⟨(R u74 Z583 74),(R Z4955 u14 14),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨Z1720,Z5505,Z1720,Z1720⟩,⟨Z2633,Z7024,Z2633,Z2633⟩,Z3875⟩,⟨⟨(R Z809 u96 96),(R (R Z5201 u22 22) u26 26),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R Z1976 u98 98) u110 110) u118 118),Z5756,(R (R (R Z1976 u98 98) u110 110) u118 118),(R (R (R Z1976 u98 98) u110 110) u118 118)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7444 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4299 u26 26)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4722 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1067,(R (R Z5324 u26 26) u120 120),Z1067,Z1067⟩,⟨Z2237,Z6749,Z2237,Z2237⟩,⟨Z3357,(R Z7707 u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4874,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1428 84),(R Z5413 u26 26),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2452,(R Z6870 u44 44),Z2452,Z2452⟩,⟨Z3716,(R (R Z7806 u52 52) u98 98),Z3716,Z3716⟩⟩,⟨⟨Z632,(R Z5006 u14 14),Z632,Z632⟩,⟨(R Z1813 u100 100),(R Z5549 u29 29),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2661,(R Z7248 u28 28),Z2661,Z2661⟩,Z3967⟩,⟨⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5220 u22 22),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨(R u71 Z2018 71),(R Z5780 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),Z7471,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4392 u29 29)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4770 u22 22) u29 29),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u7 Z1132 7),(R Z5365 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2290 u100 100),Z6786,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3434,(R Z7740 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),Z4899,(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨(R u32 Z1559 32),(R Z5461 u120 120),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u128 Z2499 128),Z6925,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3763,(R Z7830 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z710 7),(R Z5025 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1894,(R Z5580 u29 29),Z1894,Z1894⟩,⟨Z2757,(R Z7271 u98 98),Z2757,Z2757⟩,(R (R Z4058 u14 14) u26 26)⟩,⟨⟨(R Z941 u20 20),(R Z5267 u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2071,Z5807,Z2071,Z2071⟩,⟨(R u121 Z3059 121),(R Z7535 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4631,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R Z5290 u22 22),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7595 u28 28) u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4796 u26 26) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5385 u26 26),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6839 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3545,(R (R (R Z7764 u28 28) u44 44) u52 52),Z3545,Z3545⟩⟩,⟨⟨Z546,(R (R Z4941 u14 14) u26 26),Z546,Z546⟩,⟨(R u1 Z1663 1),Z5487,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6993 u28 28) u98 98),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R Z780 u14 14),(R (R Z5051 u14 14) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1937,Z5739,Z1937,Z1937⟩,⟨Z2864,(R (R Z7358 u28 28) u44 44),Z2864,Z2864⟩,(R (R Z4259 u26 26) u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4683 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,(R (R Z5310 u22 22) u120 120),Z1023,Z1023⟩,⟨Z2216,(R Z5861 u120 120),Z2216,Z2216⟩,⟨Z3317,(R Z7630 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z367 71),Z4860,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1366 u28 28),(R Z5401 u26 26),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2431,(R Z6858 u98 98),Z2431,Z2431⟩,⟨Z3663,(R Z7789 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u74 Z587 74),(R Z4962 u14 14),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R u36 Z1728 36),(R Z5532 u29 29),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2640,(R (R Z7032 u44 44) u52 52),Z2640,Z2640⟩,Z3883⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5205 u22 22) u26 26) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1986 7),Z5761,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R (R Z7449 u28 28) u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4307 u26 26)⟩⟩,⟨⟨⟨Z247,(R (R Z4735 u14 14) u26 26),Z247,Z247⟩,⟨Z1074,(R (R Z5330 u26 26) u29 29),Z1074,Z1074⟩,⟨Z2241,Z6759,Z2241,Z2241⟩,⟨Z3378,(R Z7714 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u74 Z467 74),Z4881,(R u74 Z467 74),(R u74 Z467 74)⟩,⟨(R u84 Z1435 84),(R Z5417 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6876 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3735,(R (R Z7812 u44 44) u98 98),Z3735,Z3735⟩⟩,⟨⟨Z644,(R Z5010 u14 14),Z644,Z644⟩,⟨Z1817,(R Z5554 u29 29),Z1817,Z1817⟩,⟨Z2665,(R (R Z7253 u28 28) u44 44),Z2665,Z2665⟩,(R Z3996 u29 29)⟩,⟨⟨Z897,(R (R Z5226 u22 22) u29 29),Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z5786 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),Z7480,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4407 u29 29)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4776 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1145 7),(R Z5369 u26 26),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2294 u100 100),(R Z6798 u98 98),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3443,(R (R (R Z7744 u28 28) u44 44) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z496,(R (R (R Z4921 u14 14) u22 22) u26 26),Z496,Z496⟩,⟨Z1591,Z5466,Z1591,Z1591⟩,⟨(R u57 Z2509 57),(R Z6930 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3780,(R (R Z7844 u44 44) u52 52),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z723 7),(R Z5032 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,(R Z5586 u29 29),Z1902,Z1902⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7276 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4086 u14 14)⟩,⟨⟨(R u84 Z947 84),(R Z5271 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z2080 u120 120),Z5813,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7547,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,(R Z4579 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31698 ok31698)
