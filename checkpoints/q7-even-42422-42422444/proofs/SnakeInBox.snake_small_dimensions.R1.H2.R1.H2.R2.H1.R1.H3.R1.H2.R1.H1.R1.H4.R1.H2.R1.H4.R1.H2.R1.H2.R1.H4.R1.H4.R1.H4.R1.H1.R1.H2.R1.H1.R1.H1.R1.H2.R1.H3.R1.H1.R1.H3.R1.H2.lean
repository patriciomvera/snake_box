import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s41913 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774704907143184412) (lf 7674611236765148987428) (lf 90117)) (node (lf 10625756967207314849808) (lf 756690507761254428) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 50032947060803) (lf 8043735278220454035508) (lf 50032947060803) (lf 50032947060803)) (node (lf 827437) (lf 1130507970007253012) (lf 827437) (lf 827437))) (node (node (lf 756688309946753158) (lf 1035926879402246196) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121824393) (lf 8855473069064303984668) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412361) (lf 1053944574500438074) (lf 53331750412361) (lf 53331750412361)) (node (lf 3350935) (lf 1130511271360757822) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 123154362826848) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 954855486690852904) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 1053959967663112264) (lf 122609976631495) (lf 122609976631495)) (node (lf 3375405) (lf 7674611221371986198536) (lf 3375405) (lf 3375405))) (node (node (lf 10268893321) (lf 8855247886883911794712) (lf 10268893321) (lf 10268893321)) (node (lf 1581121) (lf 94564711465004) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 8855446081551400173658) (lf 15101321425) (lf 15101321425)) (node (lf 3490145) (lf 6051225691885624573972) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1138823) (lf 810740300963545128) (lf 8781559996377811468324) (lf 1138823)) (node (lf 29140078338083) (lf 7822230220953321111580) (lf 29140078338083) (lf 29140078338083)) (node (lf 8043708269824413548682) (lf 981883683269722164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317913796814) (lf 1130517865746268182) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 95118293082253) (lf 1008911878707740736) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 8633850937998068514856) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353681) (lf 105561572573248) (lf 132506252353681) (lf 132506252353681)) (node (lf 3211535) (lf 1130534361910591562) (lf 3211535) (lf 3211535))) (node (node (lf 46732801155093) (lf 126452897923174) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148162724) (lf 1008898682219397160) (lf 12148162724) (lf 12148162724)) (node (lf 1558297154224275530) (lf 128651317035080) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 7674755336560062316552) (lf 3359035) (lf 3359035))) (node (node (lf 102814874558611) (lf 864774699795087384) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 963864884968865836) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 8855473106447699329120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309935) (lf 7453340371076686266388) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 92368037249064) (lf 8191291208715307974694) (lf 1409392645)) (node (lf 99517145063557) (lf 8043645193033766928412) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 864793387868880954) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 1130500274499485732) (lf 811091) (lf 811091))) (node (node (lf 1216014782356914186) (lf 126452897726536) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 3288702989) (lf 7822257249148155150376) (lf 3288702989) (lf 3288702989)) (node (lf 14430134419) (lf 8855401031261475225664) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 6493920521460625080328) (lf 3195163) (lf 3195163))) (node (node (lf 6641530511650192507012) (lf 756688305114120216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362412057) (lf 7896017206044386557996) (lf 4362412057) (lf 4362412057)) (node (lf 14832853149) (lf 963886875201421396) (lf 14832853149) (lf 14832853149)) (node (lf 3375433) (lf 8191020978444014092300) (lf 3375433) (lf 3375433))) (node (node (lf 121506572181645) (lf 8043744270026546003992) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747289283) (lf 94566456524844) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526567) (lf 1130488177992351752) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441023) (lf 7453250300183650320406) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 94567060275244) (lf 8781560002974881234992) (lf 1237127)) (node (lf 1035920284480454790) (lf 8265105201110486532124) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7449731143) (lf 8633995063081749282874) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 1130534359494672422) (lf 2056379) (lf 2056379))) (node (node (lf 139273) (lf 1035944469373550603) (lf 139273) (lf 139273)) (node (lf 11216124826914660876304) (lf 954855485617012776) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 990909030104334484) (lf 8855473088855513284672) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260709) (lf 6493992579054663139336) (lf 3260709) (lf 3260709))) (node (node (lf 14429642899) (lf 8264916047727113371672) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 8633913990591875072044) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451415) (lf 8855419057754612645974) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490133) (lf 7453223273088327909388) (lf 3490133) (lf 3490133))) (node (node (lf 6375858207) (lf 1080947480969642008) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504854511682) (lf 8855301945472603127860) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407411962027) (lf 1130494775330652172) (lf 131407411962027) (lf 131407411962027)) (node (lf 918817895927611416) (lf 8191093043734633545754) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 155659) (lf 85770967253020) (lf 7674638258362913259556) (lf 155659)) (node (lf 6644080675) (lf 774704902646890524) (lf 6644080675) (lf 6644080675)) (node (lf 99739700883462732043010058) (lf 8855392017465150701620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574827) (lf 1130517865612050452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 614411) (lf 981886982677020730) (lf 614411) (lf 614411)) (node (lf 11879653541) (lf 1080949680932519964) (lf 11879653541) (lf 11879653541)) (node (lf 62128917192781) (lf 8855473085556978401338) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178761) (lf 1130525565012131902) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 1080987064931844192) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 954855488435683368) (lf 12550840499) (lf 12550840499)) (node (lf 999917328870719638) (lf 1053962166686400584) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260721) (lf 7674638242969750470664) (lf 3260721) (lf 3260721))) (node (node (lf 32437673631771) (lf 8633913979596758794264) (lf 32437673631771) (lf 32437673631771)) (node (lf 532529) (lf 918828888695078956) (lf 532529) (lf 532529)) (node (lf 6913040483) (lf 1080983764853358682) (lf 6913040483) (lf 6913040483)) (node (lf 3391845) (lf 7453178241490100633620) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1204363) (lf 864783491727163403) (lf 7453277330577507614758) (lf 1204363)) (node (lf 55528894308389) (lf 8633886960198017777692) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 8855446060660679245876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957436235982) (lf 1130494776270176282) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112710479093893) (lf 1035933476472012864) (lf 112710479093893) (lf 112710479093893)) (node (lf 1053944578930204810) (lf 810740296735686696) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8855446076609906966672) (lf 7896161332227578953792) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3326223) (lf 5460866824533992112136) (lf 3326223) (lf 3326223))) (node (node (lf 83418980732527781374738436) (lf 6198808653873847435288) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819259559) (lf 1035920280117870632) (lf 12819259559) (lf 12819259559)) (node (lf 121510733373595) (lf 963882477154910284) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244351) (lf 8781587002582412951560) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 83569595187224) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235342531) (lf 8265123224305089069100) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 1080990361923141732) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391859) (lf 7674737328758622568468) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630814725) (lf 1035920282600914984) (lf 7453376411968333201450) (lf 4630814725)) (node (lf 774711505958748292) (lf 8633941003393546321948) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 990906280989769868) (lf 8265006138411358617658) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056419) (lf 1130514568150859812) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 9060728904) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 864783492264230952) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 8634058116775067467840) (lf 1744981) (lf 1744981)) (node (lf 3375389) (lf 7674512142180183867400) (lf 3375389) (lf 3375389))) (node (node (lf 7822230220957683957892) (lf 8043537104443686584344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171528109228056) (lf 8486313016404165951532) (lf 171528109228056) (lf 171528109228056)) (node (lf 14832804045) (lf 8855446078252865290324) (lf 14832804045) (lf 14832804045)) (node (lf 3195211) (lf 6493929530858903093260) (lf 3195211) (lf 3195211))) (node (node (lf 990878240020267148) (lf 963853891597418520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 112163408068740) (lf 1053936879261270060) (lf 112163408068740) (lf 112163408068740)) (node (lf 1974503) (lf 1130500272620437512) (lf 1974503) (lf 1974503)) (node (lf 702645113813434392) (lf 7453367393773962166294) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 40134925950981) (lf 981879286095626284) (lf 8191264200311683235902) (lf 40134925950981)) (node (lf 22542605918217) (lf 8486484144393913319452) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 8265105217603160948794) (lf 14966989007) (lf 14966989007)) (node (lf 1720444884563640414) (lf 1130512369530224682) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 663569) (lf 1008923970718318603) (lf 663569) (lf 663569)) (node (lf 106114751766697) (lf 92365688209448) (lf 106114751766697) (lf 106114751766697)) (node (lf 65427317907527) (lf 1080969472141819968) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227943) (lf 7674584199774221926408) (lf 3227943) (lf 3227943))) (node (node (lf 1677910037) (lf 8855211858086892765208) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 123710025195679) (lf 1035945568885309526) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424599) (lf 8191120057635816423436) (lf 3424599) (lf 3424599))) (node (node (lf 12819095703) (lf 1053925884144992280) (lf 12819095703) (lf 12819095703)) (node (lf 1035945575395639430) (lf 963869282075738164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1126030764498763946) (lf 1130511268005314572) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 981868290710913048) (lf 7453340374375221149722) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548883) (lf 1035913683047514123) (lf 7305793448880598712356) (lf 548883)) (node (lf 12013838499) (lf 8264916049926136627228) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 963869283015376948) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438324327) (lf 1130493676490096662) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1663115) (lf 1053944574500093963) (lf 1663115) (lf 1663115)) (node (lf 1400875) (lf 774711499716657192) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 1080966173606936634) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3293449) (lf 1130525565414785092) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 126453166162020) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 8486466136592473571368) (lf 1466531) (lf 1466531)) (node (lf 15101255833) (lf 1080987063388209224) (lf 15101255833) (lf 15101255833)) (node (lf 3391797) (lf 7305793433487435923464) (lf 3391797) (lf 3391797))) (node (node (lf 50029859659795) (lf 7822284261949826400280) (lf 50029859659795) (lf 50029859659795)) (node (lf 12953567408) (lf 8265096202707324796972) (lf 12953567408) (lf 12953567408)) (node (lf 106993846205060452603936802) (lf 1035947769519194202) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3408231) (lf 7305649324896429572116) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 92368305455144) (lf 7453367402570055188518) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 8043618171436002656284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 1080962874132430900) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 1130511268944838682) (lf 7584210993) (lf 7584210993))) (node (node (lf 7527046280383705464964) (lf 105561572507659) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 8264952085320225423400) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839167571) (lf 8486457142587358347328) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 6493884492663606050824) (lf 3227925) (lf 3227925))) (node (node (lf 117110136283283) (lf 8043483061248158040088) (lf 117110136283283) (lf 117110136283283)) (node (lf 12752142502) (lf 1035920281728499752) (lf 12752142502) (lf 12752142502)) (node (lf 9224371956933029675210) (lf 8855446073854818779212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 6124985642184786214924) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 8265060162915189489688) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 981879285223211052) (lf 1613893) (lf 1613893)) (node (lf 13208400242012120989734) (lf 131949851967588) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3252619) (lf 6272631657866327261206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 1080956277062172683) (lf 7453340386469849055280) (lf 13221568645)) (node (lf 1368103) (lf 1080949679992668188) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 864793391492759610) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 1130496976098770982) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 1053954472319729740) (lf 1695879) (lf 1695879)) (node (lf 96768634470540) (lf 8043645199630836695080) (lf 96768634470540) (lf 96768634470540)) (node (lf 1531270608053633044) (lf 8486511185782886891584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178785) (lf 7231799291609604079624) (lf 3178785) (lf 3178785))) (node (node (lf 10256777031044749778962) (lf 8633832914803465977880) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1414164371814629418) (lf 7084387488397454164012) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 8634112170965712289876) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 6051225687487578062860) (lf 3178833) (lf 3178833))) (node (node (lf 253975) (lf 8855419023669752184856) (lf 253975) (lf 253975)) (node (lf 56630151028807) (lf 7527136372163099492404) (lf 56630151028807) (lf 56630151028807)) (node (lf 16108011688) (lf 1130514566271811592) (lf 16108011688) (lf 16108011688)) (node (lf 756688309610414104) (lf 8191246163922941165590) (lf 756688309610414104) (lf 756688309610414104)))) (node (node (node (lf 9740205143287027277828) (lf 864790093561856052) (lf 7674755370644922777670) (lf 9740205143287027277828)) (node (lf 3288670245) (lf 8634085118581622439964) (lf 3288670245) (lf 3288670245)) (node (lf 16040714443) (lf 8486484160886587736122) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 1130534359763107882) (lf 3162371) (lf 3162371))) (node (node (lf 14026940557) (lf 1080981567373705302) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833297) (lf 92367433039912) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104419007622332438) (lf 1008922871206674504) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3408169) (lf 7231871349203642138632) (lf 3408169) (lf 3408169))) (node (node (lf 204823) (lf 7527082313574408159256) (lf 204823) (lf 204823)) (node (lf 11732696719620923932702) (lf 864785693166534700) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 8265145767599913156766) (lf 8855473100950141190230) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391835) (lf 7453367388276404027404) (lf 3391835) (lf 3391835))) (node (node (lf 4362313753) (lf 7084306414808068325404) (lf 4362313753) (lf 4362313753)) (node (lf 40136939708425) (lf 1053941275965325364) (lf 40136939708425) (lf 40136939708425)) (node (lf 925803) (lf 1130525561656688652) (lf 925803) (lf 925803)) (node (lf 1035911486239457304) (lf 8781559990880253329434) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138821) (lf 85771236130844) (lf 7453376408669798318116) (lf 1138821)) (node (lf 15235080355) (lf 8855211860285916020764) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 8265123228703135580212) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503584177088541573198) (lf 1130507970141470742) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 81000833945388945089052676) (lf 105562176553024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736873683535806474) (lf 8043555127638289121320) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132505178595533) (lf 1008911876090298432) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244301) (lf 1130525565549002822) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 131950724382820) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 8265123222106065813544) (lf 3557187605) (lf 3557187605)) (node (lf 1843353) (lf 131948912345160) (lf 1843353) (lf 1843353)) (node (lf 3211577) (lf 8781532959386884407304) (lf 3211577) (lf 3211577))) (node (node (lf 85232590831888008332066826) (lf 864774698050256920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5033730115) (lf 8855392013067104190508) (lf 5033730115) (lf 5033730115)) (node (lf 15772442819) (lf 1035951066443448416) (lf 15772442819) (lf 15772442819)) (node (lf 3211631) (lf 7453232284685629177876) (lf 3211631) (lf 3211631)))) (node (node (node (lf 872488965) (lf 963862688562855976) (lf 8191246172719034187814) (lf 872488965)) (node (lf 99517145063587) (lf 837755301054070812) (lf 99517145063587) (lf 99517145063587)) (node (lf 114912724082829) (lf 1035926878798266420) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 1130525562596212762) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 253969) (lf 123154362794056) (lf 253969) (lf 253969)) (node (lf 3020251173) (lf 8855247895680004816936) (lf 3020251173) (lf 3020251173)) (node (lf 14295916739) (lf 8043744292016778559552) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 7674476113383164837896) (lf 3277079) (lf 3277079))) (node (node (lf 117110136316053) (lf 6346436649659320827928) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465551376534) (lf 7084360466799689891884) (lf 104465551376534) (lf 104465551376534)) (node (lf 9224371956382669815962) (lf 112158642569292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227975) (lf 7231790286609372577804) (lf 3227975) (lf 3227975))) (node (node (lf 1946329101) (lf 8043735262827291246616) (lf 1946329101) (lf 1946329101)) (node (lf 55530505183301) (lf 1008900882987483180) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911047) (lf 1080992561886003306) (lf 16040911047) (lf 16040911047)) (node (lf 3416479) (lf 8191093041535610290198) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 92368305897512) (lf 7453376415266868084784) (lf 11074183301)) (node (lf 161635054706722) (lf 8633995046589074866204) (lf 161635054706722) (lf 161635054706722)) (node (lf 5302214727) (lf 1080966172667084858) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 1130512369261789222) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605737) (lf 8633941009990616088616) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832804037) (lf 1053947873035321408) (lf 14832804037) (lf 14832804037)) (node (lf 3293473) (lf 8191029983444245594120) (lf 3293473) (lf 3293473))) (node (node (lf 10671562903) (lf 7084324427007554584600) (lf 10671562903) (lf 10671562903)) (node (lf 105015911276715) (lf 8043618180232095678508) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001999) (lf 1053958869493825620) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375445) (lf 7305604284502109274124) (lf 3375445) (lf 3375445))) (node (node (lf 4228112411) (lf 8855446045267516456984) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512367419458) (lf 8265006135112823734324) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 7181262891) (lf 1130484879725854732) (lf 7181262891) (lf 7181262891)) (node (lf 864774700399067160) (lf 6125057707475405668378) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 6198790635083801870468) (lf 963869285364187188) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 1053928081826021404) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 8781650092566125297862) (lf 1008908577824047162) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3227907) (lf 1130514568956166192) (lf 3227907) (lf 3227907))) (node (node (lf 936845489248239752) (lf 1053962168901124186) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 864788446778294416) (lf 8855355982071061905448) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430134423) (lf 981902372551442504) (lf 14430134423) (lf 14430134423)) (node (lf 3244331) (lf 8191102041038283653128) (lf 3244331) (lf 3244331))) (node (node (lf 1677893641) (lf 8264952076524132401176) (lf 1677893641) (lf 1677893641)) (node (lf 106115691405471) (lf 864785694911365164) (lf 106115691405471) (lf 106115691405471)) (node (lf 1004422578034032798) (lf 1080981566769725526) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3318163) (lf 8191264172823892541452) (lf 3318163) (lf 3318163))) (node (node (lf 6510092313) (lf 8264898035527627112476) (lf 6510092313) (lf 6510092313)) (node (lf 1477220814650114056) (lf 918833286741590068) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 925797) (lf 1130493676355878932) (lf 925797) (lf 925797)) (node (lf 1053925885017407512) (lf 7674593222366639472676) (lf 1053925885017407512) (lf 1053925885017407512)))))) (node (node (node (node (node (lf 155653) (lf 810733703893778460) (lf 8191120070829955956772) (lf 155653)) (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 8265096207105371308084) (lf 58829979623499) (lf 58829979623499)) (node (lf 630829) (lf 1130511268542185492) (lf 630829) (lf 630829))) (node (node (lf 106507) (lf 1080962875676033076) (lf 106507) (lf 106507)) (node (lf 11879653543) (lf 1035913684658733084) (lf 11879653543) (lf 11879653543)) (node (lf 62128917192783) (lf 1080966172667314234) (lf 62128917192783) (lf 62128917192783)) (node (lf 3416479) (lf 1130512370872401982) (lf 3416479) (lf 3416479))) (node (node (lf 82814444134824463330082835) (lf 123154631262304) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959857203) (lf 8486457129393218813992) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631447) (lf 1080981565829988424) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178801) (lf 7231916385199915925512) (lf 3178801) (lf 3178801))) (node (node (lf 10268876937) (lf 810731504266543128) (lf 10268876937) (lf 10268876937)) (node (lf 4362592305) (lf 1080958476085690412) (lf 4362592305) (lf 4362592305)) (node (lf 15101305041) (lf 1008926171754922074) (lf 15101305041) (lf 15101305041)) (node (lf 3514795) (lf 6125012668180596998164) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 810740301231980584) (lf 8191291207615796346916) (lf 1204359)) (node (lf 55528894275619) (lf 7896017197248293535772) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634004080183119200394) (lf 1008905279289163828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957436268774) (lf 1130525562327777302) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112710479126669) (lf 105562176782400) (lf 112710479126669) (lf 112710479126669)) (node (lf 837764100167843978) (lf 8855211866882985787432) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1080987069898670284) (lf 7822338327135587500096) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3244303) (lf 1130525566220091472) (lf 3244303) (lf 3244303))) (node (node (lf 46732801187861) (lf 126452293746699) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148162708) (lf 8486511172588747358248) (lf 12148162708) (lf 12148162708)) (node (lf 1558297154224275482) (lf 131949851967560) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 8191264170624869285896) (lf 3391803) (lf 3391803))) (node (node (lf 120409073885339) (lf 918817891968155672) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235326147) (lf 8634040091381441675308) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8855491120846208843872) (lf 1892455) (lf 1892455)) (node (lf 3342703) (lf 7305793440084505690132) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2483134469) (lf 92365687947275) (lf 7453277332776530870314) (lf 2483134469)) (node (lf 99517413499013) (lf 8265006121918684200988) (lf 99517413499013) (lf 99517413499013)) (node (lf 121510062301325) (lf 7822284280641524072506) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 1130507971080994852) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 126450682888203) (lf 1187979) (lf 1187979)) (node (lf 11068262641749675245580) (lf 837761896379007016) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14698569923) (lf 963875881829974080) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 7231790284410349322248) (lf 3244315) (lf 3244315))) (node (node (lf 7822122132367603810436) (lf 7527028270378879615000) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271601672216) (lf 8043591158634331406380) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 15101305045) (lf 8855401042256591503444) (lf 15101305045) (lf 15101305045)) (node (lf 3408201) (lf 8781316788803793485836) (lf 3408201) (lf 3408201))) (node (node (lf 86321998758028) (lf 8265105198911463276568) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289221) (lf 8634112148975479734316) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1130493675550572552) (lf 127008828350631) (lf 127008828350631)) (node (lf 3473791) (lf 7453277321781414592534) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1368199) (lf 954857688062918700) (lf 7453367415764194721854) (lf 1368199)) (node (lf 1384489) (lf 963856088875843612) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 918836587021303866) (lf 7449862223) (lf 7449862223)) (node (lf 2056413) (lf 1130500274902138922) (lf 2056413) (lf 2056413))) (node (node (lf 3288473609) (lf 1080980467862077524) (lf 3288473609) (lf 3288473609)) (node (lf 11216124835161333661712) (lf 963862685005971496) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1761367) (lf 1035933475868033088) (lf 1761367) (lf 1761367)) (node (lf 3309861) (lf 7231862342004387381256) (lf 3309861) (lf 3309861))) (node (node (lf 14429708439) (lf 774702705502683160) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998013082) (lf 8855274919476792344620) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105784551419033653416149022) (lf 981902374967394390) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3539285) (lf 7674584201973245181964) (lf 3539285) (lf 3539285))) (node (node (lf 10671579287) (lf 83571340247064) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 864790092957876276) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407411765419) (lf 1130496974353940492) (lf 131407411765419) (lf 131407411765419)) (node (lf 954846692946640920) (lf 7453232287984164061210) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 286731) (lf 954848891969896476) (lf 8191147092427720228900) (lf 286731)) (node (lf 2886000675) (lf 7822194192156302082076) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 954862085505450036) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 1130525562193559572) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155211) (lf 1008908580441292858) (lf 1155211) (lf 1155211)) (node (lf 11342749833) (lf 6641602578033813061672) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192777) (lf 1035930177333149754) (lf 62128917192777) (lf 62128917192777)) (node (lf 3211529) (lf 1130534361105285182) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 123154363039840) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 8043744278822639026216) (lf 12148170915) (lf 12148170915)) (node (lf 15101255893) (lf 119855223881800) (lf 15101255893) (lf 15101255893)) (node (lf 3309873) (lf 8191147077034557440008) (lf 3309873) (lf 3309873))) (node (node (lf 32437539397651) (lf 8855274908481676066840) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953567408) (lf 8633995055385167888428) (lf 12953567408) (lf 12953567408)) (node (lf 7181492323) (lf 119855223963738) (lf 7181492323) (lf 7181492323)) (node (lf 3457381) (lf 6272631656766815633428) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 864783496760524840) (lf 8191147093527231856678) (lf 1335435)) (node (lf 29140078338053) (lf 8855247889082935050268) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679437) (lf 1008905281033994292) (lf 1679437) (lf 1679437)) (node (lf 131407344877774) (lf 1130496975293464602) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 112711552966797) (lf 1035933474257109003) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 7822230227550390878248) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670224) (lf 8043735284817523802176) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3522835) (lf 5682227753418909384712) (lf 3522835) (lf 3522835))) (node (node (lf 83418980840614172431630340) (lf 6346382606463792283672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12819259543) (lf 1053934678895788072) (lf 12819259543) (lf 12819259543)) (node (lf 122610245066907) (lf 8855401037858544992332) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277119) (lf 5534689831825006821388) (lf 3277119) (lf 3277119))) (node (node (lf 8043618172539944263818) (lf 1053925882802536472) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161633475) (lf 981879283478380588) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 126452293746788) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473779) (lf 7674755343157132083220) (lf 3473779) (lf 3473779)))) (node (node (node (lf 9463472261) (lf 1053934680841994280) (lf 7674755355251759988778) (lf 9463472261)) (node (lf 810740302977712260) (lf 8855301932278463594524) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 990904631520952460) (lf 8486367067296275890234) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056403) (lf 1130517866685792292) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 963882479503720524) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 7527136365566029725736) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 8855419045659984740416) (lf 46734814781461) (lf 46734814781461)) (node (lf 3440925) (lf 8191020976244990836744) (lf 3440925) (lf 3440925))) (node (node (lf 7822230220957885309060) (lf 8264898033328603856920) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1531963) (lf 8633886968994110799916) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 1053958868151599188) (lf 14832803997) (lf 14832803997)) (node (lf 3260747) (lf 7231799293808627335180) (lf 3260747) (lf 3260747))) (node (node (lf 120956816359564) (lf 8265123213309972791320) (lf 120956816359564) (lf 120956816359564)) (node (lf 116561454579844) (lf 8633913994989921583156) (lf 116561454579844) (lf 116561454579844)) (node (lf 16175128745) (lf 1130507969201946632) (lf 16175128745) (lf 16175128745)) (node (lf 702645114081869848) (lf 7674728322658879438870) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 40134926016521) (lf 94567328940076) (lf 7674737355146901635140) (lf 40134926016521)) (node (lf 3288670247) (lf 8634058096983858167836) (lf 3288670247) (lf 3288670247)) (node (lf 16040730831) (lf 8855401027962940342330) (lf 16040730831) (lf 16040730831)) (node (lf 1720444884563640382) (lf 1130514568553513002) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5436219409) (lf 117656804687958) (lf 5436219409) (lf 5436219409)) (node (lf 97318390276241) (lf 1035920280117641256) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 1008918473160097864) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260711) (lf 8191093033839028895752) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 6862999526919656341528) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956091) (lf 7822284272944942678060) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 1053959967663226966) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473751) (lf 7453277316283856453644) (lf 3473751) (lf 3473751))) (node (node (lf 14966579351) (lf 1080947481909264408) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575865442438) (lf 981883680853655604) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1126030764498567338) (lf 1130512367516958732) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 1008889888475185176) (lf 7453376403172240179226) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 548899) (lf 1035913685531148316) (lf 7453367401470543560740) (lf 548899)) (node (lf 15235063971) (lf 774704904525938716) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 8634040095779488186420) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324303) (lf 1130494776001740822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 1053944576715079738) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 7527046293573482151976) (lf 58827831877675) (lf 58827831877675)) (node (lf 101553901350691461298487312) (lf 918839882200711232) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326217) (lf 1130534361507938372) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 128652189450340) (lf 12013756563) (lf 12013756563)) (node (lf 1466515) (lf 8634040089182418419752) (lf 1466515) (lf 1466515)) (node (lf 1761433) (lf 123153758814280) (lf 1761433) (lf 1761433)) (node (lf 3506485) (lf 7453367386077380771848) (lf 3506485) (lf 3506485))) (node (node (lf 50031738740763) (lf 7896071238244798824472) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581232) (lf 954857685714108460) (lf 1581232) (lf 1581232)) (node (lf 15772475619) (lf 8855491117547673960538) (lf 15772475619) (lf 15772475619)) (node (lf 3424615) (lf 7453223277486374420500) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 954855489039663144) (lf 7674728331454972461094) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 8264979100320919928860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 98964503035956) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 1130512368456482842) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980976582794) (lf 112159514787912) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 810740298614734888) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 8634031095177303195712) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 7231754255613330292744) (lf 3162391) (lf 3162391))) (node (node (lf 86321931657349) (lf 702645111464624152) (lf 86321931657349) (lf 86321931657349)) (node (lf 12752142486) (lf 8855491090059883266088) (lf 12752142486) (lf 12752142486)) (node (lf 9224371956933029675162) (lf 1035940071327170636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178821) (lf 6272559594774731063308) (lf 3178821) (lf 3178821))) (node (node (lf 1946378261) (lf 918817893578801176) (lf 1946378261) (lf 1946378261)) (node (lf 46734143692867) (lf 1008900881242652716) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911075) (lf 8855491124144743727206) (lf 16040911075) (lf 16040911075)) (node (lf 3449251) (lf 6493992586751244533782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000375941) (lf 1080956278874701864) (lf 7305793455477668479024) (lf 10000375941)) (node (lf 161630893957154) (lf 8265060165114212745244) (lf 161630893957154) (lf 161630893957154)) (node (lf 5436465223) (lf 981886979388538938) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 1080976069815566412) (lf 1695903) (lf 1695903)) (node (lf 95119165653132) (lf 8265006128515753967656) (lf 95119165653132) (lf 95119165653132)) (node (lf 186922681532436) (lf 8634085138372831739968) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211553) (lf 7305586267904576503816) (lf 3211553) (lf 3211553))) (node (node (lf 1252047977422454807) (lf 8855193843688383250456) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1414164371814629402) (lf 837764093523214380) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034775) (lf 8855473099850629562452) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211601) (lf 6125012663782550487052) (lf 3211601) (lf 3211601))) (node (node (lf 516127) (lf 981868290106933272) (lf 516127) (lf 516127)) (node (lf 56630687899719) (lf 7822284277342989189172) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 1130517864806744072) (lf 1925227) (lf 1925227)) (node (lf 774702707851493400) (lf 7674755344256643710998) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 9740205152083120300036) (lf 98965106786356) (lf 8191291226307494019142) (lf 9740205152083120300036)) (node (lf 26940786647049) (lf 8855446047466539712540) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 8634058113476532584506) (lf 14966972615) (lf 14966972615)) (node (lf 3187075) (lf 1130507971886301232) (lf 3187075) (lf 3187075))) (node (node (lf 11879456905) (lf 117656804900950) (lf 11879456905) (lf 11879456905)) (node (lf 106114751733905) (lf 7822338313941447966760) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104422856248573974) (lf 116554944118856) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3506473) (lf 7305658325498614562824) (lf 3506473) (lf 3506473))) (node (node (lf 1677910025) (lf 7822230218754297856024) (lf 1677910025) (lf 1677910025)) (node (lf 1432213955031851038) (lf 8486367059599694495788) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1008928926708973726) (lf 1035945570495938646) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3440987) (lf 7453376395475658784780) (lf 3440987) (lf 3440987))) (node (node (lf 6509797401) (lf 7822176177757792567324) (lf 6509797401) (lf 6509797401)) (node (lf 44535120453641) (lf 1080962874132201524) (lf 44535120453641) (lf 44535120453641)) (node (lf 876645) (lf 1130534357749841932) (lf 876645) (lf 876645)) (node (lf 1035911484024225803) (lf 6494001601647080685604) (lf 1035911484024225803) (lf 1035911484024225803))))) (node (node (node (node (lf 1204357) (lf 774711503944515624) (lf 8191246171619522560036) (lf 1204357)) (node (lf 12013887651) (lf 774704906270769180) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 981883681524891700) (lf 129207314784459) (lf 129207314784459)) (node (lf 13503584177088541540430) (lf 1130511268676403222) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 81000834017446539126980612) (lf 105557948629003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994736881380184383498) (lf 8264916056523206393896) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 132506252353741) (lf 105559827742784) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260685) (lf 1130534361642156102) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122323) (lf 9060728932) (lf 46732801122323) (lf 46732801122323)) (node (lf 3557072917) (lf 981877084455125032) (lf 3557072917) (lf 3557072917)) (node (lf 123159665344664) (lf 8456536136) (lf 123159665344664) (lf 123159665344664)) (node (lf 3227961) (lf 7453376393276635529224) (lf 3227961) (lf 3227961))) (node (node (lf 85232590957989897477251082) (lf 8486367048604578218008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033746499) (lf 954857687458938924) (lf 5033746499) (lf 5033746499)) (node (lf 15772442787) (lf 1053965465221365856) (lf 15772442787) (lf 15772442787)) (node (lf 3244399) (lf 6494019607249497178132) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1409359877) (lf 981877087072370728) (lf 7674755353052736733222) (lf 1409359877)) (node (lf 99517413499043) (lf 864776895194464284) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793849541) (lf 8855491096656953032756) (lf 121509793849541) (lf 121509793849541)) (node (lf 16174948529) (lf 1130534358689366042) (lf 16174948529) (lf 16174948529))) (node (node (lf 647185) (lf 9060515912) (lf 647185) (lf 647185)) (node (lf 3020251149) (lf 810740300359565352) (lf 3020251149) (lf 3020251149)) (node (lf 14295916691) (lf 8265105220901695832128) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 5534689829625983565832) (lf 3293463) (lf 3293463))) (node (node (lf 99516339626117) (lf 6641584554839210524696) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362510377) (lf 810742495758942252) (lf 4362510377) (lf 4362510377)) (node (lf 15101305051) (lf 8855473095452583051340) (lf 15101305051) (lf 15101305051)) (node (lf 3260743) (lf 7305577262904345001996) (lf 3260743) (lf 3260743))) (node (node (lf 1279038238836817932) (lf 954846690597830680) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55531042054213) (lf 1035922479141126188) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911015) (lf 1130480481410842632) (lf 16040911015) (lf 16040911015)) (node (lf 3359103) (lf 7453232285785140805654) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221666949) (lf 810742499986800684) (lf 7674737344151785357360) (lf 13221666949)) (node (lf 11342766243) (lf 8043735265026314502172) (lf 11342766243) (lf 11342766243)) (node (lf 6375989323) (lf 102263037689914) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 1130514568285077542) (lf 7986798679) (lf 7986798679))) (node (node (lf 139277) (lf 116557293060180) (lf 139277) (lf 139277)) (node (lf 62125695672361) (lf 8855301938875533361192) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832803989) (lf 1080969471202197568) (lf 14832803989) (lf 14832803989)) (node (lf 3178789) (lf 7453178234893030866952) (lf 3178789) (lf 3178789))) (node (node (lf 118208171548823) (lf 774702703623634968) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015911276699) (lf 8264979109117012951084) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 1080980467258097748) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391829) (lf 7453178237092054122508) (lf 3391829) (lf 3391829))) (node (node (lf 6375596059) (lf 1008889887871205400) (lf 6375596059) (lf 6375596059)) (node (lf 12027736546106405347394) (lf 864790091213045812) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 61030076604459) (lf 1130485979237498892) (lf 61030076604459) (lf 61030076604459)) (node (lf 864774695634010123) (lf 6272631660065350516762) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 684626317392527492) (lf 1008905281637974068) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318121824421) (lf 1080949679992897564) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 8855446063959214129210) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 1130517867491098672) (lf 3252619) (lf 3252619))) (node (node (lf 1204243) (lf 1080983766665396314) (lf 1204243) (lf 1204243)) (node (lf 1080961228892078224) (lf 7896161319033439420456) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14967038151) (lf 1008923970718318664) (lf 14967038151) (lf 14967038151)) (node (lf 3260715) (lf 6494019600652427411464) (lf 3260715) (lf 3260715))) (node (node (lf 204809) (lf 810731502521712664) (lf 204809) (lf 204809)) (node (lf 12953575583) (lf 918828887084433452) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1008926170010091610) (lf 1843297) (lf 1843297)) (node (lf 3375457) (lf 8781650055176219508748) (lf 3375457) (lf 3375457))) (node (node (lf 10625612833327407104016) (lf 756690506016423964) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 1477224663142137864) (lf 8633995059783214399540) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 925773) (lf 1130494775867523092) (lf 925773) (lf 925773)) (node (lf 1080947482513244184) (lf 8191102056431446442020) (lf 1080947482513244184) (lf 1080947482513244184)))))) (node (node (node (node (node (lf 286725) (lf 810733704162213916) (lf 7231916400593078714404) (lf 286725)) (node (lf 2617548835) (lf 6862963500321660567580) (lf 2617548835) (lf 2617548835)) (node (lf 58829979639883) (lf 954862083760619572) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1130512368053829652) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 98965107228724) (lf 221195) (lf 221195)) (node (lf 11342766217) (lf 8855491083462813499420) (lf 11342766217) (lf 11342766217)) (node (lf 53331750395977) (lf 102263037919290) (lf 53331750395977) (lf 53331750395977)) (node (lf 3449251) (lf 1130514569895690302) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 1035951068658057312) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 8634031081983163662376) (lf 3959840787) (lf 3959840787)) (node (lf 118211661586583) (lf 117656200593480) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211569) (lf 7305703361494888349704) (lf 3211569) (lf 3211569))) (node (node (lf 84122707067016) (lf 7084387477402337886232) (lf 84122707067016) (lf 84122707067016)) (node (lf 532543) (lf 7822338316140471222316) (lf 532543) (lf 532543)) (node (lf 123709958095056) (lf 1035947767908565082) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539297) (lf 7231817312605183361044) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1335431) (lf 837761898996252712) (lf 8781650068370359042084) (lf 1335431)) (node (lf 29140078370853) (lf 8043591149838238384156) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456714) (lf 8486511179185817124916) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913796814) (lf 1130534358420930582) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 112711552868493) (lf 105559827677195) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944578930204834) (lf 774711503340535848) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1008921229322190992) (lf 918839883811356736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260687) (lf 1130534362313244752) (lf 3260687) (lf 3260687))) (node (node (lf 46732801122309) (lf 1080992562758418538) (lf 46732801122309) (lf 46732801122309)) (node (lf 99517749035156) (lf 8634085125178692206632) (lf 99517749035156) (lf 99517749035156)) (node (lf 1558297154224209946) (lf 954875277900152908) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162431) (lf 8781559980984648679432) (lf 3162431) (lf 3162431))) (node (node (lf 120409073868947) (lf 954846689523990552) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624729795) (lf 8855401020266358947884) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 1080987064327864416) (lf 56631493189671) (lf 56631493189671)) (node (lf 3482023) (lf 7453367392674450538516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 92368305684520) (lf 7453340383171314171946) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 864776897073512476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 990906280989769924) (lf 7896071256936496496698) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 679987) (lf 1130511269615927332) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 128652189450312) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8633913988392851816488) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 8265123235300205346880) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 7305577260705321746440) (lf 3277083) (lf 3277083))) (node (node (lf 7822230220957885309074) (lf 7822176175558769311768) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 171528109326376) (lf 8264952087519248678956) (lf 171528109326376) (lf 171528109326376)) (node (lf 15101305037) (lf 8855419056655101018196) (lf 15101305037) (lf 15101305037)) (node (lf 3457353) (lf 6051207673089068548108) (lf 3457353) (lf 3457353))) (node (node (lf 120956816408724) (lf 963853889852588056) (lf 120956816408724) (lf 120956816408724)) (node (lf 116561924366530) (lf 8855473077860397006892) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143297191) (lf 1130494775062216712) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506559) (lf 7453340372176197894166) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1630343) (lf 963864887317676076) (lf 7453376422963449479230) (lf 1630343)) (node (lf 26940786663461) (lf 8855401011470265925660) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8855392020763685584954) (lf 14027448523) (lf 14027448523)) (node (lf 2048220) (lf 1130507971483648042) (lf 2048220) (lf 2048220))) (node (node (lf 5435957257) (lf 981902375571374166) (lf 5435957257) (lf 5435957257)) (node (lf 11216124835161333628944) (lf 981877083783888936) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 52232641470535) (lf 8855491103254022799424) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162407) (lf 7305649318299359805448) (lf 3162407) (lf 3162407))) (node (node (lf 7895918115861830975622) (lf 8486276976612030644248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126002723126591642) (lf 837764097147093036) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105785658228184424664121374) (lf 1008923970986836054) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359063) (lf 7453232280287582666764) (lf 3359063) (lf 3359063))) (node (node (lf 12819095707) (lf 8855473066865280729112) (lf 12819095707) (lf 12819095707)) (node (lf 963883583311200390) (lf 918833285130944564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 129207851638955) (lf 1130500272888872972) (lf 129207851638955) (lf 129207851638955)) (node (lf 954846693215076376) (lf 7453250302382673575962) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 548875) (lf 954848892238331932) (lf 7453340379872779288612) (lf 548875)) (node (lf 11208532131) (lf 7895981168451274506268) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 8043744285419708792884) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826572574823) (lf 1130534358286712852) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269899) (lf 1035930175722176523) (lf 1269899) (lf 1269899)) (node (lf 11879653513) (lf 6862963506918730334248) (lf 11879653513) (lf 11879653513)) (node (lf 53331750363153) (lf 8855491099955487916090) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227913) (lf 1130512371275055172) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 126452897726564) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 8265105207707556298792) (lf 12148170899) (lf 12148170899)) (node (lf 1761493) (lf 123152013983816) (lf 1761493) (lf 1761493)) (node (lf 3326257) (lf 8781442887394336833544) (lf 3326257) (lf 3326257))) (node (node (lf 50029725442067) (lf 864774696171208728) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953567408) (lf 8855355984270085161004) (lf 12953567408) (lf 12953567408)) (node (lf 6913024067) (lf 8634112174264247173210) (lf 6913024067) (lf 6913024067)) (node (lf 3506533) (lf 6493992585651732906004) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 92368037019688) (lf 7453340380972290916390) (lf 1597579)) (node (lf 55528894341157) (lf 837755297430192156) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 1035926877187637300) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 1130500273828397082) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 1080969472745799744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053944578863022218) (lf 7896017203845363302440) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1080987069898653840) (lf 8265096213702441074752) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178773) (lf 6051162634893771505672) (lf 3178773) (lf 3178773))) (node (node (lf 99516071190675) (lf 6641530511643681980440) (lf 99516071190675) (lf 99516071190675)) (node (lf 12013854871) (lf 1080956277062664232) (lf 12013854871) (lf 12013854871)) (node (lf 122610245001371) (lf 981896875664425036) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309887) (lf 5682263784414951669772) (lf 3309887) (lf 3309887))) (node (node (lf 8043618171440365453450) (lf 1080947480969412632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235375299) (lf 8486484153190006341676) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 1080992560946430052) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506547) (lf 7453178242589612261398) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000343173) (lf 1053934681110429736) (lf 8191264189316566958122) (lf 10000343173)) (node (lf 810742502000967812) (lf 864776898818342940) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 990906280989720716) (lf 8633941019886220738618) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056371) (lf 1130525563267301412) (lf 2056371) (lf 2056371))) (node (node (lf 1695883) (lf 1008918476045942860) (lf 1695883) (lf 1695883)) (node (lf 792728653582860428) (lf 7822284270745919422504) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 186922681647172) (lf 981890280339488832) (lf 186922681647172) (lf 186922681647172)) (node (lf 3490077) (lf 5682272789415183171592) (lf 3490077) (lf 3490077))) (node (node (lf 1237015) (lf 756688306993168408) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 8855247897879028072492) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832738461) (lf 1080980466318475348) (lf 14832738461) (lf 14832738461)) (node (lf 3293515) (lf 7453160222693544607756) (lf 3293515) (lf 3293515))) (node (node (lf 1302559) (lf 981868288362102808) (lf 1302559) (lf 1302559)) (node (lf 116561924366468) (lf 8855274923874838855732) (lf 116561924366468) (lf 116561924366468)) (node (lf 1892521) (lf 1130511267736879112) (lf 1892521) (lf 1892521)) (node (lf 756688309341978648) (lf 7453376400973216923670) (lf 756688309341978648) (lf 756688309341978648)))) (node (node (node (lf 40134926082057) (lf 1035922481355735084) (lf 8191246189211708604484) (lf 40134926082057)) (node (lf 26940786663433) (lf 981870489130188828) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893198023) (lf 963872583295090746) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563509310) (lf 1130517867088445482) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 9731940489) (lf 117657073123414) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1053934678895558696) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104422856248672326) (lf 112156897542216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3309863) (lf 8781388844198808289288) (lf 3309863) (lf 3309863))) (node (node (lf 1677910037) (lf 7084360455804573614104) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705567) (lf 7896071249239915102252) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099727) (lf 1080981565830103126) (lf 122610245099727) (lf 122610245099727)) (node (lf 3490135) (lf 7674638245168773726220) (lf 3490135) (lf 3490135))) (node (node (lf 14966841503) (lf 6346436651858344083484) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489704943750) (lf 1008905279020531764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126029114627145898) (lf 1130514566540247052) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 83571944226840) (lf 7674755346455666966554) (lf 83571944226840) (lf 83571944226840))))) (node (node (node (node (lf 9518817198302440800260) (lf 1053928084040663068) (lf 7674728330355460833316) (lf 9518817198302440800260)) (node (lf 11476983971) (lf 8486276978811053899804) (lf 11476983971) (lf 11476983971)) (node (lf 129206509478091) (lf 8855401024664405458996) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826438291535) (lf 1130496975025029142) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 42334217805837) (lf 102263642112058) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831861283) (lf 7822194198753371848744) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901350691461298454544) (lf 954868679756546112) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3178765) (lf 1130514570432561222) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 131950455947364) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8855401018067335692328) (lf 1482805) (lf 1482805)) (node (lf 1843413) (lf 126450683117640) (lf 1843413) (lf 1843413)) (node (lf 3522869) (lf 7674728314962298044424) (lf 3522869) (lf 3522869))) (node (node (lf 50031738707987) (lf 8043645190834743672856) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 8486457131592242069548) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1053962168028708954) (lf 15504007363) (lf 15504007363)) (node (lf 3457383) (lf 7674584206371291693076) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 954855489308098600) (lf 7453376409769309945894) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 8633913981795782049820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 8634112153373526245428) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194321) (lf 1130514567479771162) (lf 16175194321) (lf 16175194321))) (node (node (lf 7527046286980775231620) (lf 116557292929096) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703019) (lf 8486313014205142695976) (lf 3288703019) (lf 3288703019)) (node (lf 6107619411) (lf 8855392024062220468288) (lf 6107619411) (lf 6107619411)) (node (lf 3211543) (lf 7305541231908302716936) (lf 3211543) (lf 3211543))) (node (node (lf 99516339658901) (lf 8633778871607937433624) (lf 99516339658901) (lf 99516339658901)) (node (lf 11946737814) (lf 1053934680238014504) (lf 11946737814) (lf 11946737814)) (node (lf 9224371956933029609626) (lf 1053954470105088076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162439) (lf 6493920523659648335884) (lf 3162439) (lf 3162439))) (node (node (lf 1946378253) (lf 8633995044390051610648) (lf 1946378253) (lf 1946378253)) (node (lf 55531042021443) (lf 8634085127377715462188) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007367) (lf 1053968765098475622) (lf 15504007367) (lf 15504007367)) (node (lf 3187075) (lf 7231862349700968775702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 92368037462056) (lf 7453367408067613327408) (lf 11074117765)) (node (lf 1324114368224616482) (lf 918820092602056732) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 6376005711) (lf 1008908577555415098) (lf 6376005711) (lf 6376005711)) (node (lf 137454121795762) (lf 1130507971215212582) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 927828394321723526) (lf 112159246762060) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 96768634421388) (lf 864783494143279144) (lf 96768634421388) (lf 96768634421388)) (node (lf 14832804051) (lf 8855446067257749012544) (lf 14832804051) (lf 14832804051)) (node (lf 3244321) (lf 7453160220494521352200) (lf 3244321) (lf 3244321))) (node (node (lf 1252047977422446610) (lf 756688308737998872) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1414164371814563866) (lf 7822257251347178405932) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034767) (lf 1035944470984310868) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244369) (lf 6272586616372495335436) (lf 3244369) (lf 3244369))) (node (node (lf 778271) (lf 1008889886126374936) (lf 778271) (lf 778271)) (node (lf 56630687883331) (lf 7896071253637961613364) (lf 56630687883331) (lf 56630687883331)) (node (lf 7449960523) (lf 1130525561388253192) (lf 7449960523) (lf 7449960523)) (node (lf 810731504870522904) (lf 8191264178321450680342) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 9740205152083657170948) (lf 954862086109429812) (lf 8781650092559614853200) (lf 9740205152083657170948)) (node (lf 2751766537) (lf 1008892086894460956) (lf 2751766537) (lf 2751766537)) (node (lf 16040714439) (lf 8855419042361449857082) (lf 16040714439) (lf 16040714439)) (node (lf 3195139) (lf 1130511270421233712) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 1008926172627337306) (lf 14026940553) (lf 14026940553)) (node (lf 132504104607913) (lf 7896125290236420390952) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038163) (lf 1053958868151468104) (lf 14967038163) (lf 14967038163)) (node (lf 3162411) (lf 7453232278088559411208) (lf 3162411) (lf 3162411))) (node (node (lf 1677893641) (lf 7896017195049270280216) (lf 1677893641) (lf 1677893641)) (node (lf 1432213954964701214) (lf 8633941012189639344172) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1008928926708908190) (lf 8855491115348650704982) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490139) (lf 7674737324360576057356) (lf 3490139) (lf 3490139))) (node (node (lf 6509797393) (lf 7895963154052764991516) (lf 6509797393) (lf 6509797393)) (node (lf 44535120437257) (lf 7822338320538517733428) (lf 44535120437257) (lf 44535120437257)) (node (lf 876621) (lf 1130485979774369812) (lf 876621) (lf 876621)) (node (lf 1053925884748972056) (lf 7231871364596804927524) (lf 1053925884748972056) (lf 1053925884748972056))))) (node (node (node (node (lf 1335429) (lf 774711497837576203) (lf 7674755351953225105444) (lf 1335429)) (node (lf 15235113123) (lf 7084360458003596869660) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 8634058110177997701172) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503584176538450182222) (lf 1130512368188047382) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 81000834017453136398098442) (lf 954868683179196480) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10994736881380117200906) (lf 774711501595705384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709085556881) (lf 1053947873035092032) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 1130517869235929162) (lf 3293453) (lf 3293453))) (node (node (lf 29139004497941) (lf 9329164388) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 8634058103580927934504) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1080990361923141704) (lf 1794139) (lf 1794139)) (node (lf 3277113) (lf 8191246156226359771144) (lf 3277113) (lf 3277113))) (node (node (lf 85232590957989897410068490) (lf 8633941001194523066392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 8043744281021662281772) (lf 13356277955) (lf 13356277955)) (node (lf 1053968771877191842) (lf 1080987063388242016) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3260783) (lf 7453250299084138692628) (lf 3260783) (lf 3260783)))) (node (node (node (lf 2483101701) (lf 1008898684568207400) (lf 8191264187117543702566) (lf 2483101701)) (node (lf 99517413531813) (lf 7822284264148849655836) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713566560397) (lf 1053941277307781172) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124760752) (lf 1130494776941264932) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 253963) (lf 6711476235) (lf 253963) (lf 253963)) (node (lf 26941055082509) (lf 7084387486198430908456) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 963875880085143616) (lf 14698602707) (lf 14698602707)) (node (lf 3326231) (lf 5682263782215928414216) (lf 3326231) (lf 3326231))) (node (node (lf 117110136348821) (lf 6862945483724127797272) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362510361) (lf 7527082324569524437036) (lf 4362510361) (lf 4362510361)) (node (lf 14832853205) (lf 8855491109851092566092) (lf 14832853205) (lf 14832853205)) (node (lf 3293511) (lf 7453151215494289850380) (lf 3293511) (lf 3293511))) (node (node (lf 86322065875085) (lf 8634031073187070640152) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 1053936877919043628) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 1130484879457419272) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 8191102048734865047574) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 810742500255236140) (lf 7674755358550294872112) (lf 13221798021)) (node (lf 15503532199) (lf 954848889621086236) (lf 15503532199) (lf 15503532199)) (node (lf 7449731147) (lf 8265060181606887161914) (lf 7449731147) (lf 7449731147)) (node (lf 2056427) (lf 1130517866820010022) (lf 2056427) (lf 2056427))) (node (node (lf 3288473613) (lf 116557561495636) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 864783495888109608) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295802005) (lf 105561572802624) (lf 14295802005) (lf 14295802005)) (node (lf 3195173) (lf 6125057697579801018376) (lf 3195173) (lf 3195173))) (node (node (lf 14429659287) (lf 7527046284777389129752) (lf 14429659287) (lf 14429659287)) (node (lf 105015911211163) (lf 837764095402262572) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690001951) (lf 981902373222563926) (lf 53332690001951) (lf 53332690001951)) (node (lf 3424597) (lf 6125057699778824273932) (lf 3424597) (lf 3424597))) (node (node (lf 4228112407) (lf 1035911484024848408) (lf 4228112407) (lf 4228112407)) (node (lf 12027736550504451858498) (lf 8486367063997741006900) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 58830516477995) (lf 1130488178260787212) (lf 58830516477995) (lf 58830516477995)) (node (lf 83571943997464) (lf 6493992588950267789338) (lf 83571943997464) (lf 83571943997464)))) (node (node (node (lf 756683911430455428) (lf 98965107015732) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919941079177) (lf 85770363502620) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523156041) (lf 1008908579568877626) (lf 44535523156041) (lf 44535523156041)) (node (lf 3285391) (lf 1130525564072607792) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 119855828156506) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564863632) (lf 8043735271623384268840) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967038103) (lf 117654455763016) (lf 14967038103) (lf 14967038103)) (node (lf 3309867) (lf 7231889363602151653384) (lf 3309867) (lf 3309867))) (node (node (lf 84122774184073) (lf 8486313005409049673752) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 954857684640268332) (lf 12819325087) (lf 12819325087)) (node (lf 6510338129) (lf 8486511200076538052698) (lf 6510338129) (lf 6510338129)) (node (lf 3408225) (lf 7305586274501646270484) (lf 3408225) (lf 3408225))) (node (node (lf 10625756948515482959888) (lf 8633832917002489233436) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 1663051) (lf 8855355988668131672116) (lf 1663051) (lf 1663051)) (node (lf 925741) (lf 1130496974890811412) (lf 925741) (lf 925741)) (node (lf 83571944439832) (lf 7231889378995314442276) (lf 83571944439832) (lf 83571944439832)))))) (node (node (node (node (node (lf 548869) (lf 837755301926486044) (lf 7453277329477995986980) (lf 548869)) (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 58829979607107) (lf 8634031088580233429044) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929895) (lf 1130514567077117972) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 864793392365174842) (lf 352267) (lf 352267)) (node (lf 97318121808009) (lf 1053928083168247836) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843418185) (lf 8634112156672061128762) (lf 62127843418185) (lf 62127843418185)) (node (lf 3383707) (lf 1130517868430622782) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 1035951066443415563) (lf 10403094675) (lf 10403094675)) (node (lf 1482931) (lf 8855392010868080934952) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 1008926169741606984) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244337) (lf 7453277314084833198088) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 837753098406936600) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 8265060173910305767468) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1053962166686482522) (lf 1859683) (lf 1859683)) (node (lf 3309923) (lf 7305604288900155785236) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597575) (lf 864783496492089384) (lf 7453250308979743342630) (lf 1597575)) (node (lf 55528357437477) (lf 810733701544968220) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058123378647646346) (lf 8634085131775761973300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957436268750) (lf 1130493676758532122) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 95118293049477) (lf 105562445217856) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053936882281627786) (lf 7084360464600666636328) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1080978823360118928) (lf 8855355995265201438784) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3293455) (lf 1130534363252768862) (lf 3293455) (lf 3293455))) (node (node (lf 83417800140907063963435012) (lf 131950456062064) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148048020) (lf 8855446054063609479208) (lf 12148048020) (lf 12148048020)) (node (lf 1558295504352788506) (lf 8855392030659290234956) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211583) (lf 8191291192222633558024) (lf 3211583) (lf 3211583))) (node (node (lf 6862900449933387776138) (lf 1008889885857742872) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161600707) (lf 963864886713696300) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 1053968763756265572) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359091) (lf 7674728321559367811092) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483200005) (lf 1035920282332479528) (lf 7453367404769078444074) (lf 2483200005)) (node (lf 810742502202319010) (lf 8486367050803601473564) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 936861435992506508) (lf 8043645209526441345082) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1666396739890462770) (lf 1130512369127571492) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302673) (lf 131950455947336) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 837761898123837480) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043744303020015894674) (lf 981890278594658368) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3293467) (lf 7453151213295266594824) (lf 3293467) (lf 3293467))) (node (node (lf 7822230218758660702340) (lf 7895963151853741735960) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 171528109326360) (lf 810742497637990444) (lf 171528109326360) (lf 171528109326360)) (node (lf 15101304989) (lf 1008922871475208276) (lf 15101304989) (lf 15101304989)) (node (lf 3162443) (lf 6272568601973985820684) (lf 3162443) (lf 3162443))) (node (node (lf 120956816408716) (lf 8855401009271242670104) (lf 120956816408716) (lf 120956816408716)) (node (lf 954875284410613892) (lf 8855491092258906521644) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071983720075411622) (lf 1130496974085505032) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 9060286475) (lf 7305793441184017317910) (lf 9060286475) (lf 9060286475)))) (node (node (node (lf 1122313) (lf 981879285827190828) (lf 7674755366246876266558) (lf 1122313)) (node (lf 2751782949) (lf 8265123215508996046876) (lf 2751782949) (lf 2751782949)) (node (lf 14027448519) (lf 8043744288718243676218) (lf 14027448519) (lf 14027448519)) (node (lf 69826438225983) (lf 1130511270018580522) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 401425) (lf 1008923973335646294) (lf 401425) (lf 401425)) (node (lf 91882494649641645356941328) (lf 1008898681950765096) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 52232641470487) (lf 1053947874377547840) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211559) (lf 7453223270889304653832) (lf 3211559) (lf 3211559))) (node (node (lf 1253401) (lf 8633850929201975492632) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 864785691287486508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025195727) (lf 8855446079352376918102) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408215) (lf 7453250294686092181516) (lf 3408215) (lf 3408215))) (node (node (lf 14966579355) (lf 8855491081263790243864) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 954862082686779444) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1126030764498763978) (lf 1130507969470382092) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 963853892201398296) (lf 7453277323980437848090) (lf 963853892201398296) (lf 963853892201398296))))) (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 8191210142822503530532) (lf 286739)) (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 8265105214304626065460) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574799) (lf 1130488178931875862) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1400971) (lf 1053944576446644282) (lf 1400971) (lf 1400971)) (node (lf 792726454291169416) (lf 7084324435803647606824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 101553310987325458780586000) (lf 1053944575842664506) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3260681) (lf 1130517868833275972) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 126450683117579) (lf 12013723795) (lf 12013723795)) (node (lf 1532083) (lf 963862685945610280) (lf 1532083) (lf 1532083)) (node (lf 1843415) (lf 1053965465221333064) (lf 1843415) (lf 1843415)) (node (lf 3375413) (lf 7453340364479616499720) (lf 3375413) (lf 3375413))) (node (node (lf 50031738724379) (lf 7527136356769936703512) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581246) (lf 7896161321232462676012) (lf 1581246) (lf 1581246)) (node (lf 6913024035) (lf 8855473103149164445786) (lf 6913024035) (lf 6913024035)) (node (lf 3359079) (lf 7231862348601457147924) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 92363808899083) (lf 7305793449980110340134) (lf 1335443)) (node (lf 55528894275589) (lf 7527109337371195686940) (lf 55528894275589) (lf 55528894275589)) (node (lf 5436448843) (lf 1053941275965554740) (lf 5436448843) (lf 5436448843)) (node (lf 7584211025) (lf 1130507970409906202) (lf 7584211025) (lf 7584211025))) (node (node (lf 7526974222789667537028) (lf 1080969471201902603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 8043591156435308150824) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 954868680830386240) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 6272523563778688778248) (lf 3195157) (lf 3195157))) (node (node (lf 99516339626131) (lf 7084252369413516525592) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819161239) (lf 92367433269288) (lf 12819161239) (lf 12819161239)) (node (lf 120410684874907) (lf 1008918473428697164) (lf 120410684874907) (lf 120410684874907)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 7822338305145354944536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 8634058105779951190060) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238163494748198) (lf 128651317035108) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539315) (lf 6125057705276382412822) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074084997) (lf 1080956278606266408) (lf 8191291210914331230250) (lf 11074084997)) (node (lf 810742502202318980) (lf 85768618442780) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1695823) (lf 8855301948771138011194) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 1130534359360454692) (lf 1859795) (lf 1859795))) (node (node (lf 1302663) (lf 112159514984524) (lf 1302663) (lf 1302663)) (node (lf 96768634470564) (lf 7896071247040891846696) (lf 96768634470564) (lf 96768634470564)) (node (lf 186922681647124) (lf 1008911876358930496) (lf 186922681647124) (lf 186922681647124)) (node (lf 3522845) (lf 6051207670890045292552) (lf 3522845) (lf 3522845))) (node (node (lf 1252017190694215698) (lf 8486258962213521129496) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 34638576050203) (lf 810742499382820908) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265136760400524181660) (lf 116556689080404) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3342667) (lf 7674521151578461880332) (lf 3342667) (lf 3342667))) (node (node (lf 253979) (lf 8634058094784834912280) (lf 253979) (lf 253979)) (node (lf 1630279) (lf 864790089333997620) (lf 1630279) (lf 1630279)) (node (lf 1974441) (lf 1130512367248523272) (lf 1974441) (lf 1974441)) (node (lf 756688302966505483) (lf 7674737329858134196246) (lf 756688302966505483) (lf 756688302966505483)))) (node (node (node (lf 9740061028098951421956) (lf 1053936880133685292) (lf 8191291225207982391364) (lf 9740061028098951421956)) (node (lf 2751782921) (lf 1008892085149630492) (lf 2751782921) (lf 2751782921)) (node (lf 14966972619) (lf 8265123232001670463546) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884026638398) (lf 1130525563669954602) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 11879456909) (lf 1035945568885194763) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607917) (lf 1080956277062434856) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248672278) (lf 1080976068271767624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326247) (lf 6494001586253917896712) (lf 3326247) (lf 3326247))) (node (node (lf 1677910025) (lf 810731500642664472) (lf 1677910025) (lf 1677910025)) (node (lf 1432179870104240158) (lf 8265006130714777223212) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1008928926708973774) (lf 117656200708182) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3359067) (lf 7453340366678639755276) (lf 3359067) (lf 3359067))) (node (node (lf 999903581552459926) (lf 6641584557038233780252) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 98962757976116) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444022773874507946) (lf 1130517865075179532) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 83572212662296) (lf 8191264180520473935898) (lf 83572212662296) (lf 83572212662296))))) (node (node (node (node (lf 1106053) (lf 1080949681804935196) (lf 8191237164420267802660) (lf 1106053)) (node (lf 12013854883) (lf 8633850931400998748188) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 963869284760207412) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143666995278) (lf 1130500273559961622) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 80999653353768227677749252) (lf 102263910547514) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520700901422022666) (lf 7895981175048344272936) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085573325) (lf 963875879145504832) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195149) (lf 1130517868967493702) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 131948912345099) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 963862687690440744) (lf 3557187621) (lf 3557187621)) (node (lf 1745049) (lf 128649974808648) (lf 1745049) (lf 1745049)) (node (lf 3178809) (lf 8191237149027105013768) (lf 3178809) (lf 3178809))) (node (node (lf 85231410240267290920763402) (lf 8265006119719660945432) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4765294659) (lf 8634031084182186917932) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 1080983765792981082) (lf 15504007331) (lf 15504007331)) (node (lf 3162479) (lf 8191093040436098662420) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1089541) (lf 963862688294420520) (lf 7674737338654227218470) (lf 1089541)) (node (lf 95119098552483) (lf 8855274910680699322396) (lf 95119098552483) (lf 95119098552483)) (node (lf 114912724082885) (lf 8855473082258443518004) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194289) (lf 1130517866014703642) (lf 16175194289) (lf 16175194289))) (node (node (lf 139275) (lf 117656804573256) (lf 139275) (lf 139275)) (node (lf 24741897609229) (lf 8633886966795087544360) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 954868682575216704) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 7453115184498247565320) (lf 3227927) (lf 3227927))) (node (node (lf 99516071190661) (lf 8855139800492854706200) (lf 99516071190661) (lf 99516071190661)) (node (lf 12752044182) (lf 1080956278002286632) (lf 12752044182) (lf 12752044182)) (node (lf 9224362949183415074970) (lf 1080976068271964236) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211591) (lf 7010429357724455305228) (lf 3211591) (lf 3211591))) (node (node (lf 15944730714125) (lf 8855355973274968883224) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 8855446056262632734764) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007335) (lf 1080990362862747750) (lf 15504007335) (lf 15504007335)) (node (lf 3219847) (lf 7453223278585886048278) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 92367432777739) (lf 7674728336952530599984) (lf 13221601413)) (node (lf 161635054714919) (lf 8486421093999130017820) (lf 161635054714919) (lf 161635054714919)) (node (lf 7449747535) (lf 1053944574500208698) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 1130511269750145062) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 963886877550231636) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8486367057400671240232) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 1035933474257403968) (lf 14295916693) (lf 14295916693)) (node (lf 3277089) (lf 7674521149379438624776) (lf 3277089) (lf 3277089))) (node (node (lf 10268893331) (lf 6641602569237720039448) (lf 10268893331) (lf 10268893331)) (node (lf 1414162721943142426) (lf 7896044227642150830124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701915) (lf 8855491114249139077204) (lf 69825498701915) (lf 69825498701915)) (node (lf 3342673) (lf 7231817308207136849932) (lf 3342673) (lf 3342673))) (node (node (lf 2080595991) (lf 8634085116382599184408) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 8043645206227906461748) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960491) (lf 1130534357481406472) (lf 7449960491) (lf 7449960491)) (node (lf 810731505138958360) (lf 8781559988681230073878) (lf 810731505138958360) (lf 810731505138958360)))) (node (node (node (lf 9740205152083657228297) (lf 954862086377865268) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 3288670217) (lf 1035913683048103964) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 981886981804605498) (lf 16040845519) (lf 16040845519)) (node (lf 3219847) (lf 1130512369932877872) (lf 3219847) (lf 3219847))) (node (node (lf 14027202705) (lf 1035947767908483083) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607889) (lf 918826689671823400) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134471) (lf 1080980466318344264) (lf 14430134471) (lf 14430134471)) (node (lf 3195179) (lf 7674593206973476683784) (lf 3195179) (lf 3195179))) (node (node (lf 204821) (lf 8043591147639215128600) (lf 204821) (lf 204821)) (node (lf 12953575611) (lf 8855301941074556616748) (lf 12953575611) (lf 12953575611)) (node (lf 1008928926440472734) (lf 1053959969005453398) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277151) (lf 7674755338759085572108) (lf 3277151) (lf 3277151))) (node (node (lf 6510092317) (lf 8043537106642709839900) (lf 6510092317) (lf 6510092317)) (node (lf 1477224663142154308) (lf 7896125296833490157620) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 876589) (lf 1130488178797658132) (lf 876589) (lf 876589)) (node (lf 1053925882802143243) (lf 7453232293481722200100) (lf 1053925882802143243) (lf 1053925882802143243))))) (node (node (node (node (lf 1597573) (lf 774711504212951080) (lf 8191264186018032074788) (lf 1597573)) (node (lf 1351717) (lf 810733699665920028) (lf 1351717) (lf 1351717)) (node (lf 8634058124478226456770) (lf 8855419039062914973748) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131407411994831) (lf 1130514567211335702) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112709673787525) (lf 963875882433953856) (lf 112709673787525) (lf 112709673787525)) (node (lf 129205167038635) (lf 8486276985408123666472) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178579089) (lf 1080969471201968192) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162383) (lf 1130525565817438282) (lf 3162383) (lf 3162383))) (node (node (lf 46731190542357) (lf 1080990363466727526) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 8855419032465845207080) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1080992560946430024) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309881) (lf 8781541966586139164680) (lf 3309881) (lf 3309881))) (node (node (lf 120407194837147) (lf 8855301930079440338968) (lf 120407194837147) (lf 120407194837147)) (node (lf 13624713411) (lf 8265105209906579554348) (lf 13624713411) (lf 13624713411)) (node (lf 6778560549) (lf 123153758847072) (lf 6778560549) (lf 6778560549)) (node (lf 3285391) (lf 7453277320681902964756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 1008898684836642856) (lf 8781559997477323096102) (lf 4630585349)) (node (lf 95119098552453) (lf 7896071240443822080028) (lf 95119098552453) (lf 95119098552453)) (node (lf 121510062301381) (lf 1080962875072053300) (lf 121510062301381) (lf 121510062301381)) (node (lf 974947) (lf 1130496975964553252) (lf 974947) (lf 974947))) (node (node (lf 647199) (lf 9328951368) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 837761894499958824) (lf 3288703013) (lf 3288703013)) (node (lf 14430134467) (lf 8486466149786613104704) (lf 14430134467) (lf 14430134467)) (node (lf 3162395) (lf 6051198663690790535176) (lf 3162395) (lf 3162395))) (node (node (lf 117110136283269) (lf 7084306412609045069848) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557105689) (lf 7822230229749414133804) (lf 3557105689) (lf 3557105689)) (node (lf 14832853197) (lf 1080976069211586636) (lf 14832853197) (lf 14832853197)) (node (lf 3342663) (lf 7674512144379207122956) (lf 3342663) (lf 3342663))) (node (node (lf 121506572230805) (lf 8855392002071987912728) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681079912863791333380) (lf 1080958476085919788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 1130485978969063432) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408255) (lf 6494019608349008805910) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 837764098019508268) (lf 8191264192615101841456) (lf 1122439)) (node (lf 15503515811) (lf 8855392004271011168284) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 8486421110491804434490) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 1130525563401519142) (lf 2056411) (lf 2056411))) (node (node (lf 5435957261) (lf 1035944471588290644) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132547092496) (lf 918826688061177896) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 121510330671253) (lf 8634112159970596012096) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227941) (lf 6272631650169745866760) (lf 3227941) (lf 3227941))) (node (node (lf 10671546515) (lf 7822194189957278826520) (lf 10671546515) (lf 10671546515)) (node (lf 1126004372998078634) (lf 8486340038001930223660) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825498701903) (lf 8634058128869695373398) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473749) (lf 7231862344203410636812) (lf 3473749) (lf 3473749))) (node (node (lf 6375596055) (lf 1053925882802765848) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854519879) (lf 8633941016587685855284) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 131407411962059) (lf 1130493675819008012) (lf 131407411962059) (lf 131407411962059)) (node (lf 83572212432920) (lf 7453223280784909303834) (lf 83572212432920) (lf 83572212432920)))) (node (node (node (lf 756688309476966532) (lf 98965375451188) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11342766245) (lf 8634112140179386712092) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 1035930175722520634) (lf 53331750412365) (lf 53331750412365)) (node (lf 3318163) (lf 1130534360165761072) (lf 3318163) (lf 3318163))) (node (node (lf 1812111379) (lf 119856096591962) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564830864) (lf 8265096200508301541416) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14430036119) (lf 1035945568885194824) (lf 14430036119) (lf 14430036119)) (node (lf 3326251) (lf 7453250292487068925960) (lf 3326251) (lf 3326251))) (node (node (lf 10268893333) (lf 8633886957998994522136) (lf 10268893333) (lf 10268893333)) (node (lf 105565935583390) (lf 963864884029227052) (lf 105565935583390) (lf 105565935583390)) (node (lf 193520556818512) (lf 8634085152666482901082) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440993) (lf 8191029990041315360788) (lf 3440993) (lf 3440993))) (node (node (lf 10625756967207314882576) (lf 8855193845887406506012) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 50033081294923) (lf 7896161325630509187124) (lf 50033081294923) (lf 50033081294923)) (node (lf 827469) (lf 1130500273425743892) (lf 827469) (lf 827469)) (node (lf 756690508633669660) (lf 7453250307880231714852) (lf 756690508633669660) (lf 756690508633669660)))))))
set_option maxRecDepth 524288 in
private def p41913 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38ec080822f04460e541a28ea1216f024485b43458cba101c437913684471ad433b86750d6619cc34a8101010e088c01b8015040e393c02c805504fa38346f98dd701b206dc04b422f82e2053a111c3810d661ad433986770e2e19d489d824d068a08bc7278223002944ee1c0864d062a0c841a1827d02e6375a117c24d068a08bc72751379c76198432e8407073610045b08e9b1716063c2398a1721ba0352546c6610cbe193404681af003603ec0838e0d064605b4126814f1c9e1acc18d86730e2e0d0a127ce25103a44cc330865f0c9a1584546851f1c7602340d7824f003600bc07d81071ce238340aa83230d6609343398e4f0db6081c18d804704612eae1298ba38cfe1bb2546c5610aa213cc32f865d0c963a8486685090be62e8a40ec6630cbe197432580c70196034c0f681e903ca3a9c71d85610aae147c88e8ea1219a10942848a0d173e071c21c85849037197c32e864b154a2a6440e881b03da07947538e3b0ac2147c54b8ea1219a142240dc66106fe2a3440e8e250cc2207c40d91330cbe19341c0839302e22eac0d7801b005e041c1248e0d0646393c18d8a8a975706c43318e3b038e0714080805301de053c06a80b105f61acc24c86731d4a1b4407481fa951b207c3308a8d0cbe2a644f681ab1755207632e8aa10cc22a3440f824f1ce20a5440d881d0cbe2a64899866303d244b471d818f13da071c0e28053226e0e4c0f480ef01aa02c417d832f089e12647308ea504a603a489cc6ed018219fc353513783d244d6330837ea25b198432f912c849f198432e82a8848f091c00e824ea2670734330865f039e074471d8e2522630234896512f8416094a896c10d035d44ae16f91298182449e38191258f6a1a7a891c65f0cba03ac16f87030ce61a7c060845108a6445a890c2890725447e71d911d22320214331865f0a3e283c0cc81c7038a1b043628053016219dc33e842b0d421d2c20480c1073203a474984411d4944760d881b3036a38346f9911b80a602b288cc65f0cba117c22d91179d364334750511580be01fa889c4dd028d4446031820d04c1443e330807d018e4436079910b87260dfa884c05100f9441e0289090a20b38ec881c6610cbe440604681ae9757063c71d46858c9a0cd2279c4f30cbe2eac5e08369220219bc3dd87c10d0e1a143ac87690a1e146428a8ba112c62e4c32c84b509de05a426751018cbe2eac5e085610a1e2e82279c65f17562f045d9855709e63a9a87fc6610cba18ac069837ea1fb085c10c8654a1bb153486e471182ba0cd2341c7b90e2113d609a90e089e713d45d081ed06d215443418bc10aee15bc32c80c908de11dc32f866d0f821a143b4879317022f042798bbb0b92173417d839289e719641e990f109e619040a685ab0b5e18441288bbd066a19442f346838d06436a878c65b07a613b2870c3070645436e0f6837ea0f30cec5a344f58d060da45d985510a2614344b18b9321c22eec878907909ea1d6434387bb1782195c33644f58a1a2e4c5c0851312c613d426784d309660edc5d58b890cbe19540f990db142543c6289896310d619343288311060e0a8c5a390fd21e22efc2f885e9177943c68788962a1fb11dc31490f18b9e0cfc54e50e1976613ec2a890fd0ca20ca42e390e10b921eec5df86870ef643c287ecb8109ea07b45d985511782440432a865d0cbe2ef42ba90ff08d211dc752848b21f944065c0851312c60da42c98bbd21fe19bc3dd86870ef615fc0f984851426436c5c450ff8c1243f62e48bbea0f304640908323168d1a0e5d9868306ee2dc40fc851312c51a0e5e0837716e219840f68369176615445d085770ade1964237866d0f761efc34386830eb21dec3b89079172612dc29e8537034607dc50950fb8eba133a87cc309064543de2bf875b0f721df283cc4b1099e13342bf811903ee284c83c81c5030e068c2918baaa0f315042a68bab171210b483c50f58966133a879c53f0cc943c62bf848b170143be24f863ca1db1b2c3aec7b30eb943ae1918059049143a63ac876f8f7a1dba873c4ed21cb1d643b2c7bd0ec9438e17b80d4a1c318142a883690cde2f0286fc02f0062167286ec0a3038d436e3249086895b14fc20d84448947128c06484aca1b312c426650d786ca023c10782a6a1ab141c2808116a1a7017c079828700f1434602f828b00fd433e18f810902814336048846d074a10a2865c6e521931ed438143658cc20d92863c47303d6141c2b847258f6a1c92862c73b21871e7c35c50c187ce16d432a50bf86120c8285ec0cd01a200d2108c2110426195285dc06508da0f9285cc0910cba375485bc46f085142d623b80d4a167151422450b188a2124a857c03107420e8c0a4831f0ca942b60828142a157151422650a988d212aa853c65d0cc2323a852c05f01e60a1c03e50a380be0a2c03e50a187b2123c84fc735213b1ed43a8509b825a08ec01a509988d212ac0638574a12f374428f8dd4a11702441cf908aa12b119c2b9c065073a0f9a2b7c57301a615ba849c4670955424602f80f500f9423e02f846707cd423602f80f500f5422e21b84650841422623383e4a10f15343325085842a0a8a3c4c7b90f11420e2a28664a103194c0f181e5066541fe3de87baa0fb04540d444bb897212ec01a507b8c16030283cc553096a148283bc3d307ed) (ReplayFast.packedGroup 6 0x3832024c207010e110421c8e931d4201241cc80148cfb45bc1978e25226605c48c0814f0d6e19ec351822310ce0b1c73880870cc203a433e838106fe07b47539119018119f68b79133065e38940b89181029e1acc33986d101d2460c71d886722aa4584031917322fa3a4c02b86b90cfa1cec32683210cbe08040fd857b0afa06c40d98ea71c1a13740f685750ade11cc2378149089e138c74d8ea1005e0e6c13085a307c1460e33081e522760dfc0d8838103f5460607d8101175e38ea8bed13f0cba375c1fa8aed0be62ba28b9d16122de018c727886722aa098c13a913f1bad45be8b08e4f1cc2099c89991611c9e3984102886701164554111916f1cfe0b1c738808722e645f412986e90f62447c8bfc6a301aa113c060517d8446219c1638e71010e07b4753911922f703048bcc6a322ef19ec374912ea2e7088c433916f1cfe03840748dd71d4a012c8b981e90d0945d6174807ca2e719841bf82e9212145be8b08e4f1cc20814433808b0446198432e82d7059e0ab40178baf1c7602148b7917181ce2eaa8b7c6610cba219c04582ad004a4554227911901aa07b47534bab975603028b6c26b225d45868b081cd10ce088c1648e71010e0b2c73f81ed1d4e44640f48e2501ce0304351867b0d6e079471d8101045d13ce27986e4a2d7075c0a7516980be01ea8b3c38905bd459616f90cb04a5458e3da86e4a2c3219c11182cb22bf1984885515b80be01e2433c22322b6023c065886705a5456e6f9822322b2036c041915b05a6219c0f681e903ca3a9c7128e3b036a45840b3816f02d2457a8b0d11922664412433c22322b237cc157866106fe0e048b08867036206d489d8e3a90cf036c899808303f61b4436986730cee1acc34b8097000600dc0208039029e38346eb88671c4945860b3817702f6457e7068dd700b2434a8aec7b70d81456e6f9822322b2036c8998083055e198432f865d058a0ab4727801d005e00cc10a80431cc22ebc71d81b5012e1a5433986bf22b60dfc06981ed03d210a47538e251d42040428f8198a2b72ebc727822322b20abc326838105d20c841338df30086036c89980830cc638ec0e381b5012e27bc34b831b0cee3834369814102ce07ea8acc6610cba0b4416a9157811e083c156515584461984063837f05da0e4a850c42b0cbe1974866843d08723a6c7498ea508a60e5c1f791511d4e11bc2ba85790af6138c85051538f6a1cd28a8c45303b6030434f86a30ce619ec3a88739091e154c1ec51438f6e1a82111ca8d1ce2021c8998223018e032c0f681e903ca3a9c7128e3b223205c488e81012286036c07080e91be6375c752804b016210ac21c84411d423a4c28f839903321024362879f0e95450e0439104a27b1b440fe424f810e0e240739148844719841278223227a442a127ca8d1ce2093c1978e61041644cc88f808702ce05dc0bd8e0d1bae0134082816509fa3a9c88c910d228601e4060826317572eac353510d8cc24432111ca8d1ce2093c1978e61041644cc330822301ae0dfc1c0839303f603cc3688dd70ce609bc372825284472a347388223100e44cc88f808722864532403c6630cc21974045808d038e20541498806a29f09ac1c4825303f61b943da86d0a29b19841bf80d50702452e227914983f6451e0609145a24a1b428a1c24f223e198c06d80e11be6375c045804b225a02b48a0c1c502fa01ea127d133223e19843268e2502e20cd41bf83810726093c0a786b30ce61b4489e81fb01ae036c0708df31bae0a0489fc04b00f944f60d8913b1c7644740da80ef1be544ee330865f226b02340d5511da23a06d40458df2a23f193403080630669441608080c10d3e1a8435186730cee19ec36886c10d6e07f40cc855302a12ebe0f2910296b305bc136814f10bb094c42dc6b90f3e1baa40ec14f00de206e35984f38f6a1a2214ac7b70d5d088e40d8381052a088c131913309e62a347388087103a091c727822904ea099c138885b10ba375c7308e7f01e6035417d832f089e18ec7128ea502e203a4060869f0ce61c5c1a3481d8446098c326832106460164124820d103a3982433c17d21a5207619a826b04de375c0be90d31cfd206e89a82959036207489d42238cc2088c40d829506fd206e32f88692266197432580c703da07a40f28ea71c4a38ec080911f1d42433489e42958cbe088c434881b225a38ec5468e710cc22d6432e8baf052a219c8998087220a0cbc7538e612232094c37386e90cee19ec36087490d46030406b80d501b60384074911d1be6375c75281990096119400880b11d4210ac204481b9036193419a8283072544f674d850909d62e7289dc65f0cba192c0f681e903ca3a9c7128e3b0a3e3a84866913b1d35088e5468e71044613cc32e85f3179144ee28484eb174d2a36330865d054b023c1544223854a088c40e8a8d1d4e4416043806110360cbc730820b04a61ba433d86a3072644cc179910501aa113c23480c1226f03a475251058cc6022c0468df3038e38ec0da8800951b021c1118061103a44cc88c832f1cc2082c12986e90cf61a8c06080d701b603a46f98ea5011644b406a8e3b08ca147c750434588721092152c81d2269088e40e866104460dfa127c0fb02024412111c381049e3a9c712881d103644cc27986610cbe1974326833500c6096c1528e71151a)) (q (ReplayFast.packedGroup 6 0xe6c00a524b84ba43fa924c04d2229484e22f845b2425491e07691eaa48b041c5d7511b818e032c88d5243a48637640d98ddca48706e40da8df6a4831974311862b0c5a113c8cc523f83a2387a91ec1d1039e383a91dc1cd039e0744715912d1c2948e635286eb0182185412c5237853248d606091430ded48763da86f4a41348749048de2a467013c86852318cbe1974866920b1c3a00e40b7806ea45f197c32e8e6b219a39a2916c08f0cc219741568203175548ae32f865d084a482c215922980720262913c20b0b4e0962912d12f04ae169c73452238f621ba2910ce151bfa371c90fc16b029d487615e82b31c7d486e36a92198f621a3290bc65f0cba37448668dcea40f09b4903521582de07ea909ce5b219a3962908c0c123420552907c70305c948363de8720a417197c32e8091219a10946f584391d2d466e32e8cdf2336183467351b38dee46cc17052098562377a903c03b00dd481672d85a71d29480e3db8696a403198432f8d9719220a4c0c991ffa2520b823ddc65f0cba38a471a85a7219a38ca343c6870f7619b28fece97239e3a8a8fdc0f123f301540565141a28247aa8fbc0870416476414c86e723eb1edc37b519fa33e1ba28e7c473239d47ce3048d90a3e3073c0da80c1013247be34f87b50d2947b602b80b0a3d7022c02580aca3d3198432e8c8b0c12321a540c6610cbe363c644818f1501450603086632282479e331804b009a0722339c039231e01cc12a8689002619cc39a83da868b11941a251d788ba118474a467fa3ce4764376918f0cfe374439e91d6a3cf198432f865d1c52396c2ed839b190e36341ed819323cb1cfc340c0c10d021aa28c7c6e50dda19cc33f86890e7a463a33dc67b23c71a8c0605189a312198432f918b1c5639a47368dc708c218cc6c78c8903264786060869f0d4619cc33d86890e72463e8c78072a3bf1ec439c51dd85920aa26d9c0870cc2197c32e91dd08ae18cc6d98d8f19120a4c17087030ce61a7c37280c123b2064c71451dd8cbe397474b91d908c21bb433f873d07b60f7c1cd84e31d3a11bc2bc51db84060ab28ecc20b04a9474e8e981e922bd475e1cd83da868b022c32f865d068947560b3807aa3a719dc34251d1873613ac1f051cf8cbe47228e6c02f0559472e330865d04a644bc10182ad1cc547262838578a38f197c32e845d08c2471673c90cd1ced46be2ed839b0a3e103a896c08d225944ce1cd840a940f433474c4677a266456454682230cee281c6f151958d6e053a8b0c0fb02022ebc7154a079cc60374041866107260dfc19781cd03da079470a8e6f232a38aa33bc223226645643318661010e46bc1c9837f065e07340f681e5038e458415991c508c603741598677140e383a8e2ce39140f0e240da8a068cef021c06086a30cf61adc0b8814f0cee040471c46778cbe19740a78153001e04042758677238738cc8668e34a2c3376c6f891611bb9470608091aaa37f038c13b8173237b030434f86a30ce619ec34486b7237701bc8dcc003029d46de02790a2a333466406051b5812e0b7c34b91b38f6e1c128d7c223226646bc6f251b18122119406a51af810e19841c9837f01b60cbc0e681ed03ca385c73e8e2d232b05c423181b5220944ce89982231c8a457c0e681ed03d2079413f9194a35b468406051aba33a03028d4c7b10d6d466e32e8ce919ca18446705195a32a022c33e918b041a01540318261233616f412482af23523a6423091a6a353118c8c591a781ce0e2489551a58cba2b6456e860915b5468e031807ca3431adc8cfc7b10d4546561c9808b0cfa083402a806304c609848cd85bd00fa192c28486610cbe465413b8dc11b9e371c6ea838908c213ac0b88c451972063c127519d8d4a430c0a7519ba31638b470b8e7d020205c4231814f0d6e19ec35180c101c201f46e451998d4e0b8c385c67f0e15465e13b8dc0a32b09dc6df5193a32238e40ef8e0ea323075c0ed8e22a31f001c1ed518d8bb6387a8c5c085010e38aa8c4c0eb01c6374a899c6612266442a8bec343029e1c5c8b9c7b50d6544ce045867d059e018c11180c7039a07b40f481e522e6021c8c4917d04c644fc89951899c8238447138e4d01ce118c6fc8171220937e604581b1036602b40298df8a2fb088c045867d22e6021c0f281e903da073406382cf0cbe19748be8e2d1c2e39f423191871b92012c05880ad036205c488280e91cf610e473c85db0a3e0a1458e5187807a03840b7918580de460e0609125a24a1a228bec223011619f48b98207039a0b3c15880e7072645f28c0c4eb02a945f604391670e0619cc34f86f505320e245bc8613018145ce0f281e903da07347318e2b1c2a39bc04291618202118c073822f81821a8c33d86b7045d45563cf86c48cef021c22e85db05321bdc33b86a101ce0302899c27104ea3722722c661018e442a433ce451b860fc4723467d8cc2197489942238cc219741118867011645848b7867d059e44ce10a82ac8cfb45cc8b7913322c2393c1978e2502e246040a786b30ce61a2433e82811bae00f4848c0e100dd19f611182af10ce458472782c71ce2081c8b79173065e389489981712302053c35986730db6455435a86770cea021c045867d1d4a01248be803d2122375a8bec65f0cba00541ca84271d420e641e48e92a2ab00dc02982310636) (q (ReplayFast.packedGroup 6 0x1de434e5181807200f46ee8e2722fb03bc16582f8a21716f41f547f58fea04640de86630cba442c19d81c522fa0e4c5248517024632ca8bec66302321fd488581c50636389c32f865d0a2614642b78e39224a490c5438a6b0aae29c2892c08b01de0b2c8fc510b8232193419187f50cbe197460e8c3d0a261464609856f0ac238e2340c6810ead26264f4898906d626723fac119221606f4131865d224a0cfc18d87f51c4e48cc6e0826f1c52083413085bd049638cc4d5805d07e238c2892c65d02ee25fa885c64d064543261f990a7818244940384c8186d20e3a5e4c6390c4d2cd6046865f0cc206bc0d58663005e006c08382450596072a58ec5230f7e1dc63dc877090971a9c06043059c5e44b470c41bd8cba19840de8ac5166a0c141b4836b17910c1693a865d037a212c4a883050cc22b143268c810f7e1ee43918771163a046419182c3156d2c7632f865d037a2c7459a90a702ba2c4c25a85610a45212e18292750cba06f4425816702ee05ec853912d1bee3704026910d00f1429e70792451be9321e3b687830f890c1632e81bd060a05c44a8475b8f721d6a182d2750cc20c141c0837f0cbe19740de8b1d166a07940f68c871c710c160e8865d037a05c44a88c810f7e1ee4391865d0cc206f45628353060a0c0c8be4c878aae158459285111625320632e8b350a261464589913316492f261c78ad885870c0c1a941bd85861abc0de4bc388523a125b0c65d0cc20ab2437c2ad1cc91c0637a90c905bd06f61618701037a21bc5e18e2890df38bc437865d0cc219f46408b6117920dac1c68b74990309fc1674bc384a22f0a437c65d011e022c168886e97870b0c448c64d06611d3632e8661225e094c8ed8e2a85871c0416191811c591c060de864d0cba19843a68701112244b40f2837f066a0ba417a825d178e188c9308bc2912306f4380874d0cba224417482f5151a2f1c71582830cba38a48fb85a30c1a188c8b748918e9a1934330837f03d20cd4330837f03da38e40f48e0f039a032c13d8281249619f47138dc10446462c23191868e031d34326865d0cc22f24174837f03d20a0c19a41bd8c9a197433081bd214e1c048858891225a07941bf833505ea09746468c870c464982448c2af151a1c04330865d037a22447158c811c52082c14e9253a2ee1be2640c64d0cba198413d8e27064232045e5510b8e0206f4357865d055e198444982a91c561934936827b06611d36326926a8e031c04357874c990308b4640474d837a1c0432e86611c5e38b4390c38d0e1f0e0c6264701a3a61934330839306fe492c0f48334858719840f2910a837b193433081bd0e421ef4380870f24a6447c3a6912d03ca0cd41bf8393011a197c33081e5035606c412e837f24be491489686630cba09ec14082f505e6072c31180930446499493182c3045a369c3068dac85870c0c70882c3063a370c0e8808702da03848a652658cba17f46dc474d855e2a3471582b90e9944ce32c855b0cd91d361579253151a38ac0de87210f7a1c3c3308e2724f207a41bf832f1c5244bc37687790d221d3489982871b8205ec070926500de0c0c01d831ca2670abc546918b1c56447c8e98e2d0566377404580551c8a02c406a842b089e11c423a8e35226638ca93cc64d24ef09fc19a5253a4a649d63578e2ea4e7193419c52719d0a1174745526f84060aaa0dec1bd24a70da492986af055e197433082a51c55494e1b4925324da193413f8330a4db193471382b11c5a49ae1418330a4a744b41b483548d5f44b41aac64d066506f6326865d06a60d541828303037a30f419183210d5e491489683328d5f19343308e2f0d5e3704932837f03d20cd4925827b0ced1abe326866104fa0a1c92941bd8d5e06f49318dc124d649a46ee82b70566389c1438e2ca4d70abc88686630c9a197493581c5064647ac9218a28a4d749ac0e681e91c1e053c35986b90f6a1e7c38b86eb068644bc1c48e29050238b2935c64d0cba19841bf839305020a1c19a832102fa25fa934c04b01da48c602f91d4837b0abc7178dcb225a38649188de7037a38040b4912d1c3207440de8e01029e1acc35c87b50f3e1ab43759269225e011c72a827d1c8548c615b82b31c860a1c73946afa46238bc8968e1901c205bc357512d83c644b2357d267055e01bc344868b0f6a1edc37286af225e39549348de7056e0acc721827b1ce549a6046865f0cc206f47008127036206ac0d680c7003602b20dec08d0cbe19840de5267811a197c33080390076379c70081bd820e06f40d65231810e1984931926506fe034c0e681e903da383c71c80e102de053c35986b90f6a1e7c34486a50182117c22d8455246238d2932c381072603840bd83430e3e1c743bc879f0d221bac037912f007a38a413d8e26a4c719840f2837f03ca44b4922864d0cba0e4c17a8323066a097461d8623186a49863068222a4bf079433082d72215497632e925b88d618d4313510f8cba46048878aa10be62a7292bce2b0bb638d2887c2d724ae19dc8c0911f04d609c413b8e3d1b8a013c887510d818e443292bc2d70cc2495c8855259a12e370292bc65d01a607a431585bb0d0949560809210a303460416b864d0cc2494e19a81e92215494632e862b0b96189a927c46b01a9460616b91d30726492a8b0ce6f1cd245840ef9180a49b) (ReplayFast.packedGroup 6 0x1a623180e1039a021406086a30f621ba439c86a10f6e1d2437b869f0f6a1a5470981e901a6032c32f86490cba4a4486684250852171c215839525d20e7c23d834525e601a46f581b524554bce0428e571bc200fc0da809880d302142d391d907b601a41f891f11bd14bc62d392aca5d34bbc70986630b0a1974065865f01a607a423181cd010a030435087b70dee1d24352879f0e564a44212842b219a1a7c3da87510d2a19849748667069e0dc46458c7d03ee15f491585a71cb94ba67438e830afa0fcc2475291810a118c9488e5510de3a1428f85db25e54a4632e86610cce0d3c2eb8c8ea51f176c6394e13a5de1a1495b81cd019619743308e0f1c26388c04292e9251e4bc470a82ad0066083c708826925ea389497b913901c603649488e16a5ef034c06785a30b4e0f9c70e52f58d0a4adc70792ef1c46032c069865d0cc24bc470a82ad1c26083c7088269251e4ba404281cd0c56189c2d192f6a27344e412a52f18d0a4bbc711928f1c264ba495b8e0f010a0734069865d25e2389431586270b464bd497bc2550dda1de435380c101c6039470b86391c414bd613692ed1c2d4bc63428e1325de388c94792e9256e383c04281cd25e2387c28f85db01c2030435087b70dee1d24979c2990c061032978d2e901a6032c32f865d219a10a470e8395073e169c70d83f107b61cf43bc86ed04de0952977c64d03da07ac19c52ed81a64bae32e9280a5d3032c32e86610406082c1568e14a5cf05cc40e47b98f72095a972c5db1cc94b8e07180c10d3e1a8c3da87b10e061ba417282550c5a181c2d1919aa5c3034c32e862b0c4e168c31682550f73432c17247a98f721ea432352df82e6460296ec2af052d4b6e31d82fea5b309a496bc03d00dd4b561a7836ea5a7486438352cf820202149648196a59b460c03b486f819619743308203041621ba914c14d256e07bc32f92cd1d0e48a474083f11d0613ec96752cd87e64b34968c4fb1d0548a695b8e2f020202140a681ef02de03840e680d3018e4b440a886b30f6a1a5436892d303fa15ec252842b088248a46f352d3818e032c0d981b51c02379c0298441015d4b4632f84e3259f16042b752cd81a6033c1f983f51d063a04965c39d07c94b2632f86c30d821ec43db86b70da60544963c1fd258b138c2bd856ea58700f413a806ea57b00e495e52c182de0384136881ca57f168c31552bd836a025a95dce7124d6393a342c14d0d094ae623192a5223123a6331865f0cba192c04380830112378c735922f219a0d1427585090b0a39b42be88e8a56f079435752b581a6197422c845d1d323a9c959c5c50c554ac62ed8e9ea427197c32e9212a55f0e1c172486781a6032c033865f0cba392486684291c8e0e541cf84eb10ce0f62956c3f107b54aae2d18260a55315f424a52a787020bfa952c0d325471974950c5bb0c5520768dd87790dda094c0078005103946ee34886bb23754a7e2319118a53b467c12b529b8cce0dca94cc79f0e554a5e165863b05f545162be80c1228a080294ac38125270abc17c5291858e376a947c65f0cba116c22f8e1f219a3872946c10103ae021c1a7819723024a2e8d486c2a287005406091430ce94a263bc86fca2af18dc3114e418cba198472091571cc54a169428e3aa4d7083c935528780c207ac27e8164a50b0d3c738527f83b2021493f52838e5e1cfa163c08b0cba198416382a8a50318dc313527f86de065c39687790d8d49f68f780c0a4f71a84060509d8182125484e869ea4f3073489d923ca4eb398c1a78e72a4db023c33e526b8cba198404782c50555499690d81faa4c70d3c0cb525f81b2497a930c0c705f1497e04b8071232f486434c51818202053a6fbc34f052d35de0438296966b440c08381ca835706ac3fa8067225a19340c2924506651c8e3dc872293d303840e881fb029e273e8d486d493131e7c37d41bda206041c89689e8835726243fa912d011a06f413186630cbe19343308393066649140f2832303562cd40e589cf13d305bc0ba8df4939f03bc32687f5225a0ccc88f8335037a098c5d7802f04c200c400d808d0cbe19840f281ab248a0c8c033865d12fe17242de89ab13be0bec11480ab0792219a4c4c7f5225a193433083330fef07941bf47f5837a1fdc716919713121fd46fb81bd04c649224c4c7f51bee26240c18dc0931306f43fb82771c591fde3fa8df7037a098c3fb805f009a03cc03e47f7837a098c32f865d0c9637044c4838123020dec88f827504de03840bd8e271c52083419782611c1e48f42d185bd0b7638cc71d84610fee273c71c850909d6054c6af86b30f6a1b446bb85570401273e32f89cf09c614440a985750d7211a43cf8e370e760fcc1ef49cf81c2197c2b785790af6160423782011c6e38d436a83f307361ec439c83da8fef197c32e89e90fee273c060869f0d461ed43d886d10d6e08040a9857b0aae492e271856f1c7146061c78989a49646044c481bd0cba0d0464e5181a49606f4131865f0cba19841bf918101c207340f481ed1c1e38e40b780710d121ed4359874702a6053c2758009002238cc8668e3508b6103c2b08d20a49706f4131866100da26241bf80cf018e07a417f82630c9a0cd413a8e27041a18ec1308e370b7a0fcc71949898fea37dc3268e2f131205fc19949898cba19844c451db8dfa)))) (q (q (ReplayFast.packedGroup 6 0x88c7538ea5068a3a2c0f58df3069e38940da92cf82de4b3a974c6a901814b862148e6aa13b15f484e52a582de4ba21aac06906aa4b8473992a50ced4ba62758151218a0f7a970c06906aa4b848e392a51cfd28b60da8a2ca5c70a6c301840aa56719749594407869e0044009819d080e0a72970d2b700d249b48c581cd01821a943cf872b0d461ec435b92b706aa38b403481cd254a39fc9708e7d03d64b7c70b52e1a4da398c96bc34f2247199c1c28370a0f713ac3338c6c9787433474f4a6d856a0a62307c4eb2421182e034926d1cca4adc8c580d30196197c32e803d040e005414c83950bb62f0a1aac38906aa01a4069865d0c4e19dc1c88a6d20f649b495b918b039a197c330860f0c1638ec738928516a2311c62682d104ee44ac89184051d4a0d1475051a582de466e0808ce78f624652305d2b700d249b48c581cd0c15183e95b806924da462c0e68e8b0c17182c13b912a8c171974305860f19cd41ee069865d0c4e01a493682dd05b641ec7458e65234a0ac413f8e42a0f70b6c16e80d30cba189c034926d256e198483d8c4d15b24a1412e919aa0f70b6c16e80d30cba189c034926d0cc241ec6288abd0c1239c4158827f1c9d41ee16d82dd01a6197431392b700d249b48c581cd250a0a4c83d91a50d3e09fc3da8e3f0d1205ec96b4a6d80d2034c32e83550c4e19dc1c8926d256e197c3308a6d071233a46658c4f19ca0a4c7388e2b1cca199c0ca818f1cde07ac95ece15233305bc4f44a6d80d249b4069865d06aa189c33b8391256e07341c4918b0cba19848cc8ce9189e339430992851d150d5695b806924da462c0e680cf0c5a29b488c86770c7a0d5415782cf05a2083413f834504c216f48eb80c123321a8c1c387b11c5e4ae435b92dea3af475c74d84591d410d560bd8354a5733a240f58e1886ab18b4034926d06aa43ae01e827300de1a343d8870705c24abc1588e6486ab01a487581eb06a943ae726827f21d5484e34f80c0a24f0d147424b51870e0d3c5a84a6d80d24ae431692b700d249b48c581cd04ee29b2875c64d041a43ac1235119a54a01a2709c0c123fe1a7c3da8703255e39941588e4294db030434f87b50e061a161c482e480d34adc0e680d30196198c32e866125de384c0f480690c4e18b43428e291caa397c909808501c229b41c88e53070e466415782a90c6a39442c28e5d069e15f46244a6da5da01a2342c65d00d24bbc06586610d0a29b4070912725da39f41c392e10406082c88c512794da01a4977826d25da39f288cc2ad1cdd29b6069865d00d218ac2d192b7039a032c32f8661223229b40709127255a0ab40198203085244e40448e34a55b462c71591c3841644e2893c65f0cba116c22f91c294db038404291190d0a034c32e80690c4e18b40e692ed255a29b40608387224e0b92956c0d30cba18ac065866108b6117c915838725c2080c10582ad245d48ae2dc8e76a233034c32e80690c4e09b497680e10c6a29b422a8e7a94db4adc0349119010a07343408a6ca2334bb47164a6d81a6197403486270c5a18ac97685b90c6a39dc73d857d11630fcc24a486f869e31ba342c0d30cba01a431585a31c2607a49778685039a0c144378e89010a0384536913904da22c2536c65f0cba116c22f8e85219a3a0a458d2ed1ce501a60708e1303d24bbc95b81cd0196197433080691cc238ec7458ea722320214060869f0f6a1a244588e71055a083c727817b25b122c695b8e3b010a073488c80c10d421edc37b86c101a6031c065865f0cba0d3c1058297055e44740cb819b0022000c28f8ea1219a10942148e9b08560e7c8f88e931be60fc41a291511d4901a60708e1303d24bbc95b865f0cba01a472f8e891c7222c4737834f14da11742308a07940e3a7a536c8b11cde082c95b8e39010a073406980cb0cbe197406086a10d461edc3d886f70e720a742ed8e9f219a10a474c8395073e169c9568e9091634adc71c8085039a034c06780cb0cbe197433082ad0066080c10784291c9a3a7c134845d2272168c2d383e71d3101a60708e1303d2073432f846314da0e4403488b1010a030435187b10e7248ac95e8e551cb6394c33392e2a57b4ba495e826d04d23902974c1e90722032c32f865d0cc2080c102886f055a39043338e6b25c70e1c28f8ccca57b118c0e68085175522c670981e90722118c95b81cd019619743308e291c5e38b4715866704da0e1c15688b104064b8a034ce1303d229b41c88463256e073404380691c5238bc716820b04da0e1c9714a6d88c6038495b81cd01a6032c32f865d14da06ac71492bd231638ac92b80c10bb6433421486a30f7638cc1ca839f0f6238c439c92aca57b4adc0e680d3019e032c32e8661055a0b1c935803304063774713808304d244e42d185a707ce38ca536c46301c2073404280c10d461ec439c806924561a943cf87770d3e1ed434486951c2607a495b80cb0cba198497492f50cce29b428f8e6b05520b1c15792bd1bd94bd604280cb0cba198473282a9058e0abc95e8de694db03840e680d3018e15942bd857d14da39b4978c63b095529b695b86630cbe0b1c93581c714da07cc0da92d91bbd4ba6331865f1caa396c72886670a3e0b1c0e38de1036a29b2948c5d5081d48ae06980cb0cbe197433083fd085200cc1ca839f055a399c72892f1245d) (q (ReplayFast.packedGroup 6 0x182c88b911901821a8c3d886b70e721a843db86f70cbe197428f91af219a387c0d981b51c0e37b4892911b055e219a8d7c51f031a063c0e680d30cc6198470e8e95261a06d490585530ac211ec2c28c7ca22f01a41aa8437178649b430592b72316073432f865d03d237a41a780c1222e1a843db86c10dee44640cb800f052e0a7415791af1d323a9c86692b0a35f4adc034926d2316073406086a50f3e1cac21b8355018e147c70d866706e20e0414182f89787034c32f865d235e4a7c74c92b5178546be32e8627256618e474c84551d2d445e0d8806924da10dc30581e91bd20d3c95b918b039a197c32e80c10d421a943db879f0dee1cac88c91171d323a9c705d0cd036606d474f8e0b1be2176c88d82af0535445e6f4834f0a3e448c70dc65f0cba445a6f4c65f0cba3a0c74490cd0a3e3a12305d22f0a3e39ba21bd2b700d249b48c581cd25da10dc6f480c0886f10dc88c806924da197c32e86612586386c639860b03da399474593130bb63a12305c65f258619743308e1b18e631dc8d792ed22320d5495b806924da462c0e681ef0446030430492f118ea182c080863b18a60fcc7104e1ba58646bc21b81cd258e386c0f692cf1c31386e97692b700d249b48c581cd1c360302963c18d0c154b0e96192ed256e01a4936918b039a4b1c06092f1a35e10dc1aa92b700d249b48c581cd01a6031c34f86a10f6a1edc36886c10332040470c81ed1c4605ec0fe857b0afa4bc471052c7a5864bb495b806924da462c0e68195018210dc0e6865f0d3e1a8c3da87b10da21adc70d855103da4ae695c816f258e4c3270dc6a30f621adc0e692df235e4bb403480d3019e032c32f865d1c46147c70f842925ea0e7c70d51af886e4bb488c92b700d249b48c581cd029a07a495c8e651d16030435087b70e924c4c8d78e84a6274adc034926d23164bb40e684370182034c06780cb0cbe1974984c42925ea0e7c74052c38316182e30581ed0c1607a41aa806903624bb495b926d23160734060869f0d461ed43d886890d6e06d4708930d09d637c48928e4d252309d48c34e119bb605ec89292c31c21182e0d8843725da44641aa92b700d249b48c581cd1d1606cc0da80c11c02379c350912522361edc72182af0cea1bdc3054437a5da4adc034926d2316073406084371bd1219e95b806924da462c14b829b040e393c72685db10cd37a6976911900d24adc06980cf0196197c32e930308524bd41cf8e30886f10dc95b806924da462c97681cd22320304352879f0eee1a8c3d886b71bd239c4736929125f239bc953c6670afa15926f4cde9256e01a4936918b25da073406086a50f3e1cac35087b70dee1b041aa80c7069e065c0078297055e4c2a948c437256e01a4936918b25da073406086a30f621adc34f87b50ea2034c065865f0cba39b41f992f91cde147c2be8e6b091e380e21584249bd34adc034926d23164bb40e680c10d421edc37b86c106aa031c06780cb03624a446f492431bf20d3c984819d001e03fc14b8e03055e015c0564df9836637f26f4d291036210dc95b806924da462c97681cd01821a843db86f70d82031c06592a7069e06740da800f1bd20a5c15780ad1bf20fcc6f752a7836210dc95b806924da462c97681cd01821a7c3da87510d120d5406380cb1cda0fcc0da8de3224a014c0578e3f085600f424781f300e14a4621b8663254e16140f5929103664c4c6fa5291886e198c953858503d601a493692b723164bb40e680c10d421edc37b818f06aa1a943cf872b252206d40d89313261d4c5e215848ea6274adc034926d23164bb40e693118182469435152a780d249b495b918b25da073406086a10f6e1bdc0c783550d461ec4352879f0e564a440da818d03621adc32f92a703d615bc271931126254c560b58150a62706cc9868df4a6234adc034926d23160734986930f9c2a376c708911b25bb081c96e530d82de0542953c35522324bb495b806924da462c0e680c10d4a1e7c3958437031e4a440d8836903de06cc0da92a70cc238247068e0b0afa199c63e52a78c9a04140bf8de9064205026f4c06924da4bb41aa92b72316073406380cf00b6014c6f193091bd14a4603481cd018e033c106827b04c20dbc1c085c905fd10de95b806924da462c97681cd2232030435187b10d6e1a843db8749086e4c0c9538e711cd60e6c97c8e6f0a3e4a42953d119086e4c0c1a792b700d249b48c592ed039a0304352879f0e560d5406382830c764a9c1b7530b85064c2a6fcd2b700d249b48c592ed039a0304352879f0e561a843db86c10d3e1ed43448355018e4c2c131827b00e6000c01c803d032e37e46ef530b85f20e041b7530981821a943cf872b0d461ec439c86a10f6e1bdc34f87b50d1200fc1f8839707b601cc2d1826304c2080c14b9307a52a0dba977c01d006e4bba636c64b0aa20f3c284865f0cc231dc636851f260b13ac70f530380d249b495b930183564bfe92b8e3aa5fb37b46f9851f25f7176c20752f9a56e01a49368e2b039a07ac97bd2df1c2910de06980cb0cbe19742128429086e0d1421592ed256e01a4936918b039a033c06092f51c6237a401c91f0a5eb1a8c3d887390d3e1ed43448395006600fc1f8807307b64aae13192aaa5df01cc1318260a5db44641e7806924da4adc0e6846108be114c8eb8e3b1ce2) (ReplayFast.packedGroup 6 0x9c06882ad25c14b0e0ca819300921974330806125864934744837f065e0e0472f826f1c8a11ac313862b0c5a18e42d192c91cf9391613780490cc20dfc32e8ea301ca4ac47228e9ea5633a8c0428451256245ec73752b19d461144042922ca49b0214024865d0cc20d3c737808f0cfa0aa493182ad1cbe3a7c101820f1c9a09a401e924d1d4611ac958524d8cba039422891390182168c350862b0f6e11d433a924d1d314b0e92e92c2a593038c3dc52c38cc201848d292c91bd201241bf851f0326021432e92c3259e3916048847101aa189c17b8e44a59f3a7422a92cea5874b2403091a50a3e064c961860b08aa498c74e52c9a4ba064c28f8061234a117c964865d010a064c28f845f259e024432f8471084a198c214839f089a0e5421580610092035407791271c8a3a1a967ce851d3a03941978e5b256b082c95a52c9a4ba4b0a963c49f01a94b0e03080490cc6197c32e92c3012211c42129263085239941cf844d01aa03bc72252c3810a19743308e6b1d3a023c95cc67d01ca4ade1568e5b04064ad61378baaa34b147c0c9808500921974330834f234a182c047867d05520ab4101820f24c63a5491484672563189c06a8639252303c416a52638cc2023c32e82ad0066197c2388428a453197474a8e9d1cb6392423a80e508aa09a431585a3227146961a7819322a3497422f851f010a198c32f865d0cc244740488471084a10a42158033072a0e7c2268093224e0ab40345127810a03941f99150a23b19743308e6b1d3a0384047867d055a0fcc72d820f1c920304134803d22331a8c83dd21900e5382e32e8627256639dc31c8e969beb3a9c2758e24978737c41a28ea28d87198483d46799be60d1475244379d123a1c6f3851f224d01a67378de31cda147c1a28e6a8093038403492b701a6197c32e8437009238cc86692b326050d561a7819c8093012495b806924da462c0e6865f0cba2f0c0f681eb22320d5433c90cd0d8637d436087b70d424ad40604df58332066c080834f1c311b0e0348437256e49b48c581cd235e37d40604355a2322f0c0f581ed009210dc95b806924da462c0e680d30cbe197470583551c224334931927102020d3c0ce91a50d85384674d91d708ae06d490543558362382c88c8069086e2f0c0f681eb00920d5495b926d23160734063865f0cba030434f86a10f6a1edc34486c10dee1d2488e8e11219a445c080819d069e3a14914816f25f6001c03851179c32387c20392fa9c233a0c1a791169c1744640348437178607ac93691af1c152f0e88c806906aa10dc5e18049256e49b48c581cd0cbe197406086a10f6e1b043a492b103d2088c70881990022040470e8e15219a4a42708d2b700d249b48c581cd01821a843db874900920d5432f865d25724b0c8668e1100220404948d2fb1c3d384696183552572197432f90cd03624adc034926d2316073406086a30f621adc35087b70e921a7c3da868900920d540da8e11261a138c96392fb1bda44949488e48a58f034c067839507c94b0e0d8843706aa4adc034926d2316073470e81b51bd644949488e46a57306c495b806924da462c0e68e15036a378c89292911c7d4ac6352879f0eee1a843db87490dee1b048c581cd01a6031c32f865d2562066c0cc801125720d3c7418e8b219a4bec74252b98d4a1e7c3bb86a10f6e1d24732922f1cde39c42048667085615942bd857d094a39b2958c1cd018e032c32f865d03624ae488e92b11d0643340d981b51d0a38046f385db00a6103421580aea563197c32e8661069e445c63b8c73219a199c958511d9d1644741a782af033a003c14b52b98cbe39947378e710cce15940fb838f199946361a7911b8bb6101c97141ef9c46147c70f4049886e01a40e680d30cbe19740f781ed03d6012488d918d0cf2433495992b5a4e20d3c96792639c4a117470f467983d607b421b92b700d249b48c581cd1c3a19e4080816f259146369368e69256646ba88dc04903de07ac0f68437256e01a4936918b039a034c32f865d01821a843db86c10dee19e486692b31bea446c0cb800f02020a748c68e24a23707bc0248df50d461ec435b869f0f6a1b440f68551039a197c0ca834f257137d635187b10d6e4be233cce1d1cd23a0c0809262809307bc0f58df5223201a49368437235e06340c781b106aa4adc8c581cd01a6031c06781b3036a012422b845d2416387c7038ded1d2a449488d8e49055e00f410382970df21ec433c86b7002a4c341ca84e307c901260da818d031e19743308e1b223a37cc228840507fe0abc1658ea518c20a6c72780490df21ec433c51afa45e11747384df583de4adc034926d2316073406086a10d461edc3d886f70d6e063c0d881eb06aa4adc034926d231607340d981b525be37d46ed9125261d445e0d881b3036a38146f5912522364b747234e0ba56e01a4936918b039a030435187b10d6e4bda0f7c43706aa4adc034926d231607345e1911701821a8c3d886b703de219e96f8e2283df07bc034926d086e4adc88b83551786462c0e6865f0cba147c70590cd10ce387a705c437256e01a4936918b039a3874433c16f220907be95b806924da462c1aa843717860734305911703de446411180c10d421edc37b865f0cba06c40c788671c163a62433c18f03624adc034926d23160d5421b8bc3039a))) (q (ReplayFast.packedGroup 6 0x4b5e6f78de11bd6377c1f985a704d247826dac66700424a7c04281db01821a9c3bc87a10cba197c42f90cd0c92171c3058e510b4e36d495bc5f10c35225e04880850092197c32e86611ce20aa415682af0066083c2138e4f0856428401e809b1be522561c1837090bf4adc010851f1d424a7c0ed80850092217c73592d7112a3a1407080c10d461ec435b86e925c122567358661069e199c44b889501aa03dc97152d780424a7c0ed808525ae4b7607080c0a5af008428f885f1cd64adc0ed86a30f621adc37492d725c23a1296bc6a50f3e1cac75081db069e199c1b8838125ae0e0c73c52d788ce4b5c064863b05060bfa96bcea10c92198496b485f8042147c750929f03b6021496e885f25d94b7607180d91cf20b1c6f652d78b8e481464552b78a3e3a7407280211d424a7c0ed8085256e4bb473580c10d461ec435b86e925ae4bdc96e8e84a5ef3a841a7866725e33a74331866118fb16142be8c7ca5af4b5c72d4b5996b20a5a976c65d0cc2023c33e82ad1cb600940198203041e392413491390b460f9c90252b78a3e3a740728021253e076c0428479079e217c73580c10d461a943d8879f0d6e1ba439592b71bd24b8696b8e5b25bb0cbc96f81eea5af09bc89752b78a3e3a840ed92d690bf0334010851f253e076c042865d0cc219f495b40218092197c32e885f004202448668471084a10a474c842b072a0e7c74883f1249a4ae475152c3a4321be295cc09108e2197c32e8429004e4b0c313524d88a6039432e86270c5618b42d18491213e0642010d25d10be3a8c01081cf0cba18ac2d1885f1d3e4ae492692cf88a20e6c0c8524d8b723a620c8c3f307b5008642f8e9f1d46033406484751d320e6c1f981911cde073c01051eda25e1b948c787b50b461c0c926862280430fcc42f8e9f073611440728021010a197495c83db0b46188c316845101821a7c35087b50f6e1d4437b91eca5733a7c22880e5010a47920c8c6611d460394042865d0cfa0ab472f8203041e3934134803d00e61a243da8671002a064495851ed892210ac201842d08620a6c7488df1055e47b28a8c7390dd20f6c1f88e571cea082c1368254a24f0ad414b5119884a10a42159126a1d744640604c6d8ea2124262ac26d22712d662fb829c90bf197492d885e9117197c32e90ea90bf217c01080490cc6197c32e915118da222c04890cd084a10a40198027003e0e7c06a844d014a03bc928858504924b845ac83f307e23a3a5acc66118b6155c62a488b8cba31b431586270042217c8a8851f03b6021402486630cc23a149678e9d06fe07bc0808b59252216142be888a96b339e42dd8e5b04162d62948d11f21c531b6010885f22a2147c0ed80850cc61984325847508e23a54967850903de31b427585570b0a31a28a8c51f03b6021432f865d22a2189c9488091084a498c214842b1cda48bc893c395224d4a46024865d0cc23a1474e8e6b06fe039422a808f0cfa0aa472d82ef1cf209b49165151810a197433080cd089e11c474e92b91cd5217e32e925b10bd43ae0488429004e4b0a709c65d0cc2023c15680252521217e42f83690092198c32f865d22a20a447098091219a11c421284290c4e18ac2158033004e007c1ca839f0c5a035422680d7014a03bc92885bb04924b747238e1d1cee05bc8754e13a2a2217c28f81db0042021432e81ef1d3a0404072845501821a7c35086a30f6a1edc3d886890ea21b0437b87390dd2065c70986270c5618b42d192c91d2a4acc72d91a584160962709ce9d08aa039406680d1019211d474a83f32452469414b485f8a3e0084024865d0cc20184709846b0c4e18e494892c31cd639e497180d5011637b416882b310bd4b8e73c8e6b06d219840788391258f37b41688b5185662d42961c65f0cba02449638424a5231974330808f05520ab406a820f2521384e030836903b6008404280490cc6197c32e915105224b0c04890cd08e2109421480d50c4e18ac2158033003e0e541cf80d70c5a113405280ef24a216ec12492dd1d2e396473b845504da384a96ec1db010a117c8938e4b1cba39ec1348e12a587147c0ed80850cba3a74072845501821a7c35187b50f621d4439c92c30c4e18ac31685a3259216e474a52c988aa03941f984950aa60f7a961c0850a3e3a7407281db08aa030435187b10e721a843db86f70d821a7c3da87510d12018402480cd019211d474a83f324520a5c8d2819701f6004400192ab87b201c4271816702c948a61018013000a082c1ed80732556396a8d2c1b10cc60abc8d280ad0166015c22251a59d3a11543318661089237b404a8c630aae123a8a8c51f03b602148d2926322a248ba8d2c65d0cc23a747358455011e19f4156911d0406083c91440218326063c0ca92c3234a388c024866100424b24744524d8c5a0b92010c65d0cc20d3c9268e6f004a008415651a5a34a11ac024865f0cba189c96e8091084a10a424f92a5804e03528d2c65d25ba024432f8471084a198c214839f089a0e5400f8027006610ac93190cd234a147c96181950326012431580d50b460294077925104924a9497091271c963a1c8878e7aa5c337a47238e77221f0ac488752a5a45e39b470a845f07e64a9296ed1a50a3e4b0c0ca818f009219840f78e8525930dfc1c09198a34b147c32f865d0cc20d3c8d280250042) (q (ReplayFast.packedGroup 6 0x1ac753865d0cbe07bc8668e9908c239bc21b806903dd0afe32e865f219a3a641f883f31d22422c75141ef81c200840358ea71d3e11740428187057e3a245638e5f065e05ec8c991c103dd2b1e0358a83886e39bc42fc085039e4ad221bc0850cba1984047867d1cbe0ab4101820f1c9a09a412986ed0ef21a9c200c1cf01810afe010806b1d4e117404281d901821a843db86c10dee1d2415f926d231a39ba1b8c29d001e065a15fc02100d63a9c22e808503b2030435087b70dee397c15f8e6f0bb60d3c105829c857f01ac72f80211d4e117404281d901820dc473e826d0c62023c32e866123fe0abc155820f057e39321b8c08f0d421edc33a869f0f6a1a5403580850cba198416382a9055a37c41578203007206369708097080202760c6801480d7038404e802110be2a0c0358e8b01224a7c0ed80850cbe1974060869f0d461a9c3da87b10ef21a543a887390f420dc433b8e731bd2182c7439201086d186615991508c17182c3198ac70c310dc6010929f010a076c04e885f150601ac74580c10d461ec435b87390d3e1ed43a886d1009219ec1b88c5b1d0e0cbc63ec17b2302388262dc0490cf6198c330931918f92b1e048865f0cba0fcc44a8607158d22561f980910cbe19749644371809219ec04281db01821a7c3da86d10cc2063c1b892f91d0d0dc6060869f0f6a1b4432e865f219a012497680c10d3e1ed436887510d461ec439c83710122197c32e83f3112a225c563c4950922154c21583d9072a109a44bc65d0c0e348244ac0c10d3e1ed436887510d461ec439c83710d4e1de43d0889686e3012433d86610aae4c646458e8680d7076c042834f00c60244024837101ae038c06c80e501aa19e423286671cf619841418ac700d6316a1b8c2910cba197c866929f00921984060869f0d461a943da87b10f3e1d4439c872b22462254333837125e64bd41a2908b25ae0b446488b6505ba39d462d83f11ced4bd61c18e7aa5e719743308c8f0cbe4334048929f08f618f464886070c6639dc1f992c983220f7c1ca8553262e109a44ad29f01821a943cf872b0d461ec439c869f0f6a1d4434a865d0cbe433474d8e7f2592182c44a52c98122197c32e86791d4a4806159846522a3380c9705123a53e0304352879f0e56448c024867b253e0304352879f0e561a8c3d887390d3e1ed43a8865d0cbe433474d8ea50c160dd2541c0e1013a00845418e8b0cba197c42f90cd01224a7c0ed808501821a7c35187b50f621a543a886e925ee4c3c98d920125ea0d148458465084a10a4215839522a2169c9795201a53e02140ed8e8b01821a9c3bc87a10d461ec439c869f0f6a1d4490085a7259217c430e520188f618f474580850cba394c3198db904ee480298dc6e90e720244024865f0cba155c30592f52116119496b84250852009c1ca80d522a21274308860d1b454c3e8e98e82a5ef008494f808503b602745418e8b01821a8c3d886e90e721a7c3da87510da2197432f885f219a012433186610cf64c3c98c8c7d010a076c060869f0f6a1b440c792f726054c6632e865f219a012433085570c163a0c1bf8381262705ec100530fa5ea3a5a97bc69f0f6a1b4402492f725db15f497653038092198472a92f986fe0e040bd81faa5ef1a9c3bc87a10b4e225a33dc0910cbe197433d52f5a44e3972976c6611d06322e1bf838103fd2a0e010865d0cbe217c86686490b8e02740ed8085009219841a78a830cce322c647860719224b5c97a80e525d94bd6333929f01821a943cf872b06e94b5e232888aa54b0e7c077844c95072a0c06c80e50cf12a0e730820b0cba197c8668091253e030434f86a10d461a943da87b70f621e7c34487510dee1ce43958297150639fc88c82b3073e37cc21e84269507197432f90cd1d36024494f804906ea182c752867b88ca03dc95284288c170fcc048865f0cba15842ab83d9091e0e542158426813b217c010929f03b6021404e867b24da182c7328069065e3854540c1010c1d19ee33d8021013a3a2c42f80690cbe19740488661055a00cc213842b0852119410782a9055e433432485c7253e076c04280c10d3e1ed434a875125c24b5c21e82c7015618f4541855714fe2a0424992ed9cba169c74b4a7f8cba182430691e9031e29fa745c2231d1519ee32e865f10be4334010929f03b602147388e5100d219ec374826f24492a0e331865d0cc2113431e80ab1506063c6478c8b0c0e3242541c65d150544667308e9b1cfe3a4c136803f07e201ca04ec85f0122008494f81db010a197c32e8069013a018c936860b0182446484584651cce4bd42145119a4da024432f865d1cda36d40649118a5c7198462d4db5a4da39b41f9929f010a076c06086a70ef21e84352879f0e561a7c3da87511ce2199c32e88970b4636d431e8e630c6636e495bc5f5092136d603180910cbe1974141826100660dcc213838108560bfc3168490912f4adc30e40698122012432e866101ae038c06c80e500d20ab401280d508ca39ec1638dee813b008432e865f10be433432485c701224a7c0ed80850cc2030434f87b50d2a225c3338db505520ab41578033041e10a42138465085602740c78c8f1916181c648863d058e4b5c970c0390135027621582af01821a7c3da86950c92171c32e809d25ae0b1c055863d15072a2454386071505) (ReplayFast.packedGroup 6 0x15d41a7865d0cc2117422883ff080a318444788931bd63a9424e80d48e430da432e86610e4239da6f5c65d0c4e18ac24d85b91d2d322e1e7845908a6322c8eb48b190be076401080850092197c06086a10f6e1b0437b8749116242c488d8deb1d2942c645880210092197c914857909c64adc95190b125ee3a548e78e1ea56f197c0249229256e15e2858c65f0042012491485750af615e4271885f010a076406086a10f6e1bdc34f87b50ea20d3c2a8865d1c8e082c14e840325ee4be497a930b0c4218b4858858123fa3882985c5a3227209b491552f99d36473c71252f783b2021492a52f5a452012497592e31d354ade27d8e9aa45311cc23b8e9a9163217c04281d901821a8c3d887390d421edc3a486f70d820d3c01080490cbe22c488d92290af215d427192f3256e0f62979c3f3258b160474e52b78dee021400985d7053948a642f808503b2030435087b70d821bdc3a488b122364b1403186a30f621ce434f87b50ea21a241a7802108d23a741f99229053a0a5c15792f31cf218cc95b52f3819202140ec80c10d4a1e7c395930aa5db15ec24a52c591620f3c42f808503b2030435087b70e921bdc360911b1cb64814105826f2271446e1a781d9010a446a458c0210cba22c49798ea108ee4a82458c8b110be02140ec80c10d461ec437492c51cb639e4136912e916302140ec80c10d3e1ed43a880210092197c32e92ed25e63a8423b862724ba15d43168e9d0af622c2979c06310be02140ec80c10d461ec439c86a10f6e1bdc360869f0f6a1d44344834f0042012432f865d0cc2101c95d83f3259e395c1ec85a30856100c21884e325de224c14d8579055e032423b80b11be54bb6010865d258a3a8423b9280a58b217c04281d901821a8c3d887390d421edc37b86c10d3e1ed43a8834f0042101c95d80490cbe0fcc72b83d90806138c14e8579041611dc73052bb8092197c32e92b90af215d427183e10b4618ac2c08ea4a57311a423b8ea49caf197c1f983d9258a123a42fc1d90042021432f865d0cc2217c048846f085200cc72b82ad256b01241fe922f08c2114c73892b91cd9395e32f846f0122197421480330cc20ab432f846f01221974214839507fa48bc8f28e5690bf0084024837510be4b8c8eb485fa576076401080850092197c060869f0d461a943da87b10f3e1d4439c872b10be49b47358c551bd639a262ad26d0cbe0e6c72b846918aa39b4731863307e6444e24a92c507b1395e024865f0af215d427183d907e607ba62ac39b24da197c06484691cda0fcc96783d909c615bc141857b092a18b430682ff07020dca42fd2bb03b2008495a809d10be00840ec808518aa391e024865f1bd6396262ac0c1011e012432f865d0cc20aa415682af0406083c6f5869f0f6a1c0c36d8e771c8e09b401e82330bf20b8242fc08f010a076406086a30f621ba432e8661079e063472d920510be39e20c6c08501820e6c0c68c551ca538f62c08e5c98ab023c35087b70cea1a7c3da86db0d12021432e866105520ab4157801d005e080c1078e3d007a09cc00a806f046201cc07f8167062a0fc46fd91131cad06361cd808f01821a8c3d887390092197c32e86610b4e4b3c1f084e30af211a41568e7b0406315204ec08f010a030401080490cba198493582c705520ab41578203013a4b8c0c68e94a5c7197c6f5c4731bbf13ec2bc418d8d421edc33a869f0f6a1a540428e471bd600f40c6409d810a030435087b70cea1a7c3da86951bbe00f496b8e5b1bc20e6c04e52d78b4e09a489c4ddf8d421edc33a869f0f6a1a540428e491bbe0e6c01c809d813a025a95ac08503b2030435187b10e72012432f8e6b1ca24b2473491cf08e64ad470a52c98092197c1cd85a707c24b3c2718e6d08d215e295dc02106ea0da4024864d1ce2023c33e92bb23ae4afe8e78338a57739c4047867d1cc2076404280490cbe030434f87b50d12454473f826d231a3a6c8e784731c4a4ad62bc81012403138c908518d8092197c8c683f31d4a477623485810ae94636047865d0cc201cc01c803d1be6477472751518d461ec43748e71011e19f473092bb04d2448e102825286eb197423b92a10cbe012423b857906ea13ec88ece911d2a114492e8e969d2311642298c8ba4ba3a721bac06908ee0764042865d01821a8c3d887390dd20dd46458e75a57e2b1a645c477178719742dc862a958f19743308e591cd239dc047885f855a09b4101825486eb197c02484770af2138c32e806b07364afc1f041ef8b0239b2035d25d223901a623b92ea8043197c32e802100d607bc8668e9900d20dd415f8e89039e10de7538461010a030435187b10d6e10dc72f832f10cd10de230885e857f0dd404281d9069e0afa1bac0d901ca2f0a15fcea7057e197432f90cd1d32118404880c10d3e1a8c3da87b10d2a1ba421b83751cfa2b1c62d8ea3068a119430c8df098b71974330847b0c6618f4648861119192b1e06086a30f621ce435087b70dee47841ed826304e6004c1cb8e4d052e3a44106805d055e09221bac65d0cbe433415f8ea71d321184060869f0f6a1a8c3d887390dd210dc03186a50f3e1cac35087b70dee1d44024867b1d462b1c0c885a305060984101829d0c220dd2563c0910cbe19741ca8013084e0a7421592e30c12124221bcea71d32489c72f40698042))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc010865f009215e427183ff0092197433086270c5618b42d186351d0e397473d841f06fe09b41ee83810a151aa60f781950042197c024809d0af2138c2ba83ff0cba19841e3837f0c4e18ac1c0862d0b4618d420f8e5d1cf60f84136850b8e7e0b94397870c883f0e541cd8c8d1d390f1e2c08e8683df065432f8021009202742ba857b0af2138c1ff808508a60fcc0f78c8f1d1619dc7398633092a1d543ab87b10e5e1ce435483df0182064c62d41ef87e6114c0ca865f0042012404e85750af615e427183ff010a07bc74583c70326030433f841e878f0f3c32485c718be318a0f7c3f3191d06561e7865f0042012404e85750af20ffc0428195111e315c9758e8b23ae07bc0e780c1258a176c1cd806309c6012435086a30f6e1ec43a4873908160f641f0842b07e2168c1418261003a00ac019867901ee3a3c28583c683df49b432f81ef0ae9315e0ca80490cbe008404e8575111e15e427183ff010a114c62b8e85065e073c92a8e1e98af0274010865f009215e427185750af60fcc22980850cba19841cd83d90e6a1ce43da87b10ea21a8c24784030182064c62b4c8f88a61974313862b0c5a31862d18c60832b02741ff8021010a4bac7458461032a100664487390f621a8c2004c8988c20f3c32f80490af2138c2ba8c89072a0e6c646920525e60f7a646c65f0cba322e04884289913118432f80490af2138c2ba83e10b4e38f20cac3ff013a4bac74584610cbe008402485750af615e4271808507e6065420f840098c711848f48c6187be427c24a441f88c20f3c32f865d0d3e1a8c3da87b10ea21ce424783d907be10ac1ca841f240906561f983ff079e02749758e8b08c219242e3865f004201242ba857b0af2138c042839b07b21cd439c87b50f621d443518495091e100c0ca819301810656316865d0cc2323c3068b58813b0ffc010847308ee065474191d307fe008423981951d06113c04281cf02f6027419791c11c3902760108473032a0ffc0e784771d1611bc22780851cb209bc04e80c1233e48920cac3ff004211dc23481951d0e474c1ff802108d20654743844f010a073c0bd8c61065e47047104c61832a008423483ff039e11dc745846f089e021472e85a704de027489c820b1cd9225e5ac8c8f0c1a323234bc0491cf2396c902826d1b6519fe35187b10e721a7c3da875107e6197c1cd92cf07b2169c2718e530ade18cc976419587fe0084237844f010a061c33f81951d0a0cbc91e93111c3d06560ca83ff004211dc745869707e6318a0cac67f004211bc1ff80490cc2063c0ca88971d0a0dfc19783812332387a44bc44f010a0ffc01084771d16064c06086a30f621ce434f87b50ea20fcc32f839b259e0f64271856f0af6125430688968cff0ffc01084771d161a5c1f9846f08e6113c042818700ce19242e38c611912396c902826f0cfd3226010847707fe3a2c631c65d0cc2176c62b4c6187fe008423b8e8b0d2e113c0428193031e030434f86a30f6a1ec436886e9244e4c0a34bc02108ee0ffc34b8c6124da19dc7324c61804211dc23486970c7a0fcc1ff8e8b08de11cc22780cd030e192432e86610b8e217c15482af031a064c5ac8c5f8b4e316c7294b598cc247a4644418d810a063473c8e5b04da281631991fe90bf019c7318e5104da169c8c44697804211bc22780c9019a0ffc02486610d2e49b47358e6507360dfc1978381247638540b981012332053c0d881b51bf21acc35c8de300a61ed43cf80af0ea21cec2158e568d2f0ffc01084771d1611bc2398469089e033404280490c92171c34b8b5910be28141638e51259248ec8f24a05839e281242fc663012610c4224885e96b319743308e6b240a3a1415491e906fe0bbc644485f8cba19846308c630c22317a34bc3ff0042113c06480d1019a02140248193031e217c34b8a05058e39940bd914c940b0ffc01084771d1611bc227809d1bc5217e1ff802108ee3a2c237844f013a39aa34bc039073610c404c86990d2e1ec43db87390ea6395a1ffc0e107fd1c8623484731d2d19e603180d4880b1b0437b874922350ffe01080490cbe1974330885f05220d3c1ff83fd0122433423784250aea101433c8a05111e39dc51b920b1bd61c8404982b31c36184c1688b64946f197422b92a11c352816048865f0cba00842378429073e433474680490aea0a4404281870cc6198472c8a3725d639dc5ac920b01260acc16881c7036a28125acc26d041600fc1fa80730d121ed437a8b58947317dc14b4a378cba024432f846f084a43341fe81870cc619243308e1b0b8e115c9058e970126126c70881c7146e29fc51c4679880a00841ff846f10be0d3c32e846108a619e49508a2d8122197c32e846f08520e7c024857525d6160472e8e7b1d1e09b401f83f100e622c634488938f6a1b9489746798122197c32e802108de10a41cf8049084a02140c386630cc23a4c850867907e2071c51644058cbe008402483ff08de15d42bd857909c6024432e8429073e0e54212842b219a217c0ec808501821a7c35187b50f621a543a88739080a3a3401f888f1cee224c90582b30135224e1fa848e911f024432f865d08520e7c01384250cf6035407790aa880b395c1ec83f10b023a3a1ffc0210092197c458844f0af2322c1ff84fb1d290ffe010885f1162322c32f8049089e) (q (ReplayFast.packedGroup 6 0x4bea972c3d900220e6c0aa8e1ea52323d40248661065e0dfc1c081cf24da38540b78101230227a435981b1036a1ed46f18689224a01dc13a8e3ea44b10dc7374e45810a376e060869f0f6a1b449124c5b87e62c6447a80490cc20cbc1bf8381039e11dc62d8e2302de04048c089e90d6606c40da87b51be21a24892807704ea393262dc1cf010a316c0604d5f9b2a35fc2ad8d5e98cf197c3308c7718de156c6334c5b88e22c6447a832f039e1a8c3d886b718b6387c0b7810118bf13ac0a84c5b8d461ec439c86a10f6e1d2434f87b50d120fcc58c88f500921984197837f019203340318021010a19741cd92cf07b210242d184eb085610c431192ef1bb60bbc0584b1998be2c640ec8d7d08e63a0a58ccc5f11ea49b458c8021010a197c32e80c10d421edc3a48c5b085f39947418e8b219a3a142ed842f0819316e47a926d163202140608c5f0042197c32e866118b636d4722834f18e631dc2ed861118e216f474c846f1d29391673784731cd136d6936865f0cba19843338c771b2a0d3c2ea922e98bf073c58c8021010a03046da86a10f6e1d247228e891d1611bc742839b18bd391647a8b19010a0304352879f0e561a843db86f70d821a7c3da86891b6a0fcc06480211c860d3c0ce8003001e01cc14b8263260d390e9368e6f08de3156352879f0e561a8c3d887390d3e1ed43a8926d22a231547354db587e62c6406688f500c6008404280c10d3e1a8c3da87b10d121ce46da8e8b1c8a4a442d1828304c2083472192d1807a4b2613a8072a523030435187b10e721a7c3da868907e6018c8f0819104ea0e5400383971c8601c4740820d00ba05e401a81051c0139162a883cf0cbe197432585091c3213ac6af83df0c22358a6dac47b079e154423c83f30192008432f866118ae11ec6da88f4963323d493680210cbe1974330847708e211d46be8b191b073a0c734909f1d2935f60ec81db1d112c6604280c108e2197404e806a9507008432f8661032a0d3c2ad8c7680d71a8c3d887390d421edc36092cf032201ac74248f580921934448833511ea1c36227870d25d6088c94f846108ba47f433d91d7239e3a7a386c44f08a61c346f548f59122012488f80210cbe197458c88f51506397407b867b1792035472d8223011e23e42ed8e509507073c96848f596321984448804906fe0084331865f0cba11ec38685851506397c2be8d831afe23d494886271b0218241114a83839e1984024837f06d2008432f865d15063a2c313929105ea09bc41d4b19839e35f40428b19259239742338e589bc300140374b199afa012458c8e5d0cf6378258ccb19112239141114d7d839e35f4448864d0cc201241bf8335070202149688e59239e05ec8a28e5ea5a30214964c0c1258b1a7c35187b50f621a24374817b04de01bc94ec00504a52a0e23d80490cc20dfc1c086630b0a2a0c04280c10d3e1ed43a886d10042197c32e857d1b0635fc10086110c122ea403692a89afb073c6be525584de467e8c782569afb2c6432483cf0b8e224411180211c8a35f42378de19cb60e6c448804902f62c6411180c9019a447c01080850182453435081b50f6e37843a482c725f639426bec47b0cc6197c32e85851cbe15f46c18d7f0c2235f2722c0850b4e09bc5d44b19810a11ac0e78b191cba09bc7478ba9a53a030258cc89108ee073c23586630b0a11d4066866100920dfc010865f0cba37ec74c8e590afa09bc6378d7f16320ba41548ba9052639a26fdc3f308d6224433184770b0a1934330804906fe0cd41c080210cbe391472f857d02f6272c10086d50f621a34038817f007637ea722c46b08ee224488f8e45010a467a912c57d2625467e1f980c10d3e1a8c3da87b10ea21ce4374919f032247a60098258a33f19742d186230c5a4aa28c4ce8501aa457e32f865d011e4b9447c4bc98cba2f228abc65f089e01242ba85811d2d446e47f80d4a163197c68550a19b220f4c685509f869e17646394e8f8cba027272bc6090ea2125271ec7b70e91384604780d49bf3024421241ef87e607ba6f5c65f0cba11542288a069b67030434f87b50d1201cc002913898c71974330808f05520bc617880d498bf4bec2048e6508620b1c6f34c5b8d421edc37b86c103b2021470d9151080e1a843db87490d82076422780c9019a00840428e1b22a210241a7842b085a10c40cd8e931be606c402b80ae98af0d3c629488b8cce3642437c47b0cc61614010865f0cc23a9c8a8873f8afa21ba0f7c3cf07b20f7c1ca839b191a481475041958d421a8c3db87b10d821ce403583d8813b168c8ab406b83b200840428011073606741a7806a804303840f781950cbe0084024809d0aea15e42c084fb1d2d0ffe024915e83df0ffc04e80210cbe01242bc81950e7e4a8c745845709c602140f7832f039e1ee627d92551c391cfe0108049013a1c3632f85790c9a13f419a4401818246840a843c780921974330837f0c4e18ac1c0862d0b4616e49158e5904da1ee20f7c1950042197c024809d0af20ffc96841958042197c024809d0aea0ffc0ca81ef08024a8c33b83c68d53030434f86a30f6a1ec434487390a1701c420fc00707b110060f7809d07fe0084042841f1d161184200441f83de197c0108049013a15d432e86a908b2107c1f892f3012210a41cf862711163a3a20fc09d032a) (ReplayFast.packedGroup 6 0x1ac6be832f232101ae2388477031a49b41f980490cc201ac1bf8381065e10bc1f98355010a030435187b10e721adc97286130d2e46fc71146978e424c12309ce7d09d6385a217c3cf1cde39ac70a839b22c213ac35e8195a5060f62035c47108ee063406480d1019a0fcc01080850cba0654060869f0d4201ac3da87b70b461a243a886c10c464bbc3168495092210ac2178e9f1d1210c41a78df1033606c4057442f8d461ec439c83f30042197c5418e85073610bc1ec419588e211dc0c6926d07e60084042865f0cba39940ca8e6e831b0fcc1e7847b06aa00840c3865f0c921974447863d0b8e06340ec81db1d1619fc3198e531cfa184c2d3846f1b1a176c34b467f8cbe19746cb8d930c22363a309ce531c82184c2d38269231d06361aa888f23a60d54447818d0522021406083cf0c92171c23d863d07e6008447a88f910be397c72a8e6108de0d3c33f920516b123e61e786490b8e197c3308e5324ea39fc2d38c7091eb0a441aa8021087a217c72a8a811cc1217e04280c10d421edc360869f0f6a1a24010818704da36cc03985a700063a2c942819c887b39cc5408e7e831b0d5432e80cd0cc2061c23d83f3111e217c15482ad041e0b541578033079e0214060869f0f6a1a243a888f5087a11e40c68e6104da463221ec3f3079e197c32e8427085610f424886332231217e1e786490b8e18f442f8e7091eb394c7208e7f040a4b5a447c3f306aa012432e866108ee37ec0ed8d7d1cbe39f41bf826d0702223c8f68e6e911f033432e8661055a0aa410182af22c91c8604280c10d461ec439c86a10f6e1d2434f87b50ea20fcc010865d07364b3c20783d90b46138c31192410c5a0a4c24a857b18cd184e0668e531c8209a48e5419581821a7c03581950f6a168c3a886230c5a1254217c55b1a150d5601080490cbe197416b88f500c649b41aa844f085e1ee4705929f111e3a2c22e872101ee035447f861311f1223e94f8021009221bc97191568f7310bc22783cf08b2117c390867b1792475a390c65f1d463a744478574885f113c32f845308ae11446f58e1b0aea4acc4478e9486ab073c21788f524da018c16b8021010a061c02486630cbe197433083550e420dfc1c0832f0f72382c11189e901821a8c3d886b718fa03dc33d80d5011623e40e385db101e06d46f649e9809239b470a80f702de040406a89e9011606d46f147b9810a030435187b10d6e31f423392de8e430d5421788f524da018c16b8021009210dc7058a39191e1ee43904a399d0e3a2c07b867b23111ee632f866116311c8632f8e711cca39b433380f7223510de39084370f7228e462a8a8110dd315674384671d052a0632f8661069e199c63b4a39886e3a942338e9a8f7339b42338e68886f11ac23a8e9686ab23d493680850092197c1aa843725d6088c54081010f7248949008578886f0d5447a832f085e49b40108085086e088c54087b9244a11a42378e6d14723a72540c35511ea0124197842f24da00840428e211c2a19ec70f8a3981824bb471e86a08f7302145404437810a11ac4338a811c410d5621788f524da008404280490cbe10dc97580c10d421a8c3db87b10e921ce451c87b906aa0afc2ba888f18aa4bcc1cd92ed25751ee604288f5085e10dc97580c100c60084024865f0cc21ee458cc34f18ee222433380d501ee3a9221bc42f010a10dc0608b191d0e11a47444b198d421edc3a4842f10ce23d49368021010a390c15f846908de4ae49768e9c90cf11dc2358ea2886f10bc47a926d00420214024843701821a843db874910ce28e67328e871d1619ec9768e8490cf021406086a10f6e1bdc36080210cbe197433087b9069e31cc0ce800f14711ee621788f524da0084024865f0cba454473686670cf636542ea8e6a886f197c32e866108e211ac74e8e87213e39b2217c1cf163223d404280490cbe10bc197843718ae219c2bc84e30f71219e04291ad10cd10de217804916320084042865f0cba0fcc9488c5725d6088c21b8575018215ec34f87b51a12395c6854c57885e0124330837f07023912217cb1911ea012462b842f2546323c74492e31d05323e93680210092197c32e866110de15e42ba92b7111e316c1a78c730bb64b8c74a4c5b89f639a2437c65f0cba198474c8e6f1d4e43341a7928f1d3d10be04288f518ae030435087b70e9249b4010865f0cba316c437842e98b72c649754c57963223d49368021010a012432f83f318b6315c06086a10f6e1d241aa8e651d163a249768575111e3a121aac6a30f621ce435087b70e921b0447a926d00420214024865f057e15e42ba84e3111e0f6462a801106a90afe01080851d4e39bc15f92ed1d3d315e1f988f524da323c62b8e88991f0fcc024865f0af215d4271857b191d315e010865f0cc2315c7374c5b963223d493680630042021432f865d18b6030435087b70e9221bc7328e8b25da3a14048930890df1a943cf87770aa20084953886e98b72c6432e86270c5a0fcc042909c963323d404280490cc22c641bf81cf07020cbc62d8e4501821a8c3d886b710ce11cc96fd2df1c394bd64e7820098b72c6447a80490cc20cbc1bf8381039e49b401080850cbe0fcc62d82231c8a4894237929101821a7c35086a30f6a1edc3d886d10e921ce435b92e509c615bc2bd92ed1c3e05bc10052ed8736))) (q (ReplayFast.packedGroup 6 0x197c32e8661069e31cc63b8889033a066c008800f01fe06c414b82af05660ac434b885f085e2a0430882bf07c2138c2bc442f9c1a37cc7278059085d217e330865f00420d3c4448c77010a03242348465057e4bf433380ad1c1a016472746978cc2197c63b865d18e618f434b8ea48c3710f40e78085078e0d54448926d01821a7c3da87030042186c738462180c6442a30dce650cbe19741c6838304ee3324666860905c910f603581cf010a0f1c44880c10d421edc37b86c10cba186c310843d1d0d18860358021010a197c330834f111206740cd800f01fe06c414b82af05660ac492e8e091bde392c9518059019202b230dd26d0cba39b421ec46b254110be07880ac85570aac15791fe880f18d431043c7878e0d541ff43c780d60d5473d83c7080e39dc2338021009223ec73e843d1c26398a203c3551ce6076404283c701821a8c3d887390d421edc3a4806b1cf60084024865f080e49b4731843d23ba0afa203ce7f1cf623fc2348c88878f0d54035925d1cf501ae1aa80490c9a01ac227845308ae11446f58e1b146e0f1c95f845708a6114470d844f0042197c32e86611d063a54048842924c64ad41cf834f1d1a0fd462941ef8cbe19748e2406b86aa07bc8e9847b06aa07bc31e806b0042012432f8661085e217c30d926d111e101c319872118ea21bc1a78c5b0af1101e0f7861b24da0214010806b08f60d5431e842f111e076406086a10f6e1d2437b86c10d3e1ed434481870cbe1984203461b90be10bc23d835503de18f403580210092197c30d88f503b2075c51c8d7c91eb07bc217847b06aa18f40358021010a197433088f51d163954447863313d209b404785a323fe44e4157926e91eb07bc04280c10d3e1ed4381842f08f60d5431e806b0042197c33088f50c661c846cb8c7506d60b941368e471cbd23d60f7808501821a7c3da8689004201ac23d83550c7a10bc30d806510be398413688f500e60fd4749839d07ca138c27f92f71c4923d60028a8290bf10bc23d835503de18f4035802111ea49b444781d910bd223e32f865d1d163a0c7328633219a223a42fc08501821a843db87490dee1b0434f87b50d1249b423d835503de18f40358021030e197c3308ac708e621bc6da84079c3639c4942840711f2217a563c65f0cc23a6c7348633069e31d247ac42f08f60d540f7863d00d6008430d84731afa197432f802100d607bc23d83550c7a10bc30d90cd019a021433088f51d163954742863304da364c8ff85db055e0aa473248f5804201ac0f7847b06aa18f430d8473019a197433088f5055a080c5418e610e42397a541c08501821a8c3d886e904da094a47ac08501821a843db87490dee1b0423d835503de18f40358021030e197c330886f0e42386c7389285080e23d447ccc75090e1022390c65f0c66199c6cb461b8c923a6c2e389e8885f11ec1aa81ef0c7a01ac010865f0cba39cc73b8e7f0e4223e447d8e7d0cce10bc30d48fb8092197c6ef461b83b2021406086a70ef21e84352879f0eee008433385650c36122c85848f986aa023c33e8e530522076401080850cbe19743308473055a390473e820304d2199c89c842f9b2a181c6cb41ef80d60d540428187085e07bc47c92a3065e11dc23a9193237e387247cc35503de0f1c042847708ea396474c826d03b648b406091791cd110be03580210cbe1974330842f24da4a8c23884751b0510be035842f0092197c47c88fb03b2075c6be8e831473472470c48fb80d610bc47c88fb17863a0a47dc06b085e008404280c10d421edc36086f711f60d3c0ce800f224d23ee1aa808500d610bc06086a30f621ba447c865d178639d247cc355010a197433080cd08ee11d46be8e5904da030435187b10dd223e42d186230c5a47fc15782a9225e39a247cce5923b22b1a217c35503df39dc23a8bc280d711ec1aa80210cbe192432e83cf11f218f4035867722de171c4f4867f1ca6169c8f98d8c80d711ec1aa88f90c7a01ac1f980210092197c0f7926d0e4210bc0ec8d7d1d1615e42ba863313d2138c2bd8c60885f23e40f7926d00420d5423d863d0e4201ac1f980850cbe1974060869f0d421ed43db87510e9210bc7458e650c664bb447d84911c063a12217c8f903de49b404280c10d421edc37b86c10d3e1ed43a8868900420d5423d863d0e4201ac1f98049085e0d3c42f442f8cbe39c43198d97092a199c2bd85751cdd07be23d835511f218f403583cf0042021432485c703de03040ec8e8b13d239ca0f7c3cf0c92171c23d863d07e6012432f869f0d461ed43d886890e721ba40f784e30af223fc21789e98c6619fa217c42f1cc123fe1e786490b8e197c7398e531cfe39f433385a71b2123e603583f306aa008432f92a324a22b9413b826f1ca523d6010865f0cc2314a217c26d031b4a74039406b88f60d54010865f0cba0634936806b0cee18f4390842f03b235f47458e6508de18cc447ce850bb6364a217c02106aa0634936806b0cee11ec31e872107e6021432f865d01821a7c35086a30f6a1edc3d886890d821bdc39c842f10be0d3c74586330bae364a42fc021010a197c330819d18ea000c007807305b60a5a390c65f0cba198493a8e7f18e631dc34bc60918e910be23d863d0cbe19747328e631ce218cc6cb8d930cce184473792cf08de39aa035c18d08ee) (q (ReplayFast.packedGroup 6 0x20721a2c2a90042197471a92a1013a008471680211c5209b41cd80210356197c32e862724a218d471b83f3249a100c57242a9813a1abc010847706aa11ac0708475089e03240668e2d1c6a38dc7198089068a0afc215842d0862168c7188ddd00ae02c415783832481027601081ab0092197c32e8661013a0aa471783051d1602340d792670062041c700816b084a021c2ed8e85219a10a4741844f08ca11bc0708e871d120fcc0ef90a6884b0dd4154c09d0092198c32f865d086e0aa493688f50bae10f423d8091084a10a49528678855310dc01080490cbe197433087350552024486684291c6600c40d742a98e6a027421b804911ea00840d580490cba19847198e3b1c5238d421e806501121174047926b058e0aa463192e31c4e377406a83551c72081413480d905d6199c89c8607166d1cd604e84370042012432f865d11f215e427188fb07fa02442128429085600c41ca839f220638c471d87bb007e0fc423083e10e6a1ed439983bf004217cc0d548fb886e197c02488f90af2138c04e88f50ddb0f3c8eb80211c7638a471a843d0b4e0e6c93583e11c4e1cf410282690ef21bb412a48f9813a19241e785c7086e0084024865f0cba0d5447c83fd012210a40188395073e440c7188e3b1c721eec1f884610cce0f6c49187390f621a8c96e48f9813a10dc02488f911ea19241e785c70042012471b8e3b1c5238e421e80f70cce169c047892101a923e604e802106aa10dc02488f501ca0f3c8eb80211c7638a471a85a7057d23d6331865f0cc223d221ec021260110de21e8437013a49b435785d7804206ac0248e371c7619ec92b4437804210f444a8355019a0274024865f0cba19842eb88f9225a06bc01780fb020e0ab421b90cd0cf63a5a21bc0e1086d23e671b84671c65225606680210356012432f865d0cc211a495c846f1c6e3a740d785db005e0ab473645d7813a19241e785c7087a0084024864b0bae19ec7528e371cba3a8c2d3912d0cce388428484eb1ae5175e0108355013a19342eb888ba25a0ce22ebc44f019a00840d5865d0cc238ec7148e3524ae022493582c7055a389c6ee820301b24b5a21ec0210bae10f41aa809d111510f606680210356012491492e308de10f42ed8e949117039422780cd0092197c32e8661111644b40d7802f01f6041c156843707fa43349178e1d1c0a021c0b591aa886f113c01081ab086e021c06086a30f621adc44a85db1c3e487c70348959c4a487c7064437889e03340338437011203048d092209117039422780cd004206ac32f865d0cc238cc71d90cd24ae38d493582c7055202247138ddd055e030401e843123de026a2ebc09d0d5e175a433d12d24e5217e0ee8e251c3e1a5e2ed8e148baf00840d58e3b0d2e49b42eb8e2a8d2f008471d83f3079e039422781ab0cbe19242e38e290b4e19cc92b846f1c7211e44454673804249ac1638e271bba09a43394479804238ec71485a7079e19242e380e508f6113c1aa84791c72199c49180c10d3e1a8c3da87b10ea21ce444a409d80420124331865f0cc21864070809d1c5e3a1c046913b035e008c083885f00420c14717865f0cc2023402481af020e38040b59267089e11c423b84751d0a3a24741839b0d2d027632e92810c32038401080490cbe1984066844f08e211dc1aa88f9013a38dc4338e9d225a06bc044860f1c4123e6010847706aa11d422780cd01c2012432f8661087a38cc043912d035e030470e80fb020e1a8c70287b102d64652437c4eb26290276010847706aa11c422780cd01c2012432f8661013a10dc71a8e9f010e21ba04ec02108ee0d5422780e10cba027415f48f5811a44ec0d78023020e217e42f80d4911f13ac98a8e0890df44b40d78e1f0c1f03ec307485f81de072a34bc3f309d619f603883d90c37454c344461988d62f221bac0210092197c32e86611c5e39940468374887b0084024865f0cba198471983751cd110de01080490cbe19743308e351cd60dd68e681ae86ab07740f08e23225a38e21a2c08907e6197415f80c10b461a7c31187b50c5a31b215fc08923ca4b3a010c0e100410a5e23380d480d7169c6c6402186aa0ffc14b83550042197c33082bf06ea0d14035834f072210be1c38c4680d70a5c1ba929f00d6197c32e92711d163a24866846122ad0dd692e82bf052e113c03580490cbe193432e92a306ea3a5c8668e9d08b647f419c4375852e113c951806b08b2117c74e8a2d1d450afe14b806b0092193415f929f06ea118422e91af011e19f41e392bf22ad0f1e32f865d140d0dd63268e71011e19f41984345a38e39fa15fc297057e39941a2922f07fa116c1ba8e6e868b4ad474842bf889e498c5e1911c852f0d541ff83c700d60d5401080850092197c32e81cf112249b406086a10f6e1b0437b8749087a186c15f82971d0e3a2c74190cd1d0a457c2ed92fb081a0044009842b03320a640d882af0566379c07880b2852f10dc0e780850cbe1974330834f18e622240ce819b0d2e003c07f810103620a5c15782b30562482c21791171502176c43791cf1d290afe30d843d00d6073c04283c701821a843db87490d3e1ed434a80210cbe197415f8e871d164bb47428091068a119430c8de6857f186c21e806b039e02141e38355112249b406086a30f621ce435087b70e921bdc36080210092) (ReplayFast.packedGroup 6 0x37a403e804d0096479c9218a6a884b0a3403e44079c6a38ac2ec87f487ff3a24331865f0cba161474383758afa35fa155cea70cc616141558ea4868b4bfc3fa430581821a8c3d886e9244d0aae32f86610e7d07be2be8c6e837b18ec2e841af81d23a720d5c0e91d0d05ae01080e91ba502e60be8078813b098c024c63705fd00863308049013a05ac05c837f07020cbc01081ef247a06bc23788f480430274024866106fe0e4c0d5809d01720124330832f06fe0e0493688f5004206bc23b82228357027405c832f247a05aa010c16b004206ac91d85db247d02e604e80b907fd06be32f8661011a01240d780fb227606c4896816b2332075471140b982d602fc05c809d0042012432f864d060a0cd48968e2903aa38e48e78e3300d2088c21e86ed0b4e19cc27183f3112a15e20b5c09d02d6038415581bd080e19da0dec0e1055606f4024816b013a0384155867b065e49b432e865f219a0084719918b1c1e38dc3dc817307e6030434f86a30f6a1ec434486b7237201c2155c16b060a027415591d2860b197432f90cd01220084024864d0cf60cd48968e291c6638dc13783f302f601dc34487b50dca1d320b5c0e1013a05ac024866106fe0c141c981bd8cbe19840468049035e03ec89d81b1013a0cbc1bf838124da018c47a81bd257a0324043914c860b02740b5832f24da008471a843d2316383c0b983051c5a46fc2278459256638ca182c049013a19841bf83810042197c30c8e3708a2030434f86a30f6a1ec436886b70402054c2bd857d249505ae070816a855344b419a416b82d607be1ff809c82d7027401080490c9a0cd48968e351c520224962870d0181027601080490cbe1974330809d03de38bc7398305011a44b40d780e1006203ec083816b1d0a433421484271d06113c238846508de10ac1ba8e8b1d12021c0ef8613018105ae01081ef060a38bc32f8661011a01240d781071c0205ac07d80e1035602241548e5524da39942ed8e8b068a0f1e0e891aa868b113c22c92b31d050aa601081ef060a074404e81ef1ce600841828e2f0cbe19840468049035e041c700816b01c2481c34487b50d661a7c04480fb01820544227845b09c615e474441ef813a0aa41a2806324da101c0e9865d0cbe433404883fd00420124330864b084a386c0f78e33245e038c89681af010e00c42148427089e1194237842b01823a5c31e83c70a121a7c31987210cce1ed46bc87510aa6124a212c65d0cbe433404880490cc2192c21b8425227606bc070803101f6041c2148427089e1194237842b0a1211e42eb86130182021c70a88e91cdd184e34f86a30f6a1ec43a886b70c2638844478ea28c270fcc305c6330921175e7388e251c1a3a94043803b02d6432223cc1b1004206ac73e8e170c2637fc7318e7f1cf6199c361803b02d6021c1f9829324be2e9c0558de4884b0084024865f1c5a383c8c58e3b01c61184060869f0d461a9c3da87b10ef21d4439c87a1084a32341ca839f1c620fc41ec84e309d615e471c4437804201248968e2d231638ec071846101821a7c35186a70f6a1ec43bc86890ea21ce43d08425191a00c41ca839f1c6200fc1f892aa884b008471d84611c5a038c232846f1c6e18f471c860b0e41101e23892a2868b074c04e865d0cbe0aa4866809107fa00840248661068a07bc7198e5901c644b40d7826d020e10921a2c09d0552193444582ab07fa008471d8e2d1c521eec23080e304da4ab41a28c8d073e38c41f88db3231e0d560058254868b008471d846107fa1eec714865d0cbe433432485c708ca11bc1a28e3708f223da155c65d0cbe4334010804908e2498c6468031073e440c7188e2d1c6638a48c58e2b007e0fc4071826d00e61a243da869f0dca03048ec84530b46101c71b42a9804206ac15482ab24da10f4896885f05520aac936843d0cbe19840468049035e041c07d80e1225a10dc1aa8e951c3e381c735816b010e4674060844f253e377c74f435585520aac936843d0cbe19840468049035e041c07d803101c244b421b808906aa030422791d708b611746ef8ea686ab00840d5926d0d2e019c35187b10d6e0d542ed922086ab1a8c3d886b700c6383474d816b02a2138c2de83e885570aa404e843710ce00840248e3b087a38b471a8e331c52022422e82ab03ba0d548e78e0e855709b4071808f004206ac32e866101821a8c3d886e91752094c3038203055510de154809d004206ac21b926d087a44b407085d710be10f432f8661011a01240d78107225a0f3c8eb873510de39ac70f8e07010e00ec0b580c10d3e1ed4344807107e64bcc44a857490df0224060869f0f6a1b4401081ab225a1a5c024913b036205bc1c381fa8e6b10f432f8661011a01240d7810701f644b41e791d7004206ac39a808901821a8c3d886b70d2e21bc2ed8df5262a3832437cdfd10de39ba34bc6971c491cd67358e1f1c0e3a7c043816b09d610022ebce791cc6176c73f4437813a0aa443383cf23ae008471d8e351c52074c2d38089004238b413680e317510d1604780210cba19841568203227209541aa918f07e62252154c2a92546027415483450bae0234896804901c2197c33081af020e10da212ce1d084a381221bc65d0c5616e49158e5903a6387421b8e048baf00845e18e32868b0aa49518867068910de136842582d6)))) (q (q (ReplayFast.packedGroup 6 0x1fe03d806b0cc2193419a81e906fe447c03f8663038e03cc32f86610556147c4078889036a490c6f180b905260ba443442ab819a197473782ab080e37c20f7c72f0e9d01fe03d81cf00d6193419a81e9223e01fc146807b0c9a0cd40f4911f00d603cc33181c70112197c33082c70bb645bc30c81ef0172490c5188293141e45341698167060b013c86940b9809a02e2163c65f1ca2378c0da89f704ce46dc71f407f81e6035422781cf0112147c2018e5f055637c430c81b501b647c48a692b1006e059c131807880d7198403d864d066a07a41bf911f0042198c32f8dc11b8a01ac047926b058e2a346e181c71b76101417482ef05da099c0da80d5140227dc4ff92590c1211dc6eb406b804237146e0807b039e1984326833503d20dfc88f80891b8e0e44202808b01de01fc06a8223089e01ac23c92e302d60c146e7406b80f6088c0108dc50cbe192432e925906ea175c6e785c700d50dd60108dd50cc6197c32e8dd30b0a0dd2202c0211b82198c32e81c71b7610140da9259102a11e46e98449086229621c8c0211b8e37040e786630cba0e442ed808b019a375c0e38dbb080f189c0da82ef100e2002202c0210fea198c32f865d038e36ec0da8a6a87ff1ed435f4391804237146e385db00fe375a0b4c0fd02d2053a03dc6af00f50aae3a68e6e835f02340f3847880fb017c03e41ab809e429203fc0890042197433086191ba605ac22880c10d461ec43748e8f04b2080c10582ad1b8d01ee448926d080e22449368063004219740d5807b1b963a147398e6500fe3a2c2ed81af01ea0aac03e804d009e012c8f382cf2412490c50b42ab80420a146e541af80f63a14448926d1cca06ac03f8e8b0bb639cc1c8865d0c7a3a1c319838919c901fe32e925b24da399495184771d12147c2ec83fe80f706ac1c8889124da018c010865d0cc201fc6e88e791cd61c341c3834f009603b46288c4d00f606bc75086090c22313c39a8c4a80ff22440d58391080a10bc03f82ab069e19cc14280f5234510a61068248855703d41c8926d00c6398c73883870852198c32e81c70e7e378a03fc89103560e442028285112206ac1c8840524da10bc33d834f0ce60aac031807d0cbe031c06485790aea144403f467b8c7a19747318e711cda0e1c31985d519c90aae34b82ab069e39f41c387b88ce7198c32f865d0cc2013402591e700a2490c2258a31146a100c517442f912206ac1c8840524da018c95180c908ee10bc214c04b050a01f2202d26d00423724361870f035f11dc95141ab912200840d58dcb111e06ac742889124da39943a48e8b0bb600846e580f30502018c89f867a8357224401081ab1ba2223c0d580211ba203cc44882810e923a849368e6b03b2462c4458e9d035e115c060840501e60a0435086a50f6e1e7c37b872b1bee1ce49494405a4da39ac0108dd100c6080c10382611c92013c39a41ab8e9206ac448926d2316217c2148895111e02ec079828100c6222c31691370bb610143db87990c2e168c339489581e60a04936806301b644fc6f14429912249b48c581ab0e92217c214888f8c76222a339c67304c110a6448926d231606ac3a4885f01e6076403184291116223c44a8473084a16f400f83e6912b475c060488f869e03cc14080630d421a943db879f0dee1cac39c82f9055e0a6c6fb8203040e098439a804f0bb6393a39cc1d907024b52214c28124da018c7388e6d08ba10a473486130b7a0982214c0f30502197c1cd80c10d3e1a8c3da87b10ea21ce4445862d222649b403183ef0851222e0798281071e0bfa42fc1d924da00846eb8dc708ba10143db86a1018205ac31d865f0b0242623a4c069035510a68848e6683df03a406d8dee83572244936918b00c600846be81ef1b963a147328e89050203cc22d851f03563a2c2ed84291d064bb43a487b70d42030406d913f1bcd06ae744845b0042372c079828100c6186442f8e8703563a0c2be839b01821a8435287b70f3e1d243bb84090ac610b42758e811c320144437c18100f107be448926d0cc207bc74f8e6b069e21bc7508667071e0e14628486f8042374407982811d3e018c331865f0cc2192c30c885f0b0a3a74978857d18de15846348509030201e4026804b23ce490c51941ef912249b40f7838f10de222c737486f8a3e21bc445c34f070a1ee2437c65f1ce2199c1c28ccc90cf48d414e41ef912249b430c81ef01e60a041c7804890bf11d495941ef8042371c1a781ee8f77014484647b98cbe19743308c47189a147c3a6c5db1d4d1cfe0da85d514911c3e010865d0cc2375c6e385db069e1c3a39ac5cb00f91c860758455018101ee32f8661188e31440108dd100be3a7c2b08557188a01ec624470d9cd639e433092c68ddb1a94060442f8cc6198416881c70dda0d3c386842f0a3e2d446f8442f8cbe1984217470d8cbe19846f28e7d036a147c51846ed8cbe398c6f18e6f036a0e1c28f8a408d87008432f86611b8e372492c834f085d01ee288807a8d4f03b48a046978cc6161432f8e631cde39b41c3851f0afa331233dce871d0a198c32e8de70892071c21881b514b119ce00e807c8557147c54082aa83df198c2c280210cbe198492c8dd503de374a309c0f3004a007421245d781ee0a5a23cc0f7087b11a406a4437a4fa026a214c0211b960f3c032865f0cba) (q (ReplayFast.packedGroup 6 0x1ec438d46df8f621b7a358c7b10d611e0e3da92128ce31ed433847478f6a1e5a398c7b50e8d040e39881028e2b1cc438a46cf8e621b3a3c0c7830f011dd63c187748edb1e0c3b647618f061d82366c7830d991e3e3d287948e8b1e943a2478b8f4a1e2a33ac7bd0ce91de63de878e8e5f1cbc3d147578e5e1d5a2c8c7790b211e7e3bc87a08e3f1de438f46e38ef21b8a3bbc79f0eed1c763cf871c8daf1e7c36b40158f6e005236ec7b70db9191e3d786468f0f1eb432346ab8f56191a33ac7a70c8d16463c3859082071aac08140158cea0052338c67100291a9607086a48f730d3c0ec836e82eb073c071817504da00ec0d986a48f3304048b5474f81da012c8ad462188ce18823a6c059219d1d2602e90a28e7f0194844473981ea424a210c091084102d604580b48163022c05844238122108a213c091084d17a632e85e884c3018c13042ad811e0ab2151c08f05450a9e04782a68e6b023c84243618cc20d82299c65f0a6517b632e85ec8a6b197c29a45378cbe14da298c65f0a610f9e03283e68103017c04040af811602ba056c08b015902ce04580b282cb01840b245eb8cba17aa2f7c65d0bdd179e32e85e686cf19841b343638cc20d8a1afc66106bd1cb6046907c835302340d441a7811a069a0d6c08d035914e632f853887d301941f443eb80ca0faa1f2c06507c901a61fe80688e57008490b4721874a42ea387c0f5236d1c360108dd68e0b00846ea47018042374a37ec0211ba11bde0108dce8deb00846e646e980423722372c0211b8d1b1e0108dc48d8b00846e146c3804236fa360c0211b791afe0108dba8d7300846e046b7809603b48b446b38e020a62353c0e7041602140ba86a68d5f15340e246a7a40e1a243da86f514d91a96932806e8cff410c042834f041619fa351c59900691a8622084a68d3f1e7c38e83488d1b1b943da8717069119fe14e86f90f6219fa060c38703a609b4071820b010e022c0ba92070d121a343da87b10d3e1bd436a870701820a6410081fb255e0abc158848303623f7c8fd8fec8d3b05d40d9869786e207ea33fc6e900fe44ba339c037009e3ffc13282bd236918660da81b31e791446043834f053a1bf43bc869d080a000c04b442f81ce10ba202c08703b20d3c2028196880f0e1c073834f03b20184076804b080e0abc8f581b106e247540fd4371810e1b5c369879f0f6e1bec3608370880f0d3c155c38703b2021c14d86f70f6e1c9c96a42a985520aac81690511fd241147e281d70416039c2038f6f036a05c48a744079fd2039c105810103ae0214076826b02e2453c339820b00be0a648fb86f90dee168c3d887b70d6e1a840a880c109c60f5c22783eb20c90aae1558fe72052410c7e1808503b20d3c080820b053a1be437b86fd0f621edc3bc86b70e4e1b1c1a292d503e2065a155c2ab080e14447f28fc11ece03741c381b502e207641a289cf03f5144610580870c323d6c15985110531101e8138fe31f763d9404381d9069e0404159829b0dfa1de436381b5032d0aae03c84071fca3f040b883450d661ed438b82ab04d60d22203c6191f5a05c407381dd04160e1c203867b810e03b436a86f903f60a64339c1b1055e47aa30cc20b010e0d3c14e85118df2101e3d886e922d90d160ec918080f33f8c0738fbb0202409c1a7834502ce01e40d8838324fd01e6025805f01da01e413191eb080e0abc37b87b70e0a10be1c182de868b3eec0ec9027069e03b41a281b1080e466c37c4345a51a3eea154c2a9068a3fa216ec0e300de00fc831807701160abc058842b0882419c16e83f320d24194032847309f610ba126c033049910be037803f2596418a16ec72108aa15f434f87b50da21d4410082dd09250aa61549029204e3bd47f182d91f75101e043808b053a0a6c10382af23f23fda16cc16f03b2038c1a7808723021acc35c86b70f6a1e7c3d88689080e1bec394829b05b24b52203c08723761de437e8de105390aa61548edb1fce3eb40ee92c0855302140ec8407069e082c14e86f90dee1ec43db86e90e4e44bc15492d4880f101c82143ed80ca0fb2203c1d91f824b0477f440587220a72201c5750aee12f429b439193121b121bac7790e5901fe135807e868b40b48288f0f1f8a038c1368173058f075c40e42ab8706410a154c38300ff09bc78340698c9a0aa4034406b8ab62e72034c07b0c9a198488f833503d20dfc03580f300d2023c5468b6105d20074437406980d603cc330807b0c9a0cd40f4837f223e198c324865d0556071c03f87f5058e473c03485c704460d1417a80b92486205423c844906e90d1632f865d068a0e4432e818f150e29fc54243918cba198444b43758fea198c0e380f30cbe197405c924314d62a1c52c8a7f150a0bbc3018a16858f198c0e380f3223e197414680b9058e490c40a43459b2a19fc3068d8c858f1fd40e78663038e03cc0f4911f0112197c326865d01720c8c9218a2914d627f428f8df1067e036c8a642ab8c9a0cd488f86a700f607a4079804b0cc245d41bf407f80f6193419a81e9223e198c32f8649038e01fc8e780690b8e088c1a285db1ca2378c73481b50b4e204c53484790806112452b407f8cc601ec0e3806b01e61984326833503d20dfc88f807f1c7238ac1a28ddd0c32112471b85850afa10c462e8a530526490c5c382e90171) (ReplayFast.packedGroup 6 0x4140f48165250e13fc826904908be212c5d18253040a48cc7ff4175849e1acc1358fe5039e0e241608eff02ea3d9c01c81b50d4905d6042826b01ce073c1c482c71f8205d47ce8a07209600544454a07820a05fc943904d08aa4512445c0e701e2222c0d881fb0d4a1b6401f870b208e0b7c2208a06911703c405680af055e110416f90470e0e00fc44542c19fca2a0c7f280e704d60e240e781b503f61b6438582c105bd2a0e7b3826b07122a0c3cc8fc1039e039c35b817d1f3a06cc0fd86d905bb1c2c16e4a83839e039c35d91730e161b4416f81fb055e06c40da92471ecd29b623b8628876b0e741f242958132180c04b423586561952095c47314d90056042803700a6015402b806f1f3a3ffc823868b01fe081418d82950dba005409583b504692a060be916894ff07a406a4a6d8a0e0faa359c24f04d60e24073820b010e0ad43594a6b80a602b4534c1c10cc929668d487988dbf0adc36f46af80720364357435186060d4252bc62d0ba1093e7f1824f204d294e078820b006e00fc82a844101620abc14c91f70df247d42d1921924f6425403b83d120b1290601d8a40946328c4229806520b129060728a39916201ba221c0f10382110c0574a37873a28d627d83e4883f1e0c97486892506107a519c2110491107e20f80729463115447481ed20bd28be3c18c6c945b15642aa81512516066250bc4e30ae1283e3878f60940f0abc0584391832e0e4414e49e982ce0e824e7c39707b526263a68fd292431d347a648ffa3660a6247dc2af11f30a6437c88f5a446094a474c44f01a9225e3a688959c3e19923a6d12f10b61e621d0c04b22d1093e127874d074122463b687868e9b098c1388ff7009e1d340b392328e9b0e2407381cf01da3d940da81fb0da6480c8fa82b30d4f025c002829881db03b403e46a18202073c6738698849f039c3538ef50e9a039c0e78087071205ec1d18ff700aa22247cc8891055e225401f9031049e06c405680f1207621bc03b86890d1e1a443c186d70e16080424182e4849f05ec1c480e7049e07ec22786d50db21c2c172862d0d42486403b46a180aa21bc350489581ce021c03786a50d121a3c34881b10f061b5c38580ad04020b9407884832075224604382df0d661c1c002888ba43201ba444c1cf036600ec352486f87e640d426e839d07951a8681d80f10d41217e103803d05324b0c03746a781ce1a9c3a6cf65036a0e24159808710be001435946df8086081c357c09723b60a62353c6b702ce060c1c4804b01da039c0e78f99036607ec36c870b05be19ce1578511a48e1abc05843a3810e0ac410386b2874309dc77a40dd87460e8432a40c1840e0c6c14c82310dbe1be203cc079018203748288fe720863dac10581b501b60b6615d8510849b06dc15540dd818201e41268fe5208a3d9c0ec8387036a09ac06e8eff007205ec35240dd9ece0e1c7f281b501ba0764042867305b206d41c3826b01ba001435347278f0215fa16cc26b070e094c43786eb1746458c0b391690dae212c38180f503fe0b6495746a78582217a33fc04f22d1093603c80c1041609347ad82b30cfe0a62126c20b049a19fe37c922304d6094a126c29d05320d3c1598f6e818301e412680c120a219fc7f3455f82de1e62060c24d00f203047f290451dfe07641c387a502ea3f047ce817f02f641141c3826d0d4e094c00282050abe1a92353d045070e038c3758ba30dae1a440fd92d90abf06c43a68ffe85bb0b942fe82de818301e41268087041603047878fe904da038c3d281cf0d4e44bc7e28fa10dce1bac5d191f50dae1a444258299056240340bf80530e9a06c40bd80e305ba01dc0fe80f10902419a060c20b018209b476d8387069e1ee414e91f50e4d03061058087225e1b9c3758ba323ea1b5c38e9299053a0a641a782b11db63f7c07180c1070e1e940e98f8906e63eb4425855f02ce0d222afc1050e9a06c40ff855f250e3fba3a6c74d0661093603c824d20a23f9c82182a9869e0764105829d0df64a641c2836e849b01e4154824d208a09ac0738fe5039e0e1c35b816702fa3e740d9869d83f61b5438d834885b3120c825424d809603b4105824d1fd20e1c0e980e704d644bc91192310cf50936135824c855703fc202424d841644bc37391f505320abc92381cf03621adc0b3886e80f33f8c816902720520d3c03c8f6505660aaa03ccfe3205a0764813834f2052022c03c8ef501c60b647dd8061070e0dbc34e87290e4e3e6438d91f500a6041414e829b0406081c15780351fee093418a817b04ee0d0a203c6fb25320dba03ccfe3205a409c814840700f11a760e7869c90df039c8a7486983b64412126c01f0499217e04191b4886f020c21b481381b647c2407c0652181201e02d90ae900301348b442bf88b20afa3dec1d1230d1ede09b909a8f6b021c6fb47b388aa4aa23d8c08925f51ebe04492ec8f5b116c8e847ab83a205a2212c0650849175e03285d68f4f074498647a583a24b020c8c45303211e8e04192e08f43008492c47978cbe42e23cac021212d065e04281968137020c04d4299810e0a620ccc08503310676042819c812f020c04b440b8112102a0cdc085033510260448408881b022420640998106026214ec0870539103e044840e8537021c14d40b980c202e23c9c7b30f251da63d987688e37))) (q (ReplayFast.packedGroup 6 0x6da346c619009a2a020cbc1e900be082c043808b01aa113c3468263039e065c42586ed03624a2436b869583f64a5414c468d839e017c0f4867381160e42094c1291242155613381ab1ec104a60e7855502521a3470f8b9d0ce51a36045805f010e1a340f6869510d2040451681fd14b21b5234ace9f04ce2e7480f468d810e035422791c08253082c0d88129224a0abc14c86f923521e64339c2671f6d155604581cf00be021c3a6839122f607b47ea80d308c6117c22a8fd71f9a262431c8739094e151444a439181aa113c1b8c20b010e2eaa126c2af0531065e02f80870116491c06a82af089e48da095c09d0416021c03c812b01e603bc07b8edb1e1e3adc0e78f21069e06d41b88391053a065c0fe800323ea1a5493d847f013104ae04e820b010e01e40958fe91db6074c1268f5b0aaa3eb4339838503f61b5436c86d10dae488c1ba878304b20dcc22785a324723fc433dc6370c5119ce10581b103723e240268105017205f4131828702823f7c18a838500860adc11883430e3a1b822aac24d1eb615547c481b90f561ad490191f505761a9a2aac24d1eb601341ff8fdf03060c1223ec68d225d0ffe10582b705321be49118407225d09360e9820b009609341c2867b24460ffc7ef82cb01621d2438782d98a9a1112126c20b224a491c7ef82af04ce23e2095c09d041601e409581b5049a0b64787424d8dbe311c0d5900c833718dc17d412b813a082c043824d039e04ac7878eb7069e4a340458371053a3b540fe86fb23ea01848aa927b0336113c2aa8f2303d60352095c12b188e3dba095c09d00f2012c23e8a81039e311c025820b1f4203fc0958673053104ae37c86fb0d621b5c12781fb201a0e04095447d988e012c7e2874d080f098c03e424d80f202741058087039e09347878eb7069e022c14e86f923ea46a493d8345089e3b5403080d503d63c8c22a84631e423c9431c8a40849b082c12681b1248e0abc025807d04160a6437c922304c644ba1ffc267225d09367b78619069e013414e86f923520d145408f4c825306c492380ad00a606cc7634127880e0a7204ec0791fc6409c03f8ef516b23d94093847d039e06d406c8039010a1b7c7fb809d018e03dc81d812900e21a24345868f0f06480c36b809908fe07f2094c0d9007204a41fa83f31f3240c481a80ff00ba0e7412683c90d2a10ac04c409da04e01e47f1807f1dea2d647b281b501b2073c01c8085013a1a24345868f0f06480c36b844f013207f4215857b08fe129481d409d88fa073c0da80d900720214037809d04c640fc17c82af0d5e025c00786950d360ffc3c186d70332118c23081fd0a3a40f481a857b218e1a847dd447d839e06d406c8039010a0e040fd86d50da61b5c90c920300e20264376842b089e11f481d80f70c76129a04ec09d00dd09361ff8c44824f01fc77a8b591eca036401c90271fc601e4816834f18921b7c0cb8c4f1fee1a543448263012e026403882af024e3e64094903b01ee1a5c1c082f8825301641fa886f2061049e0cb86ad01fe0934093812904060c541db824500ba40c2624cfe316b206d47b24b5980fe3bd472d807901de312413a8ff7224a01545ac4c4980f203bc045807f1dea3f8c72d902701c23134627902d189200f401d8ff71f3229a48924c4981c2073c042806f0d1248648b98c4900c207a48bf4c518a921992627c1970d1201bc00180050809065e1a783ff243a065c007829c989b038407781b1036644947cc8ff700a602b4157885e9893157c7dd4197869e07640cb41b786fe0c3c1b2407f80f2409c03f8f65036e3f8a34cc6990d361ac436b8127067607ea623c34f070a1a5a622c175032d01fe03f826300f22f26079804b00f92d462f6865104260c8c125407f9fc6409c03f8f6500f206de0db80db036a1b7a03fc079204e2d4403f4bc3888619925a8ce5b173a2d447fb4b9d809603cc5b0d12516b30b2c84380b096a32d4415cc047057203025a8c1831f312a0e0f690b494a7050c0a581090641290631486271463164c2f64697839e1a5a474c39707b11ace02086b2836f06ac7fb417586960dfa095c28722f901fe07983a080f305d47f3807900fe05ec783407f82ce01fc06b817710023e7a03fc167208649a40db407982ea3f9c821902900f22a0c783807f0e9a3f0c070812b1ed60b0601c8a38825703840e781e9010a04ac078905d14823e7c082817f02ca0b048bd412b811603840e781e900c20214095905911d21e0c344806f00ee294c1f9905c8257022c07081cf010a28c482e8a53158e01bc830868902561e0a518c0e1039e0214518917a9633169c8fb91d90dde1cbc2fe8616825702fc2318a5320be01bc09586890b46458c8ec4ac783d201849274a8382ea40a47f38a8304c6099c803804f0e1e417403e911501922c642298ac720b12c6607481cf010a478c8d4879903023f0a563c45720c216e431583e7075217b2541c1752052410c7f3874d1f862a0c06b80db1ed6012c543c18122d12a162d183e6950740a47f3874d1f8606047f386b7036f3dac0da81b70dbe43448034a07809e01f2359c2b7018106de026804f1f3e401c0db86de8583114c22a90590a0e417a127c0470636049a0bac079049e1acc0ba82c1111705ec77f42c781ba0f2a160c16704d63f9404280e7039e05dc0b88f9d1f82) (q (ReplayFast.packedGroup 6 0x11e23383e68073005403c80391db6025c71a804b008e03a45e18fec808f012c15c8e35173a3f7c7c4804701ae030415781b6812f036c7ad4039802a027403c8039012e05d401d82ab009a035c540829482eb025c0ba82ba858303a479042bb8dfa014c0748bc31e4105d602980d705722a040ba42b981ae101a0bac05301d226242218896812f05d401d80d70c32025c15582950d36036c15c8f6085570aa406d8267141d0aa606d80e91eed0a5606d892082eb02ec06b808b02ea03a4790824f0e9a3b54143c1e9158e175c7928b191e35093e1318267252e3b9a0dbc04b0a2105d602580d701ff0a3403e4039802a027401c82a902e900ee06d8eb6807300e404e820b002a00ec1438f0e8077014c06b82a9080e1d345408fc4807302741058015016e035c03c8039007606dc1548fa101fe03a483381ab201a099c025820b008e030412782af0d5a02c48b18671088247641ca90630b46423c1cb9064850f0d3c14e86fb253209361c287b8836f025c07f840502eb036c7b7409781b63cf201dcf0f05563b1a01cc1b10072186489281b304ce3e4a01cc20b007600e2020c20b1e1e00ee1a79253053900e60d98fa0802b027403c8041012e05d413781b7002a3d9c01c806f0d16480c14a401580763e747358a69002906de7f281b1002a06d47b3401580763e741378fe51cd603bc00a9125015a02bc7ff82af040a00f496c86890d1645cc36e879904623f0418a810518a2052201dcfe504de00ec037868922e61e647e081e9036e22220bac09700823f9404e8079208a09bc0ec81751ece00e4037868b240606d414a417584de02e47ff912503620e1435281fb000a23d436a40b9840a4b642798252812f010404e80791dfe025c77f80f302ea0a3405c82f905a60c140c1804f1fca3d9c0da868c81733f947b3828d01e60e040e781b503f61b5435891a90f323f0405c869b1f3a010c7ff41fd88ea0f9a0bac17517923bfa0cbc307064105d61468efe812f099c04b41418c2a0dca04bc1ab1ffd010e07f824e8083027403c80410086025c0a08f5b04de05d20bec0f725b505d601c820b00de1a2490e82bb0531050613780970042224c34492d900de3f7c01d912514d23e2204bc1cf012d04a623983ec812f09bc094820b012e0a6415788b1004201bc0a08037007e00e401d8f711e7a0a2412480330796137c3324141a5b201bc01c8f60825309bc45881288257018453f412984de4b64077802100de00dc5b0808b032e01840f48390808701040218079013a04a413782c11eb504a67f481d31fd209bc077820b070a44bc37386eb174647d436b8691053207ec03782af036200dc0564043808202740438079008603bc07b81cf02523dbc833803904de1d34095806f1f8a3e84344810502fe4a1c3c1845520d1026601c83f5086a01c48cb80988253073c105834f053a09bc04b40438082027413781cf00f20274020820b010e010c04b829d069e3dbc01c806f0d121a2c347878324061b5c22781b5013207f4215857b08fe419c31d84a8812f021c37c91f52432488c93d806f00ee4764227803f00720f442d18f710ae63dca021c079013a010409480970256010c7d0412b807628e2094c20b010e0d3c627829d03621be48fa91252432488c93d92d900de01dc8ec844f007e0f442d190130ae6406204bc2af0596217c8064043804229aa020c09d00f204ac0208edb0252025c7d68043017e07a4079805f03aa3fbc14680b902ea035485a84731fe23fac2d391f723b20abc377855505f5010e07981e900be082c1b88893089e1b6c06a80190052022c7ad80431fbe0a1c05c817480871acc15b80430dbe3e2411881b102fa0c540a041759f12022c7ad81c303721ffa04bc0970253099c0d58fde812f0744079805f0416021c04b8129225e1b9c3758ba323ea430c36b884b0532054c0fe82af0ab20be47f7828703da3f7c1c882b701163d6a094c3810251025e079820b036205d47ad824d03723e24026912f07fe1b9c7ef91f5050e025a126c38108f905d610588fb248d010610580870082031c06480f301de03dc75b8f21036a073c126867324f647d40ba829c8ce7115c2298f251e3616e433d424d81e603dc79080c9010e0e0417b81fb0da21e0c22b84531e4a3c6c2dc8628825307ec8bb86d48083082c0438041049a3b5403081e9039e19cc13182671dce1a5c75b81b5025207ec1c082f905fe0abc31b863b05323c9479091f508ae49ea094c0870da61b448fa81290f051a5e045917d224a03541c081b1229519ce02081cf049a3b540f480610ce63adc0da86968ce7073c33946998a8e19922aac72f0c5a185a126c20b010e075c3cc874d0d6a430c13191f50dda04a614c82af05f618dc31d8f2508ae3c8204bc24d05f101060948555036a1a8413180b9039e1b7c0d58263010e3e4c07f80410d32025c15782fb05f218dc31d8381204240740fd8457228d1a860e786968d370a1c02780b90d1b070c5a889fc8aab021c0e781b50dbe15540f6868d1f6e3f543a4870f1f923f4c022843508aa204a346c1ab0202021c80f879910d228b48b9913c8aab06d436f855504c6017c3468695803201f2346c1cf0416021c06a844f0f0649ec36891f50d2915560d581978e9a3eda094c129032e15540cb81cf0d1a1a5e0f4912f0dd61b5c0fd81b78702) (ReplayFast.packedGroup 6 0x34da534c1c70582041c8804a599a7617fc6d44a4188e2177c1d6842286a7061c1a9480b90162904499812114b9290608e81231375202e4bd8a27023e30123e4c7c90fc6048c3ea48039482200c090880a9483047c08e8874947301840b2802901a928c6031826100560352516c6610cc9283e2a3858493fb071c0e28053016127a620d844a9313155c290492581560b42491c091011e28c2490c23d059903060608072921f243c7a7842d1e95243e21884331f95241e31a84aa901b151440648f98122022c016801911f123fe3c38761099923ee2a6844891f30f2c22548058116023440248f7836a3cba477c8ef044a08b442248ef9046089c43f480d8122022c24d8448900b151c0e347d78122023429e88ee8ec71d8c40287d702461f92402c11f023a21da3b1c7cb100a048440647158e2a1d8a47ac08b011e02347a88fdb05663f72477c4b70a6d16ce2d9865491c3022c04782ef05a1230e46185f90be62492461c9130be22462458c71f0d2122ae0d58392912f155c29148958122023425e8536911b0854130488b9036053a13dc27b08512226106827b04c121be5808af307722b8231fc63f0c8213b210dc21b043a1952434c0871095219e106827f04c1217e10286708203040420045258846322c29f852490bb022422d8782902707848f1423184d20814118466b8cae19aa408c47507d5200631d8467094d1fce162820f05451eae218842d1e711bfe39786fe8f0b01640a340fd81fa0404796477580ba00d23b9c5950ca91d760648626840f081c15882988e93032439cc261003a01f2370c63305c91b7e27d847307d50f3623683cc8db707448d681528db303bc05846d386ee0c3c1af46cf8a9a02ac0e546cd99021ac2365c4b1099d1ac625886b08d671e043e246b1a266133c3ae87c08d4f150c3324525897a14ca0a5c107034d05160a5801b0289137e29286cd0106137c408808503761e043b6876112461ac448381f30fe6145c28986a711c11ac626f88110a2a1464470811f0fe5149629288e10f8a137c408808501061ac448385190a1e1fcc477811f096206ec87684ce8d63137c4088923010a020c35881f7037622ac08f87f30a261b4a358c4df1022248c36586cf0eba1da43c281f30fe6144c353c8ef0ab612c486c86b30afd149626f88110a2a145c48381f30fe5137e35788f71246021404486b11156137c48385250eea1f1435388e10a1a1b4e47786c9990244ca353c9230112021429287730eba12cc26686a711851ace491865909da0fbc46144df8d5e23dc35888ab12460214044850f0a2a23bc47086590ac2137c3ba87c5190219b2358c923010a022435889070a1e145447788e10cb212c42b084df0ee61dd43b487c509de19b40a6836906d6223418783328d63248c04280890aae14943b987710eba1da43be857f03f21fcc28b851311c2230c47784b321b219641f784ec8d5f197c356c5410cc90f361d283e6878b0f1400f83cc8d4f0eec48746a386120d92350c4b10eb6133234dc65f0cc91a5e32e86648d1b05742844639860e18e2339c307064918e60ae83328c370a7c1b246198a7e106c29846158eb6156c2dfc77d0afd14962ab85248b5b43ec3b9456d85ea0e4a2b1c23d032d156623d857e8aab0bbc1c9435786ae48343644527853e17a2288c29f06bd137e259852686ab1cf48ef8ba306aa478a254c08908ba1e0a23fc54d21ba035423ec08b038d110e29f8536888316b43c786aa880f37e4645839f21551016901873687ff039406c80e31ed90f461ed861b00e50ea627587ad218a05521d3c38706dd0e862c985e687230e1c425837506dd0b062a381ca855700fc1f883db0c3601c201dc0e100750aa62b684bd0a610a1e0f1810d034d093e295872c83ff18dc17e40ff81e6014407f412783ba053a04dc24704920c2c191407981be011421a809a8087069c89a81150a610106158820711fd005603c80150082010c445407f8d1201ca021c16701e605dc4008f9c808307fc07081ff01ae00540b380411db6036c1d08f5a808307fc05d80d700fe005403c8043024e0aa402080db02e23adc1278ed501160a1a154c1ff01ae00540b38800824f0aac06b816722d2012c06d8126808707fc00a816700f20aa402182c085530aa406b816707420aaa0ffc01502f607fa15dc59b0d450a562df865483ff01fc1058087002a059c03c82951db6073c15581ff01ee01040b88ed5020a07a494381651e4613fc78d845f24f6212c8fa8ba3053244bc91382af04c63c9431c82fa8573152c33241ff839e082c04381671e420ae478781711daa04140f4928702ca3c8c27184550afa49ec42587830dda47d45d186d10eee0a7489785630682063c0ff42b9839e082c0b3817508aa114c7918f1b05723b5408281eb0a0e059215cc20b069e0a7437d9299020210140f887b8855705dc763429580f203cc00a816710020a540bb8f88852b059c18280f313d2186409386df02ee3e4a093c1771e7901061058f0f00820d3c0ec8341024d01fe00a807f02f63bd20dbc3a9074e19520bac087069e219a021c0f3100100e62a28444802b005401c804301c23bfa060c4f304a9027642e8344808700e400a809d00f2010c074904b01b63d9c0258e6b1785010e7f28f9d035606cc7ff80430d5a458c04bc267224500e600a80e10071)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14be08a852f2201235e0bd909091a711bc2968574918f231c4698a030452284a469c225044e289a463c9ed13f608b44f748bb8c92193c14188ada1fa0982454c0570159228e0289168914303cc627489f803e0f9244ec5a704a922662a681ca8d03018434083f107e63f2a441c54909c122061f78f2690fb12cc2664861840a218243ac52d0351160e2c1866490d335dc944886890e343141f0486d83be317a432c53f08911a06030805f1da20fbc76b44938d02124a431c60d0b5502e613480b890c3099489c484fa21e1b9237ec4dd118101a603486fc908f3c842198eb88c7f18fc2d548418e76477c86191e300120542419c1d11e55200e0dc81b31eb11fee20d85e68fc702ac226410183ae04023f0c14903091f663ec8ea9036a3af23ecc1b903663aaa03ac0750fc21fec3ec85cf1006209c3f18871067a220c245887a8fc7144c28b87d90b9a1fec0318061066a211c18087e311b2239c4808905096221023f1c5130a2e01d43fd87d90b9e173424588e3122a247c47887e318ee0eec2c4878d10130c6c2d048039142122c45647d98ff61f8403a8065004e005c01288330fb2145c2898809109e228444e889f0916209c45685c90796228c125880311520eec1e99010909f1f843ec833b108f144c28b87fb00ea018c0308827066a21ec43a88790602122c25888830b9221f444088418b122242419c1670fb3209c3ec48098ff601d43e6883d1066144c4278841106e211c1dd84b118e243c23fdc8270fc222643f8c5cf18ad0f46009800507a11f8e030805f0ec21b2c08c81848fc3202403a806500be1f8c28685170fd61f7424287fb0fc215242e48c6d18cd1f8e3f18023002e1fc441381468fe320243f1811900ea315463e8027002e0f2c06880cf00ca017c28987f10b92231c4718915090a0eec46986f50cca14fc2b88f1707e641b23f8c5130fc6046443088bb121a23ac3f888da90c3315443188c70aaa180443048638fc6144c08c807518aa009c00b83cb00ca017c012886511be235c47183d30b9e1554419824910c6089c80883f51dc9219663b83bb09a61d643b2855510da180443284b121e121b6300886c98fb1fac45c88d91202242428983bb0b92239c48284b121e243942684c5580ea31542fc890098ab122c62a4c77923e23c43f8c4b121e2439436547e380c2017c3f18185101201d443887cd04de1fc2438c5cf0ff61f723f8c07500ca018c01380170fba0fcc1fa83cb205d1f8e404806100be1f8c0c287dc8fc7202403a806500c6017c013801710e21f8c3fd85cf0b921f343f883cb0fda0eec7888ef104d6169c78186371e3121c6289887101a2033c02f8027002e15dc1e58f1690e301d406880cf00ca017c1f785771e39202603a806500c2017c011801702ce209c404814710e22304639817918ee0fbc0b68ed298ef018402f816d1da131ce0328c7318eb0fcc1fa8fa298e7019402f8c5d9d8a0fbc76148b580c2017c63048718046059c00b814700c2017c45a8873024205ec62e4809a23e01d406880cf0a1a15dc43888b903e60ae4404487190e2018402f83f307de3b6478b816d09ba3b2a633c6f70cc9213e2e685c9109d318e0b88ed09183009c00b83ca90e30194030805f1e3a05cc7e847fb8fd6122c3fd484f905a122c42742ab872e0aaa401c8710452228a03ac0751182200a630c17b02ee31760b88eba98b7096442d81549183034406788c10ae9241e32f80d1018a3182460c65f01a203146308c689043136c332480380ea200c06880c518d212ac31d85cf07262084137806100be22c60b88ed89007018c030805f1df205cc7de407580ea018c03088030a261fac3fe86570afe1dec83f866d06d20cda401c07501a2033c032806300be15dc40185cf1162410477c90390c7640ac13b8c62916301d406780d10aee200c2e785a31162241c31d88c118ba316c28b87cc9183168c636851718b522c6032805f1e4e41cc1378c629007168c06880c500ca018c2558629208241cc2d3907480eb01d43f885c918cd01d606880cf018a0194031806100be009c00b85170a2615dc40184ab1e4e4104839826f066e0cd418783cb06fe41bc1c0803f07e20d2445880749007009c00b80250b9e172442388c111be24341e588270776092c4408229202d1c9e33687270f891f2640187c898e343942664c6f8a7a1992636c7f10fba0f4c3f3482780c601841838334904320f40fc88268fb31f646368827067a2082636c341067e21c23ecc7d50f9a0cec3ec4c6980c2017c0bd81711dad319e3fd85f90fd9318e41b83d31059318687984a498b7009c00b83cb00be316c63088df121a211c1dd826b04de3c0a630c05f18c2169c1e9883704d609bc7864c6198ba20dc419884109620eec87883f70e8a1daa62ec06500be09ac1378f0498b7019402f882d118209ac1378f0d0b4e3c1262bc8c718ab17e445d48918cb622448784c53896243c42bf87650ef522664168899067621ca483c0d1018a241a627c28d0101142e347873b07e6142a1d3c1d3074d31361c1826b05c93126156830f06c1311e1028254988b41ec3aa4bc980a244525e1d0bd07cd2e762de886696c303243154b59873e10825a8c1d3070a4522295c52b22012c6628f819c9503077c425416983ba05a253fc4bf075a1952154c53f08260aa2535c5f50be6) (ReplayFast.packedGroup 6 0x71c08387849d1f016c0a344a5818a03442524e8d897e0eba745c20d0e213a1e0e581c7025e3a1a3b9c3070ee53a262a8866c9d0f023401a4e799ec2401c1598ffe909f024473c46e98dd201ec42786c49d0b11a42bb4e8381860be259ac665166a071a201c4030a693a060f181649cff032417c4e7d83ca440273dd11f038e072c0468baf020e491402d807b1cf30e7c01a484f8cba0a944274c8d8bb60a625d7c033005e197c8808baf01a6323403d4e778ca60c8a73ac335066207a40b2449d818e1272739c2610e21383670685369ce311cc1f34e6f89d60402736c307066139ae784905707e2416a72fce5f0ca939a619a8e6782221952732c0c706fd398e15185ec9cc304bc01a430d86160c3401a4e5f8622397a5dcc4f90ca92ec65dc8bb10aa62e9a72fc313006923f623484a4833f067c0e248f3921623f42a988f29c6b1304189865493a712d42b090f091f702ac47d49cb867a2aea4e1ce35139615844e149c993a6154c4e44e5d8212042c32a4e5b86260cc24d0c33b067e268272cc54d0895395e32e90869cab082c0ba4e5386d619aa208c061019e0dfc19b4407a166101c20890b69ca33f2c76883f31f8d358625984b11ac12c2e2588b0a9c9f12cc2588cb88cd319647228668893b03242bc4497893a125c06a4e4b8c022cfa471c6550b2b165447145978b2e00d2724c6011689391e01982489c8b321c2774e438c022d0a6f3c4bf0ee528160758a0496df18045b74b758c02379c5ba47818c021e025cbc22d172d39061de83bb19dd33ae1de8cea9c7f0cec5904ceb877633aa58ec659096a158458e866c815302a444c4e3b8ece13ba54cc22915312e5e5cb8b4e9c7301642144bbd977a17c42fb85f3177d38de2ab855b1ac101ae2ab806a9c6b155c2ad89c09c67331c19e89cc9c63337419e89e29c5f0cf449c4e2d9b9e2e2a715c227127538a619e89e0875b11c41d64e278066131a712ccaf16020d044dd4e23993626a41a08ae89c4306dc1f64e1f838a071c02981469c3b03242bb4df988de37e270dc4bf0ca938662328df88c2b185486c4e178ab6371267fc65719fd385623784229c270edc86c46718ce21ccc1df48978966225a706c46f0aed1136706844c9c1f059419b4c218912122c5f24c179c1e30842a98c169c1f156c2ab8c0c9c1b10442554e0b81de0bea0e4c08d01160722704c48d16a1381e23a83e4931312cc4c44dada02213ac7da4bc786ee0e3a5decbc70bfa17e45de4bc79b5a18045e34d5d8aae3572702c22d04522a6a2cbc5970ca9378e2a58a2c86cb0c3c6f1810706c9380e1148a9e953308b454c4e018ac235926ffc65106bd37f629e84b700ba01642704dfb845a08a45474df78242133a6f8c3bb0999379e2f98df09bc70c3c1b28de3035136ee4308f309b2b379c3c64b9784522a92153c30f0da60ddc15383308c23156c334458b8b1618446ca47818be62e5a3b6c7810eda1d8432c84b10ab636ea322c6450639256619f89589beb0cec54e4df3a1c60e4a6f8c5f716e137ae6f58def969618046174deb8be617dc5a34b8b9bd62e2a69ac30f06ee0d825c5cd350c0217fc5c54d35977a180c69a4ded8a7619926f5c5f50be617dc5c44de988ca16126f3c76109a537966178bfb8bfe2fea6f1c30f1bc30df41af4ddf88ca12aa6eec1f703e227526becd7d148924d60fb89349abb156c6ae4dd7a202071a6eac031003e051a6c2c6111b09345e68f85f91a2d374e25f80349ba311ec3d14dcf8a9a28b26e6c545093616126e5c7610f1910ee21d86649b930ccc6e3c1e3021a06a2322c645099d371632b860d0cd1370e17483929aa335446ab4dc181ee0bfa6a8c60d1aa136fe330830f0ca936f630486111aa536ee26684ed07de15fa6dac4c10ca926264c490e9099936ce0918121125d0eb664583ad075619526aaccdb06762cb2303c6071aa936561e985aa9b270dac6354d91877643626c7c3e50b8d36362f88d4c8cd718343354d838bf230a26bfc2c5071535f60f989989aef17cc6594d73842a0ab269ec5f10be629ea34dc53f0d3534ee2f885f31b390d5e2f885f31a9906ee1818357037530ee61d8c2f0be230c261dc5f90be630ea534c54714d105d60ec817490c7195c431450b81ca142a58cc26f25cd1b8607586e093d3039c8b343a983be0ea215fc0e5057d247e0ed8b18900314fc4f44231807a08c206fc0f71001026606f80988f6703a43d948f981ce4aba3d8c45d0f611ebe22c87ae834715040d148df80ba247a469c45111bd21d60f388d28fc7079c43a47a38a9a1f8a3cbc54511f11096079842481b303643d1402180421e5a45dc65f0cc206b4018865d226a034c64581e500f514ae0f3852a81db16dc45d404b809603b2127c1e7049d342602e83c899cf169c8cf41a3834614d251bc473146d33361878330999300bc00d824a8d531aa4000800d0cf933161e8825489e7095c279806e991f206c0384c898ca60cd263ec0f1016531de158842e98e311c42f1862498cf07b42ba4a6b94d6319c2fd85f91a69319e5358dad0bfe34f2535c5f114d5317e07982fe98af0d9416290d698ab2fbc6798123149d313e09186b093df0ef41dd8ade8a570454295491f85120b1448ac20f0491243625b8532886f037c22b843691c7165c01a48df873210b420448db8b7207f2153c215054d)) (q (ReplayFast.packedGroup 6 0x2ea48b1800113b53f56132826d1e5e3aa47e8870f1e7d3f4613585a707121b8486582569f9b0fcc6734fcb88b2114c79e8f3f012210f2211c6170856174c2114e1583aa3d02060c00100160302684d2c11e5522160e881cf1e563cb444c888496b33764332479b88a634243cd874723be1d441ed860b072e10ac5ac8f389a1318cc07584530c2e174c68483db23be1d5424a857b10ea28ba684cdd9072a385487990b696b32d642968a2f839e3cb2502c39b1e7a0e5c79c8011001a0e5431980eb08a64ba4376884b145e1d5c3979155251210ac24a857b0bea185c2d185a71e623f2c7a08b5910ea14747968d09033a3cbc1a582071e661cd444682af04c628127e5c6330f653f1e13e84289f8b3cd47e1c0eb04c60fcc6738f310c66114c13f8f2f007a01cc34886930e161d5c17086030c151a16319826301d60a141458f311e5e169c62392230e0e1a127e0c1ab1f7b099c7974fbb8b4e0e5c23083e09f6f02840e54fb3864243847d6c059028530b666b8c2d067a27727a4c9631e8b180c4d9495d8bfe257227bc4f70ca9140628090fc9417038490a42b794160adc1588f4894173d141598fb294073eb47db8a0b0242280a7dbc11d023e2cfa7d6c95f1256048c4ab4fab8f563e9a622cc451f5610cc79f4c45886a10b479e449181ca31142484fa382de054a750c4751d42171401983ec9f43118c3c14753885a12442ed87531c7a102a7cfc26f00ed124621684909f3b014403e4f99911a22241694f93911a0b4a7c4cf931f1116b625985ad0a413e4e7c981f903e627c27c9cad303e227e27c4c94b127e07dc4944f878226069a5b3c60116cd3e165538dfb15a933fe32c8cfe9f071464289856e839304f42a581c89f03248c4614f098116023c1694efb82ca0cca201c65f019a032c048808d08053ac615b82b31f1923de47b8f808317033406587d70a2a14342b841898312062c8a1480390063c22757ceaf1df63ab41588eb09df70acc15b8ee08d2b030c34a4edf8122023c2f64ebb85a60bf2351c08f011a1a8a757ceaf1dbe0af477d44438062130c2218ebb0a613df605582ef22b2421a7add0bf21f201647ad4f77911a03b42f44f6f8b8e1c842f34f6d8c022e927b5c60115153d9e2be81d504013d960bc8275063624ea702cab11846089c5a244399c0a2ecc1128b2081e310e40788465094d34a62fc89be93b71a240374733a2a61cca4e4c5f90bf634a24e1c9c31392276a745c0eb1d153d862c985e89eb70a7c15082489eb3152434b4f5785d60b527aac5c7065219527a9c4fb0e41312e2fc89d88347106c0d1429396e6337c1498c4a9dab3b441398ed49e9f197c6374e458cb239143364f4ba1b212c48734f278c6e31c2270c54b09c100e624d80389e4b06e40d98f5299cf11846734f2383a603a49744f1b88ce0faa6c9ccc11b2635e2788c1b303723d5a784cf091e753c1e7838f309e1f0a047554f0d836a3e12784c1b51f0d3c1e0da8f829dff176c4624ed1807a3b4277ac03d00e13b9e136867c9db707941ae804296b311bc5ac4ed98b76098276bc21b05453b5696982de9da309cc0374ec78bfa17e45c04ec3818e034c2534ebd8d82199275dc1e7034d3aae197838a9d4f021c0428f549d1744a437043a39e6a3cbc1d18f329d0303cc1c94e7383a24bd40a74dad810e0ac48954c6981ea0202493c10d1d01243623683a507d9242e123842912130c1c02c8322920f00340099138920b118c30e49018836110a248c451092123f61868035025a0c8a479c11f09a523c61838e8b1ce5239e09e90e091cb0dec1c547c38f1e1f0a46cc05d109d182e075860a848b091487c82a2887b03d402f81ed0879232622c839b07b1087615282a3043a179a442c10d0fc521e607a858111f9215629e890c907b1d6c3a1483781c601ca356c02700ea1fac42a888500ea217c01388790d5a20f419f8837120e173c46c88f08d5b447c01180170d59221645a88c890ab2324013807510be156c44287eb067e21542e78907124e23662458c68919301d435588c9223e008c00b885f0d5b145c356814891931aac030805f03091aae013883d00e9104603186ab1b7e104245cc4b109d921ee07081fb243601c242fc02711e6156c2ab88e4907b1ff42ad87e68fd722dc2ad88c88dfb048c26946ab80c60184273c651066901fe01e885f00fd009e03a855110f620f4032806300c2009c2e78335121217343298301120a240445c85090b12239c32d83d309ce1aac3c788631215009e37e87eb10f620f406880c500ca018402f8027002e173c46c88b909563f3c76983f51f8e145c1e546fd90f620f406880c500ca018402f85cf117212ac46c8fcf1da60fd40bc8fc70dfa3df246cc87b107a173c06880c5095622e42e68905004e005c34083d307961434473487b80ea1544131806500c601840138017004a209c43d824b12020cd4114833f1172194c3f585090a2e239c46c83cb077636b2752c4eb0a153a8e293829f1bfd3a862e282609d3f43841254e59815639625d7c661175d0e460e983909d3b0fd401f80708cfb1bac347806f000a0952285c16f0a160fcc86187a70022000c33e4101810a040274dc23d0641148e0c785229d3308f485f4e97855a0b4a6bfc6d306ee35fa74ac5e90e6a171a23ec08d08f93a4e0b083349d23055c19a47858396) (q (ReplayFast.packedGroup 6 0x3fc079807d1e723f2c00e839704c2168c1788f3f087a3d04275852f90e2054a178c0ed1bb20ca432a80ff1e720e5c7e580f30d2a05c40e8805f048a0fbc79e83db0e76430c0a9814f0a5e13ac07e8c5f05f23d040f3846f05e102760b881d1013a3cfc22980e9209a3cc482b826304e23cd407f80f300fa3ce400e839707de09842d183db0e764a0c861871b1e45415e0b8845301d20e1482a90570d761c7e38f8348a0af07440a780090dd94156074817103a2430c36b8153029e07ec27580fb01fa06c47a087e320a3091479e504d840a099c12986eb2446430c825d1e30e3700240a7409d82e207448238f31040a099c129809d0dd63cb4861815309c613ac1a1cf4103ce160474241bb81ce0e1410f817103a20abc166842f05221c1c381870923521c6c39286d70f320d0c1b781bb03f541261a4871d0e11411e1c28369043e07443398285111e0e2c79a8271154e20a410f8f8515aa08b416691a7111a11842dd8f42a08b0f3479e504383ba316c8f192112446003c12c4c5b8012002c62d503f83a2074c81ecf2b20770cbc79b4e67821e399a703c0f71e7e1144229845508ae3cf479d8f411e860e942838e069deb03cc754803d01ee3cfc06b81d102de40d47988ef508a2114c81c8f3d1e760984486826309c601bc40d8fa29deb035c0798ea9206a3cc40438ef51e7640ec13082630f793bd60798ea902de074404380f71e7e035c1f991831de940ee01980c907cd40e66ec845108a6115479e8f3b1e821404486503583a22c62818c283050a3f14754502d88aa4272815cb191e6140a62e982ac9f7b138c7de90278e1e025c7974fbd8dd6430c0a94a0784c603d45038fbca04316f43a483e68cf7168c33d501f80be03cc06a501d87e6160479f50198f06002c129487b810a0004796836f10f6404e1a58fff8362069a7e1c0d7018a01dc77a807104de3cbc01b8f31041a213a469c067030a36ec0ae816701ee3cfc06b80c90f560ed479d92cf07e64a0c34980771dea01c4131826f1e5e00dc7e18f308f5703dc79f80d70192031c79c87ab1d3a0fd434486930e621d5c469848f0a3a15ec2be85711e81001679a827700ce03e40b380d711ae3b4401b80051e5e3f6c89c8f31041a09fc74f4c49865e3cdc1968dbb02ae056403081671bb2024423880d501ae28141d68f32940b0e140e980870dda2d4494c81b10f720dbc796834b034d0eb610a85e3075a28146244feb810e478a34fc27707060b8c34f868e9f8f174c1d14dbb83023aa405d844f02ba059c6dd8f3f08a6114422b8f3b1e7a3d0c1da890d1e72168c2e28e9d1e621a24137916304ad36ee0c08ea90176113c0ae815902ce13cc79d845f1b763d02279cdd9076a3c6c1f28f390b4606dc01f832d1e6209bc2794e8b88d636ee2c0857695bf1c8479e4a179e7a024406a47b38fc63cb23bac27701da3cd2342c0dd0ee90b8e0318dd91da201bc7978037041a00fc01a80dd1e710916228808901d209141f788a31e723d0402880ff1e6a1d448f1878324f6477c36887031c7a1a14806848b07120b94171826b04e20abc7988fc71e5d1d460e681d1039e3cac796818109fa04340b2424581d2114404487511e6a09148f181d503a2073c7a08f2b1e5a04340c092868ea322843a881d11fed1d46074839b08a202243a891e507b51d4623d83fd01fe111c3d580f3051a168c8db807d15be3cbc00e826704c23cc2204c18111410916228839b23be0f6c2d180e9011209147a081d50afa1e0c3a887b31ffe18b431980c90c523d0a122c4510736477c1ed85a32446017c20481d303a2073c79b8f2b1e5a02341978f310b4e025c1358253225e3d0c79782031e6629b4541804f051609141ae85551cc91026228839b23be0f6c2d188c909c603a4044878324f61b443818e3d142e3cbc91991b7201a031c064857b07123fac2b88f310a3a09ac204848905c9285e044845101d21e0c381839b23be0f6c2d1838904e23a2c17290131e851a1622880890e0648cc7978dbb1e764064342857b1792020479c80c701920fbc46988c90a3a285a6ddc6df0b4616f46dd5019a4663cbc22880890ea21c0c3428bc91e721eac1f7848e8d0b098c14286851e623d0c1c4886105ca168c809c62d14d9228e04483ef1e7203fc79a80e908a607542be87830da2404c80680c91145404e2be81d501120fbc79c80ff1e6a014407484530da21c0c80691152466098c14286851e5e3cc47a18205071244e417285a30c5a18a2075c45301d6032423b84711e823cf404481d50afa1e0c8f186d10ea2477c7ff83ef1e72228c806c167200f0e241004fff88a6123c46487ab09d6228c7fbc1811e553fc679a827301d63f14319888d05c20ac4799479b8f3612527f7cdd9003a00cc10c821709ee0f94064807c9fdb3cac7998fcb00fa035c0798f35071207441388dac9fd7083413e82609f97117c7e58f409fd309947dd85a70e7a2e8c6234fe791423cd27f2c0e500e53f0e1068e9e8d0b1a147e18ea8940b14a451682ac8f370fcc2308191259e0f7c5028f3d0aba1e6c7a046ff85321bfc30b452f86f60ddc29781d102e203f40a74fe387323e7479c47f787021fdc7968fdf810a2ea23fbcfdd1e660d743fb4fdd810e470a7edc1cd03aa07447a08f2b08d2160427e85769faf021c0448f331e7a119470849db84ae) (ReplayFast.packedGroup 6 0x34c1f383cd073a3cf479c8089007e09bc8754189816e3cc40678f3f01d208ac75483f308a649542d38f43019e3cfc0c48f2b01d2078c7968085039a07ac7a0822b1d520fcc816862d01a60b9e2d186288457033c79f81891e5603a422981e31e5a02140e691e324460604115428187de23a20c4c0cf1e7e114c0e680e9031213ac7a081e71e5a03f404291e32356488c0b3816f1d5208ae05b8f31018e19fc0408f2f04c6448a0c4c0cf1e7e03a422981891e6e07947968171020106260678f3f08a603a42858ea9018e46dc04e8f2e82bf007c8b440cf9bb2057c79a80e7019d057e06980c70c7612ac8418ec2819f033c754870f1e5e057c0b88f2b03d2078c0f581891e6e3cb47a09223010a0884409415f85ce3d04110822b010a002479681e31e560a040af42e785ce07ac79542e783ce3cb40f68f37068a0a0642d82808443117c1108f3a850302dc79880cf204e3aa2115c0cf1d521c3c79781cd10962e8c0c4c0b7012e3cc20afc1cd029d033e0678f3703d207940af8f2b1e5a062486187988313033c79b81ed1e82079407081891e7608847968085039a1bb2110c46308b606ee7a181bb1e7906260678f3703ca3cb404280e103da3d040f48f2b02be117c73740cf839a034c06381891e56078c0f58f2d1e820214070817b019e3cd431d838504421b44100857b095508860e6885d0f063cf4231845f1e863cec0ddc3a511b5033e0bd81891e5603840f18f2d010a07ac7a080b71e62073406980c704da0e1c06782010af612ac0e6862d0c6a23e47a18fa10e05033e0bd81891e5603840f18f2d010a07ac7a080b71e62073436886d70f0619f422f85a3019e3cea0c4c0b71e6207340708b1882bf07a4830414184360ab2067c45b208902de067814102f602da071c0d3018e12aa05bc0cf04fe033c7978c5f016e3aa401e8739039a038c03786890e4a45cc0c4815f1e6d06260f481e520ae3caa0afc0e307063b541b782af0562088205bc0cf04ba0734140827d02be3cbc79580b71e86062435d879902a63cb427181e510223cdc04e8f3a8313033c05b8f431e6a0e240738f2f04ba096c39c83750e16062479b81bb074e31dc110cf3306961cd20c4cf3501a60df4314862b0c5a174c17383a3055e0a8a0afc0cf04fa19cc12e82811e6a0e240738f2f0e7207340698dd903d2078c755832d02c6056479b8f2d038625b44c9892f1c421f6c4cd8f3b07ae0f548d38391044208ac0c440cf887a033c7548159018e0202067c17b019e038439c806f0d1e1c7421e81e91e6e1ce41c28348819f10f406780cb1bb200f401f8f2f1e720834196815f0d0910f677a80c7208e3b647a18f2b1fde10f479d4fef9fde3e4e2de82609db33e4c76c505982e63aa27c9c0c7003a01f477acf2b1d521ce4070816f20b23d0c76c820d042a3cbc799803d00de1a2434891730e163bd479b8c771f253bd60e681e51dea03f40a850599d5205bc7f6905d007a4164797505d82de1ce407081cd20ba01bc004888aa0bb05ec39c81cd01c2461244fc0d3018e227c03e473984c6417482f87391e56031c0ac915b009e3cbc13886131e69417613180c702ce05ec754915b009e3cbc1388fe68e731ce4754817320bd1ce639c8263018e16ec2de8f431e7610f4823c167010110f6230905d1e7e1c3c797843d208e3cda82ec0e920b91ce613180c70e713e4e7c98f34a0c305cc7954fed88c2118c22e8f3b1e823d4c79e47bd89d60f7a05bc0b71fda05bc0a0c2851d5102de1428f3704c63aa40a08001001202dc0b7806f0d1245cc09341419d5205cc7548f3704c605340e680e1050609fc79a818507163cbc1c38ed10f7a4184344899b0e4a05027f6c28503da3d0423181e51e5a03f40e68ea901c23fb2830cea90f7a11842de8f3aa0bf098c754905910e13e4e06385bb1f26066a82ec1cd08c2416c2758f4103ce3cb407e8feca0b7210436d8087001a3ccc1f085a31119416675480e1041a2e744338f3b0b4616ec7a1846105563ce402e8e9ea0af157c7965055858a0bea7f6c08523553d9e1da8f389deb16ec10a8f33041a3cbc2718033005600944478f3b09d63d0454181ed1dea3a2c07c488f88ea0fb2309c32f0c26223c79f461381fe3ce41968dd901da19541978f37070a40fc07486130b7a3d9c1f78f3a8c270a0430982609ecf168c2de85bb1e763d0c229839707b61cec8ef929923c60dcc1b780850cce0d2c796852b1e8131c6444887184ea3cba072c0e502f63d9a1ffc26308f60a14141827f0b763aa479a83ff1e5e00f44388f3b07e63f9434786d70c5211dc7a0817b03aa0e242be820090e300f42dd847b08ea15cc4388f390ba60fd47f28689243a1cc41038f3318e23cf462284510732102a791c63318bf0a0c79a487188ea1892297c09d1e6e168c229852f1e6205344388f3505020984446801d1fd921c622985a30a5e3cc407481d1071236b479987f7850a2232297c0e902e2017c29785a71e86091479e87f701e63cd41c4809720aa1baa3fbc47101222a0c06a8f4103ca13ac0808f2c8a5f081407481d104aa1bac3fb90548687027479b817103a214bc79880970dd6430c0a9814f09c613ac1a180fc8a5f05c4142843d81ea074434a910700fa10f479c801d1e820e5c13084eb0b4614ba38dc09d1e6e05c40e8826304ce09c434a8f311e6a)))) (q (q (ReplayFast.packedGroup 6 0x164c7a186131ae61184799834f0a72212c1ba824c8a7335cc799801b004600a405b80d701d203548ad8f3f08ca3aa479e87750bb62b121ebc3ed1e760cbc79b8161021a3cb40888023005202dc1eb80d701d2035479f846508d611a479e85391e863d0428f86672142358a1ebc02f04c20fb479d810d1e5a0cbc79b81d9021e04446ec8655010a170c7a183d71e7e114c4258375070a076401787b906de3ccc1a585e105590f5e0868f2d065e3cdc1f68f3b005e09842e18f4304c607640ab8161010a008c01480b708d603541c280f701ea3aac754817b1336264c1eb83d32599170e13181d9010a008c014802f016e118442592e906ea1c2c0f790311e7e170c06a80f71e6a27a41c283a7055e1ee41a582a31e65170e79f846108ca11a479e8f410736147c2ea840e87db0434796832f1e6e043c0888dd90caa0584018802f0b860984447890d07da3d0c79e846708e63cfc7a085391e46147c33385cf1b2d1cde2e186548df3103c1a590288d7b09fc797467d85060982339c35d1e590a5e011802901ea0a5a30ec3f311463aa2309c313021a0cbc1b045c187523caa295c5c10ca9149623885df0a4908660b38164842f14ac6ec8217043213da295c03307d110f60ea902c81bb115c230845d1e7e3cec79e80910bad00460ee80e902de10f406e86892432454c8b98fa3029e138c0048011084a3d0c7508f3b08a606447f585a3111a3cca06ec0e91bb23a7479c80dd00e20fcc79d80ed0b7a13dc1f4443d83ba03a40008007000600f40a78f2f0d7a46a444492830b46064479d85c51e86109622b91e287bf09b441b43d5858a21c21d2c475016e407c00c842487473cc41028f3b113a1bac3778ba321864a0c1d183a51e8213ac7fb43a59e623cec102889d0dd6430c911846102ce07b479f80e903021d448258f2a874711842d383e1001a00441d18f4103da3cfc074875110950e8e0b3886d1fed0d0e07b828d010202dc02f8695249e3d0c07f8f390e1e3cbc1a18f31040a0e8c2eb8f3a874707b47a08a07113a1bbc0c092831e5613ac7dd4343816e017c07b828d0d2a493c7a181ed1e82118c03e801f0e1e3cbc81086131e760d0c795436d83aa0fcc0748461010e1e0c344836d0746169c79888891e5e00f463880728747021c230836d01d2212c5d183f323c231c49138f3086db03a497492830f061a241f980b70b4647840c887bd07be098c0038f2b09c601c40b3816504ea3cbc8708cc8857f0e0407481d51bb50a6e14182fb055e18140768453079e376423782991e7a4b3c39b873d23ea38f43cf83a3074a3ccc2ed87af057e187414d834b06da064c79b8f2d0a563d521d2c46f1e7a4b3c941869307e603a416292d11e5d0e8e44682611e66080c646429981d202dc2d183a31d520fcc1d28f31050622244468a3104c20bec7978f3308ee11bc10182af007a3d0c79e85db05321be490c92c8874b168c2d38a6d1e850e8e05b828d0d2a091479e846f203d07361228f3d08de024405b81cd1e6a03cc33c86371e62169c7a141cd8b460734110c221068b09c4797422190ce09ac79841cd8c5a1d442d1845301d20734797886707123cc417287070e06488c80c41cd8c5a168c1228f3d08a603a402f8221039a3ccc1a28f430b4e1fdc79843458bc62d82110c46f012202dc06a41ed824e3cec23480f50ea21604255870f0c763cbc79a82710c763cd407386351e8611843878f2f0c5a03d402f80b71c223ccc0e6c087056247fa0c4ce111e65056e42083d8824f02dc093839d074a056c0afc01f084a3cd41d28f3d01123cfc22880e70dbe1d442dc85bd1e863cc43198783071209ac907415b88e613ec2c088790ae214fc225412788e628d2067cf2b03a23ef205bc1cd019e3cfc0748127016e3d040f581ed03ce3cac79b8f2d01fa02140af91ab0902056a0afc0b71e82057c75481891e76034c063816722d2007c51a40b782be3aa40678f3f01d2062479d80b71e62073406980c708aa08840b3867f22d23cbc00f83e70b460d144308fe68443033c79f857d08aa03a40e682211e5607a40f18f371e5a021437686d704030e141004221819e3cfc22a815f1d5203a40c48f3b01a608840f28f370746168c1f583cd09c63cf404486da84433cb404280fd019e3cfc22a80e9039a46aa0afc127019e3cfc07481891e7602dc79880d307ea3ce42b983b5146e168c27184ff1e823cac110817b2086040479b81e51e59049e0678f3f024e114479e84551e8206247a98f3a82b70e147394127819e3cfc074815b024e3aa40af8f3703d23cac0b881ed1e8215f40f280fd1e5a02dc79887991ce61aec1c48ba31e6a06ac797820504ce09520afc0cf1e7e03a40ad81271d520d140c48f3b039a034c06386ed0dae0e8c79581eb1e8215f41c2820102ce13fc0af83e4874702dc79880cf1e7e03a41a281cd03123cec8218ba909c6098c44f4345819e3cfc07481891e7602dc79880d30112021479e8f2d074a078c0f28f2b1e6e410c27183e4824f033c79f80e9068a021400080091e5a078c0f28f2b1e6e05bc6478126868b033c79f80e903123cec0e680d302f6478c90c8e9d00e23ce4001839d07ca138c200822b89fe3caa0adc5a304563aa40c48f3b01a6031c1f383eb079a007c2718f3d22d202240b3815b0db63caa115c5a303123cec05b8f31039a) (q (ReplayFast.packedGroup 6 0xc4c08b84c5098212720f7c18702023cec0868023005202dc0f78313022e1314260824d089e117c06a849d1e8109360868f2b03ae02140fac0fb045d07be2d181db82023cec0868f2b01f6008c01480b701ae03a406a8f3f08d211947a083a91e7905860868313066505560428390825302141a78390820304042398f41021a3cac22781df08ce3cfc07480fb08da3cf404491ab02ce032400d916920b1040605b81291e7e040414b8ea88203058479a803107ca130427183e7021a3cac07d84fb1e82077c0aa90c302e6039c2d1810d1e5637647738f310e6e17140898f431e5a118c080416182523cfc01480b70bad04a601883e50252055e27d8f40825303a401883e70b460f9426084e3021a3cac07d8dd903be1154908808518b63cb479881130e6d044639b83e6821f11cc2368f410a3e3cf2086c10f1e8614ac0868f2d039e04a40888f3b00622a141268f31021a3cb40428029004602dc09480d501ae055c5d44111821e3d0c0ab8029004602dc09480d501ae0934798810d1e5a02142d38461039e2ea2087c1570052008c05b812901aa035c1268f31021a3cb40428111021e00c46ec81f50ba60d9c79e81ef07da19542f08f3302c2082c89786e7244647d471e91e3053a064c0ed41ef9bb2043c08881f506ce3cf42d1829503de3cea1b3c5df0ca907d60948111021e37642d9862a83df055c0148023016e04a406a80d7049a3cc40868f2d08b2073c7ef41db8ba6164c207888f07363cea0abc1290222043c0188dd902ae203c79d4157805202dc094824d1e62055c7a18fd51e6a407c0ec4157821e04440948dd9049a3cc42d986290c6e09ac79a4129849a3cc40868f2d010a113c21d81571e6604a40ed8f3b06ce15920edc12904c60934798843b02ae3ccc22780c9021a3cb4042847308da11d47a08f3d1e86076c28f92e903de1ec47f181d984de3aa2094c43b02ae3ccc227810d1e5a02140948f3b08e611b423a8f411e7a3d0c0ed851f0bb64ba40f781d8825304a479f824d1e6210ec0ab8f33089e0434796808503ea15967a1847708e23d0479e81db0a3e0e6c97481ef0bb2103a0fac20b089e0434796801b113a169c3778fdd2506076c0fa8f41073614962378f3c825310ec0ab8f33089e03240948f37049a3cc40868f2d0052119c56384691e763d0c7a085a703b63f7221dc43b01c23aa221dc0e91e7e039c1a1c3431e690d9e7ea8f3504de3f047544157821a3cb40e7844f01920934798810d1e5a021400d8dd90dda212c8f192e922aa2e8c3cf91df03de05d47a1815708da11bc2328f3b1e823cfc2d381f500260e5c44e8f3904c63f5479a83670ba6185c31680ff05fe0afc754436781f600c401782ad0696067428e843b084d07d60648191150e3aa20abc10d1e5a0214227824d1e621bb48aa92e903de05d47a191e323be032407d801b005e3cf40fa82ad0696247c7a0847308d23cec79f85a7259e3aa40ab916883eb3cf47a1844f010a4ba40f791e323be212c3cf85d303b2147c7a0847308d23cec79f85a70736185c1ed84870815076622780310036103c206839908560f2479c4175889e03ec017847508ee11c479d8f411e7a147c48f839b0df104a60868f2d010a043c07d802f06d20764094819906ce45540ba844f08ea11dc23892e91e763d0479e81ef0a3e247c1cd834f03ea103a0bac1290222043c6ec85b3006204a40cc810d1e5a02140ec824d1e62043c0888029004602dc06a83ed10964a241b4802f0a4a0f5c799820b0f6a17dc0ba45259bb2174c32a85e11caa3cca1f6cdd907da3d0422f845b1e763cf444785250ca90fb66ec83ed1e76114c79f856508b23cf22b2c629093e290432a43ed8a0e223a1b3c1290332043479681d9010a044408780311bb21bb41f68f4106ce114c2288f3b1e7a141c14a890c86cf00c408781110252043479681d9010a093479881990dda00a401180b7089e03541f68f410e121bac1b4802f1e7e11e407a8f351d520e1c13682e50c5a0d9c79d84591e7a18a42d191d91e66178c1eb43679bb20d9a1f6cdd908be3cec1b3c29503f906660118029016e035c07480d508d63cfa094c10d1e5a07641b4824d1e62043c07d8023005200bc05b8f430252035c07480d51e7e119c23484651e763d0479e85a70cce147c0cc879d0e9624143d781f58ba60f5c799419981d23cfc2348f4108ca3cf428f80bb22aa1ddc0cc81f50ac904a67a1810d1e5a07641268f31010a0d9c1f6884b23c62e8c8ef812909c613fc79d85a723d20f82094c10d1e5a02140ec824d1e620fb4425879f174600c40948f410b86169c1f48f3a8b87199c1b4824d1e62043c086802f120a174c1eb91a51e6504a61268f31021a3cb404281d907da212c5d1803102523cec2d38ba9012e3f541378f2f1e6a14e60d58ea887db043c086846308c211747a08f3b1e7a435448643678b463d0c0868f2d03b20da41268f31010a044408780fb0062006c0178dd90caa164c1eb8f3306ce082c1a783ed0f6a0a7415785db1e7a14ac3768fdd22aa098c0ce82490a3a3cbc85b82271e82199c642452b821e0434018846308ae11847a08f3f1e76435439f43ed810a03ec37d91f522aa49ec0ce846108ba147479d90cd1e790f5e1b082ac849b043479680850222043c6ec8157065e195479b81d907da3cec1eb825d0a56) (ReplayFast.packedGroup 6 0x1e0c5d18689031a46dc75440eb88e23cf423b8f410c3a0224074844f01d63aa401e81d521d507d67a184711e7a11dc7a0861d0736022410180e9089e094410682151e5e3ccc15881d51096478c434928923be081c1ec83db0bba13a427284eb08823cac1a6903a83df077c0f0903c821b0a0c10b8f9280cf05ec070806d016e019c79a8a0501ba04347a18f3f08a6114422a8f3b1e7a3d042e284fb1219043607b80b7089e037433c810d1e85019e148817b05ae019c13181ee835f0d2c1d340679e663cd40fa8f37070e09641078f3503ea3cdc1c3817b207e039c033806d016e0e2c50281af130a0d3c79681a703621a7212ccf371e6602347968363069e0e2c443424d9e6a023c12d838904ee05ec0fa8f37041e0a8c157904913d1083e0bd80e700da0d2c18783a70e52486417141f5871209dc0bd903f01ce0cbc795871f237507be79a838904ee039c033806d016e0da4502838b127e06be6dd818480df05ec4448f2f007a03dc79f80d7207e09d403782832432098444690391fd63cca060c26d01ce168c060878308ae16e47a140cf819e3cc2039c03d01ce339c0398f310d12018c90e80b7040e06220ccc5bb146104a60cc8f350c6a11ac05b81290186031407a8ea9035e3cc43d28f2b03de3ccc0fa81d51e8213f474541f584ee0e2407381f51e7200fc46b82dd0d2107d60bd80e701723cbc107827700da017442780351e7a0e7479d845905ce276a0f7c199025203d4754846b0c6a06bc79881991e6a09dc1c480e7225e488c38382b505bd06be2dd8628825318d423584ab094e3cd405b85811e8207541c481af1e6207bc09480d483df017c03081db9a123aa20d7cf3501ce02dc03185bb1462384413f862504c63f1a0ccc63508d6376407b81758cca05862538545095504a628a8796822b044c798826f04ad044e31d8283065e370479b8381253504061978f2b02e63e4c79d82610b4602dc2dd8f4301ba038415540fda2023cb205dcea9017602fc080810d016e11e407e410d80da00ac00c802d01223cf422c8f3b0b722f0a080c063205503f67548f3502023cc40868f370b020e1c75480bf089e02dc6ec85770aea044c271851d097a03f47968fa30d6a1aec8ae83750e1606743dc834b1e663b5c1578277085d044e22780b71bb2044c2bb410d9d520404798844f016e37642c08577021a044e43a8f3d08b23cec2e2850104c2173c314410d816e113c2bb84e302de02ec03680fd0f4e430c194868f04ee0b8a080c0bb017e2c62036c0b70052008c01881011e7601b4796810d089e117c22c84531e823cf479f852d0842125c43a410d82263d0408a8f43025205840cc810d1e5603ec0ba411582263d040b0819900da3cb40808f3b021a3cac07d801b004600a405b81ef1e6a06bc79f811504c607442858ea9203e03cc237915b1e7a059c0448400822b044c7a081011e76045479885a702c2066408681db1e5507be0808f3b022a3cc42d381131e8205840cc810d1e563f540edc1d1022d06660898f4102c2043479581d1021a3cac27180fb03323d0c094822e8333045479881131e8201b479681011e76043479580fb0046169c0cc91e323562ea48ef922302ce3f5412c8f35002608140d783db1e5e3cfc1f983051d5106660898f4100da3cb40118029016e022479e846f0a5a127406a417583a2484208ac19902ea044c7a0816102023cec0868f2b022a142c7544199821a3cac0cc811520b106660cc8ea9022b01b479681150062006c0118029005e376414282610b6e397a0ccc10d1e56138c0ba81131e82058407d83c702023cec1f981131e8201b47968031016e02240008f3d00e211bc29684210d2615c421587570af6123a0bac1131e8205840368f2d021a3cac07d8023005202dc79f846901aa074407a8ea902de05d427185810ae214b479e8089235505d60898f4100da3cb40808f3b021a3cac07d84010d5202241f88f3d1e7214b48454161804600a405b80d701d203542348f3e822705d47988161021a3cac0ef81011e7613ac0368f2d022a044c07d8dd90332484404380891e663cf41ae8d730bca19520ccc02f01ce3cd40ed85a30cf905d60808f3b02ea3d0c2d3810d1e56077c27580fb03b6316c908417582ea04a60368f2d006200bc04380891e6604a479e41758332043479581df0202183c79d41558b4e3f5408b412988e2178c15681a51915045e1aa890707c101b60948f3700da3cd408b8f31021a040479d8f2b02aa01b479a80e7049904a603681291e6901b60368f43022e3cc40868f2b03ae00a405b819902ea407c58c8ea882eb01b47a1810d1e56075c04281011e76113c238847708d64ba479e8f411e7e4a0c1cd84eb0c3a0f620aacfcb03dd04a6073806d1e86045c798810d1e56075c04281011e76008c014802f016e07d493d92f7025205548ae8e3d09c613ac799834b1e8205d415680d50ba6178c79e839b081e147424e41f582023cec0868f2b004600a405b844f08a6035479f80f503df1e94754406d82023cec08b8f310b4e076c0364187a59e3cf2036c1011e7611840868f2b03ae0214974928310962e8c08b8f310b4e03ec8d58ba904b23f5400982051e6a0f6c797806d0a71045e01781ef022e039c33e8f34822f02140868f2b03ae061c0fa81011e7604340118029016e113c22f8f4101aa))) (q (ReplayFast.packedGroup 6 0x235a04ec3f31fc901fe5ac809d1e62168c05b807f01ea3cfc06e8f3b019e0144754844f08e611b40ad40dd813a3cc406e80f51e7e0bd41c080511d520a24797803d04c60fcc14c8fe51e821a3c06fc6d701c901fe0288ea901ba0a24797803d04c6027479880df089e03d479f80e902c20bf4157818d1e76169c2d485a507e60a647a18fe5024e3d0423886890d163cf48a987310dba02241cd88c9046201fc27284eb062e191c08185f30a3e103a0c6cf3f01d20144754803d08e63d040ea818d16323caa0c6c46d1e7a02242398f41089e0144754806d016e075427f821923090586074844f00a23aa41448f2f007a098c2d1806d016e18dc7a185a71e760f342398f3d1e8202240ea91851632057e0b38151842e3caa06fc09d1e62168c05b80df0c6e3d0c06785a71e75037e06e8289016e037c79d80651c223aea06fc0df1e7e014475480dd05123cbc01e8263013a3cc42d180b70b4e0fcc14c8f431fca3d040ff868905a6454c7088f2700c23cf479584eb1191037e31d816081bb027479885a301ba01247a185a71e760f340a88f3f0c76037c84a846702c2112a0a8c0dd00923d0c04e8f310b4e3cec2d183cd1e7a1174044806500a23aa405b80e902a2384417c8473058a3d047978269040a07545d5415181d203740248f43013a3cc42d38f3b0b460f3479e845d011201447548f330416054479c839d0ae60fa47388e7f1e820abc6469289150208aa0a8c45d07ea0e6452b875281bb027479885a302a218dc31d8f431e7e169c79d80b701ba014475480cf079a11cc0adcf3d1e82022415f41518b461742093c269040a00f47f282330dc61a42067c065019e035207ac5a3016e04a47a185a71e76119c2eb80cf805a0f9a04ec5a3050602740de8f3e813b168c141888d1e6602dc04e8f431462043479d80511d5203b41f9836d1e8211bc2f68f3d0bb6014475488891e5e0a0c13a8aec813b0a0c7cc819a80070144754806d1bb2000c01f803d1e723cbc1068685065a170204bc2b105c102060d781a680a307ec79581d100a23cfc074808104c60a34142828b1e6a3cc479781710712025c37592231746430c36b8707029e0a5c17280090906212a040c0511e7e03a40fd8f2b03a2020479a809d1e86033c79d85b911b60f3400f815f1e7a44547a0885d0afa1b4480640cf83f63cac0b8809d1e86014479f82451e7a11c40fd8f2b00da02dc06784e309d63d0407a80851e5a1f8c29682c10ae103d606781fb1e56014479f80e901023cd422981d123c6477c09380f5128206349198f3104ca3cba07ac0811e6a07ec79581d100a23cfc07484530f061b4406784eb1e82138c04e8f43048a3cf423880b701e9049e0288f3f01d2114c0fd8f2b03a2020479a87830da213ac7a084e3013a3d0c1228f3d08e202dc1f78f39179203d6806857b0aed033e0fd8f2b00a23cfc07484530db6020479a81fb1e56014479f845303a203a4420809d1e86091479e8471010e00240068f3302a2056c1f085e323520fbc2d186250daa3ce40e68bc91e8215f4806409d81023cd40678f3b00a23cfc04e8f311faa03ac10140cf80a23cfc22b80811e6a03a40fd8f2b03a205c41c481271e8215f414b86d10f06002473940818d2a014479f80e903f63cac0e880f3019e3d0c22b81ab00fa02040b88f2f003e03d479d9021209a3cc207ac0511e7e07ec79583cf013a1c6c1d140cf80a23cfc05b83a50436414479d4051868604a47a181fb1e5603d40f68f4108c61c3c79781d100be02dc0738051019e0a14798809724463f5c8f140cf83f63cac07a817100fa007c39f9021019d014607381291e8607ec795817103da3d0423181d11e760a54275805110823ce47dd8f31050a416a0fdc20709c607ec79f870f02523cbc7a1818109fe228463487bb1e763cd41428f391fd23cc214bc0e7200d0a560948f430e1e3cbc07a916900fa098c14283a283f7081c03680b71bb207ec0ea81d3039e3d0479b8f2d0a0e3cec1228f3d08de2214296842122020d6c53f425989fa3d02110c4ff1e7507ee0fd84091e69086e238901e840f01b405b820683f707ec79d818100da02dc10bc4ff02c907ee1228f3d00da07ec79c805f00a2213c22980e9016e37641c4818124662f240b28f2f04c613e46d6821b1e65081e0c0816483f7114c074806d016e0fbc1cb81812466059479784e307b21cf48ef8ba323c60e241388097113620bc7878f30813b0a141228f3d079e081c0c08f2b013a477c0fd8f35042e3ce410785a30e920884101421780be01b40288f9d109e032410683450405083e22983ef139d07ee22980ff03563ce479783ef072e1c6c29783da813b081c0c08f2b050a091479e8091016e07ec79a901f03561d2479785a3013a0bc479b41fb8daa060479581d102ce114c074806d071240348f181fb0afa02140d887b31e81081e14282451e7a114c4508081179244540c68f3501923ce400e801f0e7a477c31983ef04c21e7c3aa860b0b46108a101cf3b04063f447984203848a3cf4048863300be114c07480b7050a080c383870b23be06340c08f2b03a20e2442588511be620a20c6c4531792445479c801d07de0e5c13085a307b503ae79d8f31031a3cbc10280eb1e862274911870704070e24370418d81d2113c0648fd11e8611c423b8f3d1e82022430e81d51096) (q (ReplayFast.packedGroup 6 0x1fc799808f000e3cec03280b701aa488c0288ea90006039c020803d1e62001c79d846d1e7a022493d915d04da11cc7a0885d0e06011c79f84751e8618cc172838100fe3ccc05b80971e6e0dfc1a5835d04a63cb4007810f0339025e001803d1e62039c0038f3b08da3cf42398f4110ba1c0c0238f3f08ea3d0c3198c4c80ff0104001803d1e620144754826d01ce0dc201fc03f07ea3f92023c129000e3cec02385a31e3601fc70a85071065011e0238f3d1e86001c79d8467016e019403f8e111e66176c01e8f310416010400180511d5209b403691d90dce1bbc8fa8e3d0e5e0a7430b834b0c5a129c215840d0a3a064c07e407f800e3cec233804100ca000c01e8f3100a23aa413680e7016e01fc7ee818880ff000c01e8f3101ce011c79e808900a23aa402080071e7609b42d190951e363ce401f84ff20c24612023c0b7000e3cec03291b08083001c79d8065016e01047f68f43008e3cac0038f3b00a228dc27d8f3900fe02ec79f407f80a23aa401f80bf000e3cec001803d1e6209b422883f51fca3cf434480c11219011e0038f3b00ca01b405b8dbb02ca141c020cf4108aa116c79f91b11e79001e03680b7000e02fc020804709c636ec0b24007800e3cfc7ed803d1e62001c79f807300060144754826d01ce01b405b8041008e138c0b2816713b501ce2d38072808f0104030807f08b2011c79e407f800e3cfc001803d1e62039c0aa807382523d0a023c0071e7e02dc8d84041800600f4798805103b5001e1e78003007a3cc40288ea904da039c05b80eb07e6114c0038f33011e03540308f2b03a21f1c8f190eb24464a72003c03d1e620144754800304da0f3c07580071e6e01040e88f2b025602345174041807a3cc4105808708a60144754800304da45c2003c03d1e62082c043845300a23aa4001826d01ce2eac22980511d520fcc001803d1e6209b4073806d016e077479582530dde458c34483df00ee001c0b3816509c6065201ec0630006014475480b7007a3cfc8d88f3d008e3cec13b8040808f00f479f8063016e119c06a802d0b7a011a020c03d1e7e018c00180b707fa01fc7a084691c22035479981291e86176c02081291e8611a400180511d5212ac80e80730d7a20c2020c1291e66039c31680410bd63cbc13f884c80ff00f479f800302523d0c0ea84590112039c8f1884b23be0dd403f87ad1e560cbc79b8383253501fe07380511d5212a434485a310ce3cbc0bd8ed0807b000c16b80511d5201fc79d80970b4616ec7a18fc50c66033c13b80e700a23aa404e8037000e00f40c88f2f0e7a08343858249055e0b82067c63308a6014475483f301ce1a2434991530eae1e6a04bc07f1e76000c16b80511d5202dc4338f2f007a09cc04e86910e163fc404b826103ea28c204bc07f1e76000c16b88671e5e01447548273007a0274348870b1fe23d0c07383ff0c5a025c799800305ae01441268ea880ff000c07380511d5201b405b85bd173a1b7c7978f41007a09cc22a81ef079a3cf404491bf02be4612001cf35000601fc79885bd021901fe0288ea904de3cd4001806500fe02dc06e8f2f01ca3ccc8ec86e723ea033c50b80dd1e5e03947998f3500fe476437391f5019e037c0018065016e0ff406a88490b6a16e42f78f430bb62132067c20b010e037c0678f3f1e6a000c0288ea9089e11cc23684751e823cf47a18c8d057e4a4a072c0df019e3cfc79a800300ca014475480b71c22415446f846d0c5a3ce479e803f07ea124206ec0cf1e7e3cd4001807f01b9037e0678f3f1e6a000c03f826305120a0c7978f3101bb03743449163188d03760288ea901d201b405b92d902ce05cc0a840cf9e6a18ec00184671bb205d2001cdd90006033c31d8174819f000c79d807f016e3cfc0678f3d01ba3ccc0478e110cf23cc40288ea9259e4a0c34983f301d222d47cf40dd8522033c79e8f3b00a23aa479f83f3000602dc06e8f31050603b40cc86790bde3bfc7a140dd80fe014475492cf0e7a2e8c13791d8819f3cfc00180b7012219e47988f3b00fe114c0288ea907e603a492a40499fd6488c8d240039e7601fc0678b5901ea000c024817d05fe3d0c79f862d01ba3cc42e48f9881bb0abc22780511d52040c1348f2f058a3ccc1b6820b01c9000e03f80511d520e040018f3102263cfc08a8f4308ee03747a080df0e7504560288ea904de040a089c0511d52038422780d1019a02dc094847908ca3d0c7a08f3d03aa02248f1884b23be488c1ba87ad022a3caa081c0511d5203a47e640dd80a23aa40948471030e3cfa001c0f505de01fc067844f1f3216ec7a1800301ba3cfc0288ea901c205ec1558f39087e128c2a183c481bb03d40288ea905363d041b683d51e65000e2dd8f4301ea0bbc03f844f00a23aa40018f3f01d20a6c7a081031e6e0cbc7528f2a8007034406680b708f211947a08f3d00060372081c07f019e113c0288ea901d20fcc14d8f410cce078442b91e081eb01fc067844f00a23aa40cd82fb1e8618b431d8f3f01d20fcc07a918f07a22274798890b1e5e00f404e86890d26454c3ab92cf092a3cf4237857d1e8103d60288ea901ea3cc4485887081eb01440ec40e58dfe3d042ed852481bb0374344872522a61eb479581ef0225037602888d71d51033e0288ea904c60a241418f2f1e6200f462391630d12) (ReplayFast.packedGroup 6 0x3c542188f1281bb243c7e440bf817e037457b40e780b637541e5409381260adc7d882bd1f7d03960db83e481bf0074017814281bb21bc05f83b715d1035e09d812f0b29033e02d82c681830af41598ffc817f27bc43740bd80ae0b1a05dc10b1ba502e618387730b2d02de08381a8815f06dc1f4409d80660a8a04bc02f00360922044c04f2229020614f82d280ff362c6c28d8680ef390c60d40738786220a038c909032d01be183871080db0c1c0cb90e1071a0cc402c827a80cf019c08f81211455019e52f811d1811014e0288a5b023a3002028c11f02422892024c5531af1011e6c08e371b2d01060bd88b0807f194c199403d87a616c2009c33106660e340768bb9124d004614f85ec801f00d42cd82a1001b106c2f6400b848604fc192400986420c9c0848053038202bc2a48142800f13e487e40058c4618a423885ec800710541d040018002001c79d80091e62000c22b84510375000e0028f2b000601447548f3f01ee1e9479a4009800e3cec05f80051e56000c06b80511d520024797800b1e7e03dc79a816f1da21a248b9815309c61882005c0071e76115422b8f411e86171436f4009800e2e7479d4007800a3cac028845308c2117c79f8f4301763d02000c003018a030c0288ea900da376400080071e620024131832904ee09d479a8f2f041a00340808f388013001479580511d5205cc0028f2b03a2000400480051e56000c06b8051237a3aa2004c06d016e37640438089010a3ccc79e8f2d06ba44042948664800f0014795800301ae014481a8ea8800300147958f3703ba000c06b80c500a23aa403680071e62002c043808900123ccc79e821500023ce446c8f2f001e3cfc07b8f3502de0042007c06d010e3ccc10a80891e7a000c06288d91e5e014423d800f01f100460a7881b1da1003e0028f2b00060144754806f04ba05bc0c282750f9d000600580090002001479581dd0006035c0288ea9001e3cd407b8f3f07ea05bc4458070801f002c0428f2d0012001479581dd00a23aa403680b702de0e1c0a791990d7606c41ba80808017001479581dd0006035c3c191e30da246a400580051e56077400180d700a23aa403680b71e7e03dc79a855f070e0e4479690131415002e0028f2b03ba0144754800b237e3cd2006c20d0d09002e00180d700a23aa40028f2b03ba478c8d4806d016e01bc12e816f0abe0044796830f1ffe2d42003c00504a20cda002c0511d5205ec0098f31001e458c0028263225e3ccc001803f000e035c129800b0f0633340e78672800b004c79880511d5209bc00240078006381c003400580263cc4002815d001e458c001800701ee3cfc06b800d0f9e44bc90c8f33007a0e0401f80411e6e074c12b84250b461e0c7a18b6108a2178c79e4041800a05741ae81c30a1e3e2201fc0131e62003c8b1912f1e66001c3f991231e5d00f60098f31001e458c8978f33000a057400180071bb224fc176803d09f23b5a01ec00f0e4a0d2c1bb8f3703a60dba009c00f0e4a0cbc81f8f37070a004c1a5836e802701447548003000e0cbc79b80671e660e14037825d04be00140ae82a30fe60bb47978275127d003e001800701ee3cfc00284fd1e8215f40078f310da2035c0288ea9065e05ec81f82011e6d003e34480511d5209bc006c003000e03dc79f800501ae014475484ff1e760fcc0bd8076800f00141108f35001a3cc40288ea904da0014271800f0d12454c8b18007007a01cc12a801307b900f602880f90005001e0078689001a3cc400284e300a23aa41f98f3f00e613f40038f40801f3cd40068f31000a138c12c80511d5209b422f81d50006035c0288ea9022e01cc79f83f3001d003679a800301ae030c0288ea900da0cb413b800d0d1205ec171400f883e000404e400d801e3cec79a800d065a00142718dd9007a168c2db80070caa140c7a0403d8e4a0144754806d04ee0cbc79b8383065a000c06b8dd910ce3cbc9438f4108be07bc6d6885d06e63ccc79e8667075a3d0a007c32d000a000c0648dd90a0a06dc088400d82ba0012003c45f22a6000c06b83e1001a07543c140058006035c06180511d5201b405b816502ce003c79a80051e620cbc196869f1e6d001600780071e76000c028800500e603e2002c00f1e6a0144754826d00da02dc0b28dbb02ce000c06b825713b6458c05e86890009003e0038f3b00da02dc0b28dbb02ce000c06b80511d5203dc79f83f3001e3cdc1978f3104de01dc3449163198a000c06485a70cf63d0a007c003000e3cec03680b702ca36ec0b380d700a23aa40078f3101723cbc01e85a30b4e3d0c31b82890ba100f600180d700a23aa405c8f2f03a60aac79c88df00923cca007c00303a6001c79d80511d5203dc79f83f300da02dc0b28dbb02ce035c03785a3070a0aac4698f391e7a3f0c624868924323d0c392887b0849001e03680b702ca36ec0b380030192014475483b5000e03e43d58ade800f01b405b816502ce000c06b80c900a213cc7544003800e3cec007800308e63852001c0071e760194001803d1e620144754826d016e00fc3449163225e062201fc041008e3cfc0038f3b00a23aa4001803d1e6209b401f8f668083003c0038f3b00823cac0ef81568083001c110400f80fe3ccc0478041000e3cec032800301ce02dc00791e301123cf423680d4801f))))) (q (q (q (ReplayFast.packedGroup 6 0x5c3db40d5802e035201ac01700690bf600b84ba85f317fc4d142f1877a268a172c92706650b862f988c485bf31f405980ef0c79010e021853485bb17fc64940e5860e039216cc4b3024207346fb42d38c022cea15dc01f216d06962c98e94833b06740d1c5f90c022e0a0cecec71a31040e2fc8c9e81d300bc713400f87820f0c007409f802e24040d2861908360d7408185eb1506127c04f886481a30a7c6ff801080af015c25640c5818a0d7448040c5883600342f5859314d9028630c81a30c9e01d629f841b001a3b6c29a400f802e0f2448081a5001d019632a8063802e0aea030c0a10339017e00b813b1cc1009e0828164804b399c0b2402381d23aca00bc82700c2143c030911f0046005c28c80250a2a009c2c0814711820b9434c87c8804b018428c802500c6017c01180170a2a051c45a87d50fce01d403287cd05c63b2c18d8eea80cb018428c802505b20194031805f051e17341748c6d0fda1f4c116901a80eb018428c911f0ffa15846f687e8804f018428c82f8804b009c41382d300c2143c0628025116d0186413807505ba1ab2013c2df01a2138c28a802700ea0b8403087ea85bf138c17886ab01a2447c35340d1904e138c17886ad05f20094062d11f0d310096460801705e2008c0a3911f01a203143e482e5004a0b7c0ba42f98fba21cc19f87f110590bd61f8903285e3146403a80270a26217c178855b123617fc34d88d485e3144c28c807510be23ac2ff869b11950b9e0b98fae80c322d426e817100c10b8688f8c5109490186032806100be1a0472882e11f9d0b762a882dc85cb019402f8c731f523e9c1f88ec885c709d41378ffa804b005c012824a85c30fd476942df8ada0b6216ec06500c601846448508827b04f473b84e085b301840318c8908210b4e28a850d0d590b0e1358ee0857f05ec63142b78b1236542d042b58ff6193c30c41618b1a0582159cbbf0c0634da158ced70bd909b62c4826c855710e470241b9837223da150ca6714c2158453a429d8bf2302214dc5f917e506e60dc81b31ea108ae60b822b18310a661bd838e84fb153c332420f8dfa048c0e6420d886a01141f78397041e1ccc1df404f84fa013c044820d03063a7a14bcf7520e210cc8354085810a470205bc08d210209ec05b4295902a205c30488188523032c351837e850b0c1c1994281896a32aa094c09104ba04a213dc65f0caa099626284c3006909761d5877281bb243c06e8f4d086a3f4a12bc5191486144c51f8517147a28ec12b8a470b92292c245825d0c2a293212bc513147e145c51e8a3b0cb60f4c1328a4b0b9e27c45228257077609ce2c4875f04db1e2c3a2878f0b420fe413485ae84cb14645218513147e145c51e8a3b07a6122c100825d8776291212cc76d0f8a385a12bca3d0a2628ec6c88a3e84ab128431e425387a6200a126cc311c52336a122c1cf03a23b320cec29f05a101e60ce840500f108fe04790b4846f07941ad8f86846740047b182b3201108c62c482290b4108ae6158561181d08867008d9e8437155c2a98d048433064c55d8217844e08a45a7421580ce24dc091898084173ac400042078a76159c29a41e983d20e3c93042058386072c2a08e7c81ef03dc2554203889222a42224201a1b220f41fb41ff896a154c44841fb8cae155c33641f581160b320f8c5fb0bf234e20a4c031003e05220f7c237047e00d2029c0531372048c4bb41ed8bf22ff20f1caf70bf22be20f0c9bb0be626f20dec1df0bf206ee0de81ba83bf077c56d8be1067e267a0efc1df12a60cf455c41df86760d044c041dd83ba27842f989e683bb17e42f889de83b726cc0ecc5f9136d05be0b78cd314e207c44eb41d589a61c5408f41d386d63a220e6c715063906f60de8ab3067a25320dec341067625ea0ddcbdb13320cfc56a41b786d60b0a0a0c64d0ca605020d7c0eb0a6d06ae32c86108353105c221419f8cc239ea0cec4530501066e32e86988107020c753419983c644c20cac3131cd1064e18a8b9683231984374418d8a82067a0c4ccf91a16156c683418783ba212a0b7c16f03e607e4524416f926a26720aec57f0a4211ec1fe82d882a7156c39341519bca05446038c3b0a2e054a0a8cbf1185e05bc2a68151184e0eec3008b4b01561abc60e8c3d10fa26242ab875b07fa1df42ac844882a725fc0a98bdf068205720b7ca2902a2309c0a981f717bd05862c4858f0ce1057e179839282a730ec0a98c2e82bb173c55b41538b9230d40a986571879054e61a8bfb17e205446138153180e0eec0af897f0a26304c1e98f4b0ab630f20a9c15d02a631420afc151184e05740f98a2882bb37bc7be8de482b709442d741578a3205920a8cc3b02a237920aac79f0c2d05460a8849b0a8a283c33281539452198432f88bb0fea2f2c0c78c1c82a3143c2e48c130a2a301c2588bf10aa230d487887670eb63644617414f8b1216aa095c65f096e37f45194057878a0f2c02b90b2825323f409b90e0824f18a42f3409381260adc7a3411f86060c7208ec66100270c3c1bb80131a69045e4568334822b1584291411391e2065a088d0e1032e04dc214410f952e173c5d2410d8a262642084c36b2265040e15d85ec8203390467b83b91a4d03f60e381cb248a199207cc16f03a21a9207ac65b0eca1de431f40eb834e06b40f3853081d3) (q (ReplayFast.packedGroup 6 0xe3c1b4845282970e3c1b4801f0a32046422485f9088a366a041ce47079500ee01d8465003e17441e283cb006600c412480830d3606b418383cb073e146416387f51f061e546af87048077007c68b803b177904a68708307121603660bf83348107090c33090f90d460c24096838f04820d9c32a839306f2130c3968c568077174428c824304760abc18a801f0702059c8708307068e05fc1c787190e2e0cd46bf8393029638f490191730b7a35cc892803b05ae1fd201dd0e1025a007c094803b088e29aa01dc0830946116c215844f217a0e54205803b01b209143c140d981b23dc41f88f72877f0c1c22a423d860e0cc41bd8307077d0136193804d1d0201f200fc23d003e012422cc8ab08c5109e13b827504de3fca106cee51dda3ab476e8ee91dc6169c106409984ea09bc7ae8ff91fea3f640da809887473b9477483ef1dc5086e22c8ef6803f007c0cb41898746062410d8d12803f007c1c9432b8be6233a13dc323045f193433240458b6e19dc22e401f847a11d413d801f0b760c1c117401f871e036c00f8045084e0c8c1958c610be226b2213c31f045f115419a401f85f6104406486510616007c6c740458a360114191864d0656420c63085f1136e03ee2ff89e0808b0b1412182af01b6449418f814308aa00c408383cb008a1c842da80691cb9011628d85c70c9219942c190830a76109c0228473086d036e89285b7065e438421a890b06f600a407d81071cba0b1417680d501061afc93c86c3089e036c117427b871e0e4c0c28137025a11d411e827b01860324176836708520924019875d1b1d116677883ef1de509ee23a818502fe0c7c13d85bb066909ee1c9823d05f6090c11d90550702061423a817f063e04648928167043e0c546bf833506f60d1c0a585b70e321c5c901917304f61ae416bc7990d8509ee12882af05ae146433281290caa12bc13d86790be217cc48c427b819a09ec2b7854f08561164378846701b217c40238f791ef6176c7b4446784f210da22cc75b0be6133c6c644378be21162022c471048a119c230802307de011421b8f1e830b0c8c195818488eb08f42e8447384de0bd617a83f507e640ba17ac2f5206d11c67598eb907de3ad2236cf0307de3c12234c327009a294a233cefd1e32176c789446580b60174193446383060c9a230cf291e42176c780423d847a2ef21e0c7010dea0fbc37b413f8cfe45a409f832680e713741e08072809349240448326808f0124023445f832e0c1c1bd9111077d11768708e5d0869116e07b8392808f359c6d28561008d012671b8049008d11662f98b2c88ab0c8419180592159114e6808cf51a421ac468744519b862ef2224cda31aea355c3588db8888b144c24585f914d6352c6b5869b0d96361c3ad85530b7d01b61838071032e01b4124837b04fe0efa221ca7b031e3622220c08f0116030c17f82d085ab17e467240ff809603fc16a443f8bf232d2140ce4f050101ce039832288772cac2fc8b3286ab1e8c1aa88fa842b37ec7c282271671019e10a8067137d10e62458d2e87730ee46ee8d7d199d01ce329807287cf14ec1f3443385de10ca1acc49b215506a629f81a8833f198c0cf414186b2050221ac3071f6510ce144890a88630a0c7bb442f951a3b5a1dcca45126607e4537428f9d320ba4147423d9d363a6411e82e902820b3a052c0a51ead0a3e11e82cf1ae63a6c11e828f0d6e0504490430d87760ee44d7407386160d84039830c85030a04654442d896a1ea202ac055084b0b2c36c44238be2369a1d4cd5d07a9090618483a921f107967928f06829708dc0f2814b064508e621082410472107a210c321064e04ec18640f99dc603e47da441f861a017c191441186420c8c207c0971f590db6185836c881b0c341b08322835f14ec0d744098606083a202c64d0d3110061db8d3687ff2cac2fb8a9c839739740a1405580aa01640e543ed8ca2045a063c0c705f50f9e2b4858487c30dec0ac43df893e126406a4095926626cc04a896287bb12c42ad8e450d6204640a6818487b700cc00fc01f04910f6600d80b0807f00fc45643d5844235ea10ec21d0bd50f462f98aa0879f2a6455743c9818e38720c9c19315750d6e32f84b70ca90bf617e835a878f1a843df415982b20cda196c653065a14221dfc335060e0594082832286c304fc1df42e5861e0b941b040bd888a02f422443c3861e0ddc6e48d34877f04c401a43bd8ac212d4198833506d2053472243b586263a420cac1951ce907362588123039a133a1d6c30721c20ea6182832086c712fc1b143a78c022a421d2c65f1bd90e8e0c485570ac233ea1cec65d21050d7e30f80d486730c3c15c835f06c23d3c4468dc706710e6619f898c872f0d0419d896e87230cf44a0438786762fba1c1c2f721dd0dd6300895a85e70bcc06a437382724382112c225044e2fba1b8c0630bdd037606e81730047008c423842d086a3ada1b7c36f15510b3617f82cc86df08b4548436d81be0c9211fc0ef0165005e00b823e816f005c05b427b802e09ea132c01704c904a600b812883df005c0f740bb802e02ea1b3c0170b290d8e00b88e281af005c06b40b9802e02e21aec01723610d6e00b8e5e86ab005c427434d802e3a1a186c01706190d2e00b8496868b005c6f94343802e11fa194c01715050c7600b90e2860b) (ReplayFast.packedGroup 6 0x3f673580fd08d9094e49989dd04a627121aec27f1ce90d3624384388697173c038432b864e065a194c30701b10c9e183845524ed0c7e2e7856300e1026e6ce85ff1a61017602e809a862b09fc0cb4255815a03bc12a430b827a1f2a182c3b7077629520acc49d0af20ca40ac42f98bf218045e240db8a9a11f406d42f585ea17e43008b6285eb2d742fe8c8280d336742fe8bb28043008403442f185e217f43008cda85e32ddc2fc8b7085df17fc3008b8684ab2d8412a42e78bfe18045b442e18552106c09341fd879a05d401981fc8597269417889a8858b18042fc8bb681d71f8c0754021804217e44b142b38bf2180450c42af9bbe112a144ce9b1c5a166470d4245848a36f46a840db847202762cc809d01b509166ad86071ab1086e10d85ff0c022e120f8c1f11b61086e5c986031a4907f62cc8e6283b718047a241898bf227aa07dc1db0bf603ea0b9ceaf02e6024a0bac1fd079a0872078c5bb0bd103762fe85f912c62ecc0f98a1281b710642f640839c1a14ca038c0710bfa17ec2fc8b8880e30acc2ff8601171901a60108968804700145de40218bfa18044f04009801222ac0cb40098012036c0cb8071004220142a38393071e0dec59a80ef084a03541a5856b141d008600480db11ce0c1c0388197004619841c987f305121b9404380dd05de10cc31d862d07b6020c19a80690e0213fc010816b078210f206ec1970012036c011839300e20a2433185d101ba0abc11d82cb069a1afc1f1819f0dee198c324866109c61bd4746807901e21c0206ec65f0cba03241ed8429191601a2011c0230aaa008c8708009060e01c40cb85cf0435008e00480db11ce13d41838071058a158c16382e70122030c0668e5902ea174449182f500460b8445f4023860e0624048808b004616dc5dc824501ba0cac46842458fde17cc3fc4023819a0244045808f066a11cc27e8023048a189c46688d10afa118217ac8450be62132173c3070012036c162856304d6379c2e842c580e20c1c00490e1032e0b1410dc21b0852193c167cbb906690b168908196852b102c00a428f8aaa174213dc09101161f7c06e88b284d7108411d8243083d09a66758cf0839710046a640db8012072c32683230642144c28680df08aa0ccc19a827f04c216ec06d867683970024289850d032e43840388307039508be491815e81ef032407b4211886e10ea0e5c1cb08aa0cd413f85b72221073e0e7827504de3fe20e8c7d904de07920e7cee904ce3bda0e4c1cf03a21ae489686c2836b27841dd89be8193032417d401f803e1f620c4c5b509ed057e32e8593025504f640187d907e204d67888f0d000104ae6da8363006904a663a8fa707e23ea207ec3f507e6414a039cc5d1d9101566228fab1f490026004805511560c9a004c055001204d409d924902be45a202ac0090256015409480730a3606d41c980fd059603bc14482fa81fb002402a854d01fa0e3a039c1c900e604f202ac009031208441c98547064e01541604211801204ec0c4838f0726151c0da842501f906d6202832083130024094818591ce146a09fc3bb0c2903c607184a30062105c0788dd68257002409485c90ada117c1c74129826a061204dc9ad134612244d3401f837209a40f24009803e145c004813f02be012204ccec3025101760da89d9090e26c2004c009003e438426d86968013007c02e8543001208bc1904009803e438426e826b00ba002404c835917150266892839280bb0174190864d003e31440048b8a80db09d413782e70131017613585cf04d6172400483db07d209ac004827b003e04ac02e856f03121c14036405d80ba0f04036c06d003a084426b809a80db145c036427b8c760e4a135c009177908f606182fa81db00ec13584731e0a39ac1f78f0280bb017426e809a8013007c0768008828311cc1d1400986420c2c85f8e9700120b3c0a0838a80130c84326851705da002433240ed8aaa03b400f8517051e1742076c01f0a2a03b400f823b04860244206839f07260bbc89290e105da08ec0488361047a128c1fe84db0cca3d3c39586f50e0237e41f781890e0908f62a4844c836b121424589b681db0e4c00f80ed09ba136413d40eda24a007c28b828f058a08ec7a782ef0a2e438411e83650262136c26b80ed1f2616ec0d68665075e1ae435f870d06c206d414a401f803e065a094c4a708d60d740668370803f448400f804908b2007e17a830506da04a400f855507260c8485f863705460be2182c2f50252007c2aa83930c6e103c87c83230fe60be632885e885eb007c09482f5064242fc328830b0726155431b82a30bd10bd61c981850aaa18dc02c812d122a090216bc5f9135904a609481968517099c77c4005800a17a2094c129003e3d6c36942459e2e220478e42418bd217ac0488062825304a400f865d0ba2164c22e412987261fcc00f865d030a174418f85930caa04a42c98923060a0eac2f6401f803e065a02dc05b0795013617c89a8803f438400f856d009a0c7c2aa8410830b06141c7404d803e173c026421b80b228ca026c04d032d052e2238b8a809b04a42aa801f8296007c026828b08d1052e22c801e809b007c02688ab003d00ee17a821a803f11440cb801f00761742022c9df0bfe26d201dc3bf060e08f419985bb01b6011200fc03b064e046400f814b0a32))) (q (ReplayFast.packedGroup 6 0x3c287805b01b6173428682f90bf234a42c489ad13d626044cf81b50cae103401080fb0f7e040c4e884bd002218640e9898a820712cc14e400f8b9e016c06d800f0206173416f830d0bf216241958657062e30542588bf307a60eec32b8589099219742ff8bfd0a8a23fc7a582010602158423d8c1f083602f218bc33d0242327c66083bb09620914268430d861a0b7e17c85f90b1213244d681b513d626044e38657096217fc4db854511fe0c0c516898a8207003c2e785cd02050a7647f887d062e1d7c3c585a08207016c06d8103061a17e4195829d05af30a419e8cd4853b0a7419e8c9f0536330214ecbf3182a0a6e1dd83528313338419e8c3682070be40c485f9099226b40da89d906a6271a007c5cf00b6036c00785150539003e2e685cf0cba036c16f800f05ae0c6c14d833d02050c6e16b80db0b9e0c6c19485f919a90c6e06d805b0b9e0c6c16b85890ade0f1c2fc804703f2332c660839f17c10f1e2fc832b987e0cf467442d781b6016c2e7831b0ade270c16b8c4b0b12173c02d80db03120cac2fc8981138e0e7e1e981ff06020c5c05783bd04fe406a195c5f913a10ca619e8d8286370be4186c30d0bf23382186c33d0bf230da17cc5f913c90b7e02d80db053b34a40ecc29d067a10fa007c05b0b9e036c00785ff07b2076419e81ec801f12dc0068619120219441e4892721520ccc00790da840f172c7c041a38a76159c6f4820680b714642e7805a823f048c08f405b8a26016c6e1851701b6173419582c50bf20be40d183bb061a0d4c7b6418d878e06aa02dc5cf00b5043e86c875920fe0fda02dc5130bf2173402d80db021e0eec68e8d031a22327c5f98d230b12196c2cf825b029f1efc1fb410f880a043c2e6805b0762145c65a8d491a86053c6ad877b0ab607dc2bf8dd114bd043e28b805b0bf20ca41dd81a280b7144c2fc805b0b9a036c0878d671b420e7c614410f81b6145c02d84050b9a043c20f85890be60c3432b818d17e6340c25882de831b16241a98c151aea0c6c2d0878d0ec237c437e84d3095e35845328119083618640c68e8511f50c6e1a98d750cae162418b831b11fe00446b043538cae0f4c2ad8f4a8637195c2c4840d06360c5c3b384d311fe10843ac84af1ac235d46c98c6b241a0d4c480430d8b1230fc1868d78883f35c4670841f0eb241fc6db83f7870a44ca087c5130bf2036c131860101a20be4087839f8b120c36258865b05bf4364122c75f0ec21e2c212405b880a145c2e6832b0bf232d46a4851319ee0b7c0a7874107ee07dc23d8a5f0f4623ec1cf805a829f354c6ad86570ef241fc16f8d43029e04248998605048a0c3463244258b420c5c3c344058a2e10142124433890a1852212c09b0bf217fc67785171a4e036c0f6829f0b9a296420687670842144c69544218962156c878441f9ae243646a94419a02240541f983a2870714f420c401786060e0a006c6190ff6003448083c903ce005a20cc4b70105105e1168e2a8827105410e440f8be62542082c335020a39d2088c0db022110363c4875b099a134c32088088173197c05c440b95de0eec58344058bf20402201c3070052032c1488efa82170c1c21a845502160cd419985bb0b7a16dc7aa86610cee399417f44018cba09741d043fb84963c22190c307064211541bbd111066905be2f9816e86ab04bc1aa42e586ee0b92125c02b0032092a1fac17b07f50b562f982d484b71d6c34187890b42191418c84cb0f5107d604781f4815300bc188825b1ce9016e1e5805b0151041e055854d0d9e041c0e3400386be000a083c1071d1d04ce09980a887a315f415543cd879a0f4488043e78c022a3a1c1c58903fd003e25b800f0959004629f8403002103462fc86011699015e20d8056813f126c1f3880d0a8a0e0c31e820308260c72008c41b00220344327809e87df17cc0a843ed8bea277a1ecc5f9194d0c361b48ea2813717e404d42b183da0ac2165c30d05950ce630085ff16790ac661885fb17f1093e13380be83af0c0c0e640eb849e03aa024c0db009102de32980b6818b198419c40a18cba0ac204fc09f018a0282042c1d70109054e32c8152872b00ac0458e9683db17fc0f6429f8bfe17e469f4005853e149c6f0835f00090e2e1148b4c83b70e541c540539e92076c4ae405189a621f4028805312610ede327864907d90d6e25b853d076e0d6a1e8c3d914d10f362a389fc877f07ac42a43b79f0e020a021c41b0ff614fc008812708ee034c02143ab893a373216fcd531a860f4c67b40b381662d8416f43958bfe1804549438b953a180c57b406b80d62ec2032c65d00c90e2604581c28227036c0894379976a17cc5d943718c020f42132c33502fe438205cc26501710b36047808b01860b321b6c02b005a16721b1cd3d14f10d862c98f6e86bb04b409b8034864f026c2fd8d2e863f17ec2fc8ca4862b17f42fc8a9c851312cc58541e383c60a22184c5f9160d0a2659685fb15ed08e60058321047610320f1c5ff03c5036e18f8315064e153423e823901b61984184828881b70c9c18f85cf0ac6036c5de4069858a01a2193c3150a26065c193850d062903f61c480fc865717e4194c60117310c5618a830709ea43840cb812f06b90c56870832b062a0ca2195d0e106c20cac28d4361860e04c409c83151ce90cae28a85190655) (q (ReplayFast.packedGroup 6 0x2a82127c5f9164d08ce2fc8ada8437004400781ad05e20d040104215802208543008217842e0d0419d8956842f256459c4215801e0f9c3008e2f151507be0f7821506820cec4bc421597b20cfc4cb41ef92962ac419e8ad283d707ac1a0833b125907ae497833f143906ce1cb819387322f3a049c21f032e0044007821501260cf41a08f6a81bf037c08fc261020901ae15784a28023003c00885130a2e0024123811f03661abc035860105de395c1bc406b8ade18042ff819300d6393484383c516f60eec80b41d9977a395c03841b38022047c00485170a26003c15581d90b920864300859f032606cc0fa836e836708a40d98e570671064e3c08e570435047e007801103262f1c00485170a2607ac08f8601168a2e7c5088b9103ae2d6a08fc5c9178e003c00482470a2e144c30081ef023e286c5a78ba716ca075c5cd41ef96fe282459d8b7d03ae2d4a08fc6010012144c0f783bb023e2d041a98b48823f0eec2068767023e2d5c2048a0c823f1db42108713142a047c5af41f5953e0d4c54b41ef8c02002428b85130f022e3c5ca821b167e2d5432e81fd0ab60f4c2c48303203622447c183c9095e14fc20d82031dae18d42f541eb801207a62fc860101a20acc17a8b9903ae2e920c9c0090a2e144c15581d90b9207a41b781930c02167c54b8a9f06a62a520ecc1d9035907a61558217044e08a40f3cb4916762cfc14d8b4083b308a406841ad8bf218045514011801200420bdc2470a3615bc15c87010d8a0f4438241798556085c113827104ea08a45a185571e1503860bc816d1d9d034e0a8822d154102662fc8952802300440078371034a00442f9860112cd00fe01f8336800f1b1427e8007014e15f40e74007800e0982042c2a70c6e18ec2e488a1054a003c123850d013206cc3628085067e07643628025017a07ac115817a810b2284362850d001e034c637856f1386029c7759023204a3ee413080e108ae00bc04281ad1fc1034e3628287004a02f4069837b03d6270c1f58fe11dd6400c811901b201e0d3c1f98986836708a46f540999142003c12380990d8a103c0d981d9904231820d9c00f1142091c04c86c50a1a17240f4802482f705ec77540998132024a0d8c3c50596079a0d2c33f07dd06860078145048e01e47558c610c0217e44b440c1810616dc1ad405d878a02fc80280c11ebd01360a281ef0002082c15e8f9a80273e3413b8ebe8023003c123865d002601742e481fd0022395c14c82b9078a0e4c31b863b114210c418e821d08de06840e781a5014e01340bd857d074609a477141a5844e099c114803b1675068600781da802301742e4865d0026004428683930c6e10c410e80f9063a105420e827c81f30dec0b1833681df401413b8ee2810309c413a8ec0802301742e4865d0026003c123851b072618dc31d88a10862004476b85e90d2e3d3c62883b709b615bc11f82870102073c00f88c7014e15f415040a785c63baa040c56f048e020404c81b903b227e4500855713ed026615581f3118d020612389c3012624a47cb81b31fc101e604c80a680bb1974009800f048e0e0403c81b11cae128c0398593010208cc28681a5072622841c7827b05f603bc1028147006e068407c81cf03ea017207cc3c5017e03e20d0c3c5048e0aac0d082bf017e04040e782291841069603985bd0cba004c2dd81a4809b0f141658419009908ce32e80790572146a0fac17102f63b3a053c42705863b7204cc27104ce09d47774093882e07d203cc65d00e6164c053809300e619742c9808100f2029c28681450026003c06381a7114203dc06482a301323d842dc838f04f632242848c6712020b1203cc0730b261974053807901270c4412f82ce80f3029c286814509c6197403985930102004c0078247071a0dec15181a701323d8430f85b904f632242848c671202128c1e282c50e9e04d403c8a03012608cc0b6805c80f300047c58f911f2a3e3c1058078826b0f144638135049e0792162c3c5048e318402e82cb0342405213dc4f9046907d649c822912ad07be5018f651d5d0686123805d082e073c49c40a78a363d6403840998b2603c2040c02f003600c471a82fd0a3501ce00785d080b7006401683cb0052051c06180cb019a143c51c805b03361d8a030c27f050607d202dc0c3003245a4014808f0f2e0264039827a801f003c2e788c3001e173c06685cd0122023c31485ea800b0c3c30d805b000a0bac030405b8b32068403181ef014e0202007c5cf001e370c02d829d977a0e741a5405b8b9e016c6e1800e80b72ef42e7800f00b6395c6e1834a83cf017480a41d39202186414381e71f0e0cca094c3131d2501ce094807280b7016c0078dc300420b140f982b280eb106c29f86190a6a193c329892700ea0cca0bbc4a303a505960bb81711efd009601290df02c907667cb81791dd5074e1a4805d0e2e413c4499040836b05ec0bb8eca810714f4041835a832b396c70740838c9e139c49380828023193c3298194801f00442e7800f01b60b5419e8c3a817b249c1df83828023173c02d81dd001f173c007850f01b600442e6850d03b217e405e418989160fd205ec2d7017a2fcc19e8c9e817b06242c4832b0cae0eec2ff80bd03f22f8205ec65d067a10340818ca70efa332c25e841b05c214fc30c86510aa2156405e40118b9e) (ReplayFast.packedGroup 6 0x32c41e985ff194602ec330830f145a02bc29f8f831956406c88883bc8177162462185f3060632cc448865d095e0a0484381d321b61862039c0490aaa0042032c0490016144c2e480450022003c2aa806500e62aa45788ae315922bac67f809b829e162412d859f081901ce008800b008a01242e485130aaa01940b3800f077601cc5568abb06a62ad2039c3bb081a1d0c3b3879100e62c5c59884b107a6196c45c858920ee0fe427885af0aba123440e4073877610343b38073077610340a785f30bfe2c4c57a865d210e07dc4fa407395ae10845674065801e2b342ff8af3001e17cc582865d210e07dc4f940498016144c022800f00e6026c024824f0bf202ea024c5a3017a01242fc818704360554032418799820cec60a4155877612c46c885f30eda04fc0c686590ab61d643ad87c5091a12043b2814f226613bc4578155030d075e5f4833b192d067e84382dc809302f42fc80488327302c19d8cb682bf2f9c19d8c94821f2ffc19d8ca8817b003c0af80bd0bf2102c56d810f1629057e0078308813701cc2d180450016003c5e3815f049e063c2fc8d67185231ec2f982290606368c0e6865d0136421c539418f8bf235220afcbc702ce057c0c785f9032630fc6bc8c91045217cc1818db9053e073472b8a8883270e040c98c1517e60d1c1dd85f3027e1c5c0c684810e8e185a0c9c2290326340c63583bb060617cc1078d7514ca17fc72b8d2a832717cc2ff819319de347c62c8e570606073452841938eda1f14364418f978e17e46a18d5b18ca17cc2ff8d571a4e1a6c72b8d4514be063c6408b1c82bf0e040b3800f06921c5c3a385f9166e2c1c2058aef162a18540c685f30902185a05dccd5067630a204ccc03067632b2032cc3f067633a2024cc09067632d2022c5170015003666086b119d1002e04c800f0022002c00690e1032e08ec0048243043e0464183851b0176057c2e48321025e01940eb80450682064c2f983bb056e337a022c049008a064e2f98192808b17cc1dd8045210e02ac0cf86f483af07841a08d7682bf0044006800b0132146c03981970476090c183815f001206b62fc85f313ce0d046724193993a0d044d54099801e0044005800d0132065c11d824321c20c1c2f98b250a3602ec1178065025e0c8204cc00f001a004487081970476002412183070016146c05d80990b920c840978065081e07e42f98ad8813300340078009046607e404c411783ce2b5a086c9c71316075c49b400d822e0034005851b001e07bc0c9810d035a0d042ff8bd10be6054432e908703e628720d6c117001a002c28d800f03de064c086896d0be617fc0a889710cba421c0fb892c821b172419f833b131a04344cd83bb04621e343b084d310fa36cc35789948327003c13e85c9001e06b40b7819303e906b61c88ac883270eec2ff8193067a2b5c56585890cae1a6c0818ad08327253c4a185890cae1a6c081894882df2b3419e8944822f00442aa800d801e00340de40c597a60d044b9400d8016003c00680c50bf209a2062c00f023a003406285f9130217cc0a881ed1cae07cc51540c5867e08a42fc89bf135a262c1dd81d503ba019c72b80fa801b003412740bd8bf22cda006c0990bf217cc59981e31cae07cc4ff400b801a239c0048011060e002c11c84b921c204c4032816e802f06b41a0897c801b004400782150a1a17240068661061e0314516837d09aa045c493861b0049003600b800f0aaa07d40f785c90a1a00340ad8f4f0179056e4ba834117a902f632c80bd068206b40c98bd70b120f4c4e981ff0ed60c043c7815b077902f64b6896f12fa25ac4bb8109190e274a006c00f03ea07bc19f833b131a264c4cd89850bfe156c2f985890606263c4ce889103fe12bc4ca800d017a0eda00bc00f0aaa005c6f18f88802f003c2aa81f503de005c13ec93b03f22a9a00bc00f0a1a172413b827d1e9e005a13ec947067a2b3a00bc27d067a2b5c5648abd002e2b4213ec93f129e24f44a4814f0b120c0c21642778cae196458841f583ea09c64d0898306822f8a0fac1f515b909964a08ac9067a2aa210ac00f04ca0852134c9d9067e30a2132c22d067e30ec7ac81ec845b03ec7ac81dc844f0a640558b34842b078c7ac821083eb272c4aa41e7929e0cf455a41ad93360cfc5ee40539c062d22008c05300220c1c08882648023004410a805301a21724289800f035a079c5b7833b1c91079e0f38b6706760b4a0f3c1f5067618040f38b4e83eb18045b58b7316f20a6c5b641ad84d20e9c0d683bb0c0207d455241ad8c022a52068c00f01a206b210dcbf30676327a068c2f10676034210ac51700a5084e109838b1545084e113822d1571076e1e78a99044e2d0a06fc30700be037c19280970127444473a405f860e065c870813b025e10a473a40538126004410d81db00a62dbc1a0860112c1014e0088093042a086c0ed800f04e2017c1a085f30c02014c4b3865d210e07dc495405f8a3617241838411060e065c87083db011204ec02f89150852084c198833509fe2ee4330865d21fe1b9436386f70446169c14942718126086c0ed82710682014c2f986011eb2259a138c01116ea3d6417342698c022a6a0edc5c9001e09a42f9860103b62a4454a8939153e2a841dd85890cba1684843878d13da1d844794269801e17cc30081db1eb2)))) (q (q (ReplayFast.packedGroup 6 0x30c048808b005a00a400c808f005601f41e5803f00a623842e4826100f218dc31d82410295014e005800f07f6002c007823d072500fe30083fb103d005e28b80118016003c008803f005200640158197049243840a18009060e0244045808f08fa110433182d10b92005c31b88890bd639b419a836d04f500fe28680178012100a008c00b0186003c00c915b019a032c045802d0052023400b80110a1e055c28a83e50796051c01f805303660eec02b85c9076e3b7c0d281c30615015e12580c30032456c16682ff042e23bc07740538016005c0088515007e143c065802902ae0244015800f023a201402b88e10b92014c1308c89035d015e00580110a2a143c066802d07ca016c4614011802e003c005824b018600648ad808b00520234008814700ae0e240f581b904ea1f6202bc00b0032004400b800f0496030c8ad8091011600b4047802b0796015c47085c904c201e431b863b0bd6052a02bc0570022005c00580c3001e00648ad8065112a15041fd823d03410196005800f0ba20474125806512460e52032c00b0122004400c802d00ae0f2c04580c3019a12ac223800f0ba200a40a380170496456c065823d032201e42db85bd0aea05e419681b100262ee407040578022146a01fc7e5067e21da008c50d001e002c3eb80570022005c061801922b6033406580910056023451c85710f4201942e48261076e00fc6448dbf06fd019612580c30122022c04782cd03be0bfc10b88ef11ea0b6c73c851f2015015e00b800f0016092c061801922b6033406580290056143451c804111c2172413083b71cea01e476f864d05720212020c00b001e3e042e840178016030c007801922b60334045802d011a005c28788050a2a1ffc0a2883107ca0f2c09e40178016003c41187d1067a20ac08e8825107e005c41a812110620eec20681d50e8623bc0c4881f11c2214a00bc83f0fa2030c00c915b019a032c3eb818b0a1a20ec41c8a390aa60102006c1a900ea160402b400b80160e9400585150a1e146400780650b920144006806700a6005c2aa81b2802f02f41dd84cd0ebe1d643c587650aaa0044138807702b6274c00b4077867e0cec118899a80a71464287800f0a2a172402880bd00a601dc1dd809b17d501de266875f0f16180403b82311759014e02982d301370cfc1ba4053877613343af87590f161d9430080530b4216244b2833f1691014e10c822900a6274c5a04067801e002c28c850f0a2a01942e48051001a03042aa8e4b067e18044af4051860e037c870811f0476065a006c00b0a1e003c03285c9001a0a2428c80510022099408b81f50776162413b84cd02061d64556876513a5014628c811d0aaa143c2e48515048e019c2f980510a8e0e4c45086970cca034c362406786de2b944a08aa9157e0c0c16c4051877601443af87590f161d9403385890b42180410c8a9713a6076a033c601153d003628a850f0a32003c0068afd15562b8457d8b03023a12d42c48ac1060622442b08b0880cb002c28c800f0ba20194033800921c202bc0cd81ac80cf002c032809b0a2a143c28c800f017617e40ef811d00ce0a641c98a690d32228405583c502021bd2033c0bd00ce133c3ac876f021a031460f410d867e08a408640c5982a30fc5e68115145502f625984b1181a0cfc4e040bb8016145428c85f90175026e00785150a1e146405e8307013502f628c800f017a011c0de40c1818a0cfc19d8990817b003c28c81bd001e14542878519023a17e410981e8817726fc19f8c0880cb002c00785d100ca4384057819b042102be00485150a32042a04dc05f0821019600585150a1e146400785f912a62ae45838b1f08162c5459b8d61081a19642b081711c75011e28c811d05320e4c7058a68808b0a6406040118022011419f833b132901165eb834112ed00464a48ad1067a2aba006c16f1555002e008800f00160114870819701360034870819701360eb40198137025a0dcc289817f050a01941b480b9008e17e46d24047831e17e46b38d11008e364432c86870eb1026e2e48098801b011400590e1023213d40bf828506d2003404d85f903ee2a2204dc0090bf233a2006c51300120dcc27a800d0bf2026c03981f714c9026e0fb8a5e801b17e40068cb4813305fc0324073870a1ac2032c30706ed012632b809a808b002c008800f008a01242e4851300ca15540398099015e2fb419d8c98815f0eec0578c0f184a36441e9865b04e502be1dd833b19a232ec1188dcb1b2102665918b0d15622b9c2c4865b096236441dd824480e7026457f4065801600440328073015e02ec05e8bcf0bfe17cc5f281510cba421c0fb8a1e817b144c0eb82290676328405e8661061e067c12b8c4f0be60da42888c9c817b31042f985ff0606327464981cd0cba02f205dc0af00e60194024800b0a26172405d810f17aa17cc2ff815117ee197484381f71445043e1dd8d910ebe1d643ad8765021e30e41e9865b04d9043e210814f17b902ee1dd85130b92059c19d80bb197e330c2c486570462040c3c68cb90ec21bf43578256817b421c12b40bb877610343df833b045236443af878b0462168426f8ce30c86063409f9133041e115c70440af80e60194024800b008a02bc2ff8bf517a617cc0a881f70cba421c51040af8a26043c0c9855b02be172400782290676) (q (ReplayFast.packedGroup 6 0x1e8a00ec54d01560ba48ac86648037001c00583b8800f370c000c0070a1e000400380770026172403885c9000e145428c801b0726011c14c80c90cbe160c17d8343141e028c29682c101ce111a00dc0070016146428a880b028a14642a2839311423af2000c00700ee0004009c00b0a3206ea000c0770ba200c40038519023a00041c982990d5e0bdc1e64001800e145428c800b1016051400980b30002025414c839311421b040128c6080270a640038519023a07f428a800b028a0f14009831d0c6e2284218823f013644d40204013800e145428c800b1016051404e811d048e006c0d3815700264454025801d0416098415181351f15004e63080131299006e123802f003609841519115016a01e4026805c806301dc2e88007093610ac316857b0a32047401883930532395c843831d11420a940b5870103921b942278087092500c600385150a32047424d854500620e746e680eb0072127420382030576095201cc09f034618aa018c01b00620f2c1ac803904aa02b420d83aa81432c04602833f1375027654e8b47067e258a046c9bb195e0cf460240778b9e0a74003406d8f86162a02dc5530966196c87883d30ece1da47a587710efe0ec40ae40538eda1f140844011980a0cec6574007800e004402d800b007f2ba41c38c9a8023016c003800b00fe001c036801100b600fc0b3800b010217242898075010a01dc301806506762bdc34d805280cb30cc0328c0480a72cbc5598b2915ee2c6c0298b01051209dc0a783d313a63d2c03987710ed20ec4091877f02ba27ea042cbdb19ba229466b8caf0107156c3b6842118a61f143b3848d090244cc3ad86cb02462d42040cd55186101fe6118e3f199d01de6fa8b4680db002c003805b00d901d66088cbd06762c3a036c62d05e20c542fe907880d305843d440678afe1acc6e2405b8022144c00385cf007e01a42e7819d0b9e002c2e6805b1ada36c466d8d4d00cb1db43e283f680b7002c2fe8bc117262eec12c8ba0807f145c008401f9c66306a008c00b000e007c008403b982232f419e89c4806f38c4619402193662fe419e8ca4803f002c2e781ba802b308c667833d13a900461788021067a00da003c0070b92076400a8bc70016001c2e485170b9a0044289824700762ef4038801f06c21a6c30f815906be0e4c07b80f3007d00ee5978ab3164227ec5878b0102461b3200ac00b000e17242e6801500420cfc01bcb470bfa30c200fc5930e6a03c200ac3151659001e00382472242001e00580150b9e001c14c801f0a26145c5e38393071e0d1417b863b0c6e1abc7c1803b00b60ed401b804b0306081201bc037007e0ffa02dc26100ca00745d786630162071a01bc431006e00fc590403b8a26421c72b8133044601f403f87010e0a15f4110401f800e0a6400a85cf0016047402b8393068a18ec31b88a10d5e05ec286801f171600de218821d07fa11bc01b81cf0afa01d201bcb2f160202fc4c48b1a803f421c72b854d0d8a0ffc13386c704c200bc5d78e1e800f00542e7800b000e144c28b8bc7011a0f141c7839306f618ec31b831d047e007c0c181810e920cd411b813500ce06e4537401f80160da402d80850136020c03b83b5034e007c0bf814900da0fa410680370076020204dc41d043902167c18084811b005400580070a2e2f1c28985cf071e0e4c1bd863b0c6e0c7420980830d36002c1b4805b1f0644d4042924703061d240dc826703c90216005836900b600fc03bc261065e007401787e0807f073c03a857d07a9001e00a85cf001604741c78057007e051428d880b010a0f141c9863b114208fc000809518c20cbc14384ff026a001c03b4085802a002c2e7838f06f6015c08e8393068a18dc209808303e6258c2fb89de8107284c2fb8a78807f00542e7838f06f6002c02b811d0a1a00fc1c9823f1e9e44d45c588a10c6e1a5c0fe843109b61364020c04100ed00fe286838f06f631441ef865f0ade0e4c45087010afa1c1201bc26704de0832011c267007500562e881d90106008c1c9828307c22f1c1da81a705e6113c14682630702059c1a4871d0d1e1c6471e800b0a2e144c7c1834b177a10ac04e84150ba605d426380a1085e139c0318015052a05fc01b839b11ae3b1401f8f1c81071a6c1a5402383b20e4c011828301f20bcc146850d0016020c154834a810705140108c6109fa06d403480dd1b62155c6c44023823a02a41c98283051a0a8c0ec8022804f066401381c480470e3c1bd851b023a020c1c7837b0a36002c13183810ade005c04284e7004502163828025004e3d640da8176810308945c0407795d204f44fd4075814e0b8c145406580ca0982033c1350372297452a8a7d149e298c182843280cb03a4456405b965e2acc4fd8b21161e313c58040138102004a02bcc2316420cfc4ea4053965e155c58d40418082074419f8a2680932cac2fa8af68083094c4d4403f875208ac53e81231a9d005e1d48a7d1b3e07cc4f14011818e2392007c3b11001002e007800b005600640088017060e01042e48261066a05fc74f8324802f002c06180190056003c125803f002e014c2e4807d04c201e47848e82802f002c0088513001e20e4005803f001e20ac0088519107e005c41a882300a61724424804910b1014e01f800f0016092c16680d0807f005c007800b0496) (ReplayFast.packedGroup 6 0xd94403825d095e02dc16483d706d20054516854f088e11ec00f84cf0eb21d6c83f877d004229f40fb8d9e80430ea42bf866d0cb2359200fcd411a9e054c6a3401b832e16f42dd804f0016146409c84f501b605fc14283691cca0dfc17f80e30cee201c00a80fd149e07dc686401599ba32f465783dd199d004e0008005001a0c1c06c8001022200160038001060e004c8708105025e065c06d805f0476016405c826b01ae239c0018015033616f400d864b0cc2001400f83c5075e38646fc8a0e803f036c1aa817d1249006e00a86990025005e66383411399005600081850027000406d8003000e0034085800b000614541dc400f832e0002006d0e10001001e000800701b6438404c8196800f0c1c06d805121c204c4049819680070024000c0030a32000c2878001000d0016326926d055a00bc73a400180060014000800b0b9200c400f800b0a2a0034009811d074a006c007854703361a641c982991142009c01b86c3002a05c41f6400f8ac2028432c84b11016133c2d685fb0eb20ff400a907f0a8a1994336836900f5001e002800100160a3c0dd4003800e00140058025000e000c00280010016144c14785c90062003c2fd801593662bdc19f8bf8801f15341134007802e000c0028001001600840dd80750b92145c0408007001e12c403f803f0102122c055854d002a156c30a857f07621df43d1875b00d6133c08c8fb68043005c00180010046002c2e48299071e0da401b8327004227246b6402183e244cc0a987bf00421d6c69b8d4d1c26346201bc0ab0a9a2cd2011c0030a96000400b85c90d2e008c5354031965a30c419f89e08047152c1134017800a002c00b807f037601d401f801502ce145c003808500ca0cec42180831651005e002828f000100460118140800700140058003002e06ec2e485170a2600fc03a80070376059c03f8015010a019419d8010802f000c2aa8000800700140058003002e009628981ba802b2cbc00a8c32803b155c87b90f4802f000c00280170a261a6c15880fb067e078a00bc00b000a000c0128017003900962898056803b002c1e185131016028400d90f50eb21dbc00f8897003a110c641401f965e30cc19f89e28037006c60d401d8aae43d43ac875b20fe1df41c7857f06d218bc337401b96360cfc4e640178a1a000a00ac33b19b9004656a89fb024601ca007c1e3063e0cec158400d961e304419f89c48007002c002800300fe020401f848b00ea17442d181bb0a2e00ec003855b0cb2054c258876d0c2a15fc2f883690f8a1bcc1d9877d0efe1dec0d5875b0ed218c436584ef09da05a40a683f10d760cdc199825106020c3c33a8591041209e456a80531585001e0088b008007001400085d100061a6c5358393071e0bb41bd835f01aa10741d04003800e145c00285d10002002c00686970006153a006c039071e0da4006801506c630ec627801f1ad900361ab8d4a80070e4c1c782ed06f6000c06a4007800a174400082e50a360114005851b000e15bc00b822d14d6174432e86970b26135426d838f046a0592003cc511e9e192c2b780170e0a492404480ff110500162e780050a1e001c00680050a26006a006c00700020014286851300160ee42a680ab020e1e143d180a500d500162e780050a320032002c00f00160094018801d004a003c00289c900160c9c2e6800b1a360d342fd86af1a663494696855318a5001600789c90016003c19385cd0ab6002c0078021000200746e18025000a019c68a401d804a003c005801d006336746b68d191a6e072c6a684331b610076012800f001a002c0b380070076002c2e6801c80430d342448cec803b0c9c01889c8801f003428c800d02ce002c0078d9d1ada346448b8c310a2e17340108d4c801f00dc000800b0b9a003c6b28d6f19fa35a424580670aa20ea42f88d6b0c32106c15a864f11f611ac093400f800200dc006801d0a2e17340b382630016003c6118d0d1b3e351c6cc8ccf096200f46e78c78807b0f4c30686591ca60dac3df87c10e461da43c981b706a213c43a6803c801f000401b800b001a007428b85cd015610ac0208d1b091636ac6a785f107a6016c6d78201001e362a020c00b0cb2001464d8bef117a3454679860d1c2e12c4039818d0f7e046c092831900d100162ad800b001a059c000848b00ce010400284228083122c2ad806702a602141b58c7e806f002c003800d02ce00942e680371b3a29ec0fb8cda806f002c00080370077367c53e81f719b900de01b80390062007a01ccd3b1b3500de01b8d65197a07dc53140378062308c6868a6f1a8e366409184b10c1a0f4c267875f0eb21e3c07a88630752161c02140318062326c6798c5500e500c62ad848b00ce02140fb8a76804b145c00640219b62020c6d4401f8be235aa00acdb10be236ba006c00b000e003400a401b8016005612685fb0041003600a80a90a2a00042a28a2d001a066c05587851d2d0036003800b002a151451685cd006e002c01d8515011a12c440584cf0eb241fc616824d1b8a17c42b0801f001a077461d833d19b1005600d80150a36152c34b8a6a802b002c000801b003a005401d824d006e156c2e68c2d004a385c306808d0f7e1f14258875b0eda19a4267816d135100960058c2d001600ec00a80370ab60934000801b0156019c23d889909ba))) (q (ReplayFast.packedGroup 4 0xc287850d095623740a383cb088e048402a88ce8007000400c80c300161fbc19f884522d222fc2e789191222033406588ed1472196c001819509ce0da476f891d122601b433540038116023c030827f050605cc435400180020c1c0028007001a192c33083230006002431c806f04be436c1ae83e30d19000e000800d032e0014183832300b2198c00380db0016004c001850f0b921434711810b001e08ec13583e3002a0d5405580e3166900561e284a30781003e00680070b9219745de400d800a000418380071bce003c0068059002a08ec01a812b0b6e04a200ac00101b6001c0028307001a003c02c809708520d9c1674013a2b6013c8868330800f0014000830701b6001c33081970006444419a833102c60dfa003c0050002044c0028001060e036c005800d02320024287850d2492388c0678e25000e04a419a833102c62ee427f83690cca0c8484381970d5e06fc09d806306fe315c024801701da43d423d875920fe004c1a08cdd003a333a009c9dd13aa07ec4f140078002001406d800d0a1a223400386650642065c0e0888905a1001e00080db1c72003a002c0070b920004002800d060e0364002800700020034096813700260eb401980b906ce000c0cb804f0016146427a8139006604dc08c83070b76100400d86611b7e) (q (ReplayFast.packedGroup 3 0xc002830701b60334061801900160dcc2e482ff095601f40728019114e0b1c07e88be8013000406680cb000a001c148830701b6030c5188330800f0024002c003000a000406680cb018600b400c800b108a092c2898517079622fc03e83e5000e17247c040079462174403c863b0021001600282070001001600080cd01860244045802d00520064015800b0a32144c28b85cf1206244445f8bc311da0f2c48c84ab09160f4c2238297119d000e000800b0fde00144538003000e002443f4007867e17344224005867a0d0443f80db1089000e004800b00021fbc06680c30122022c0168029003221fc19f88450b9e) (ReplayFast.packedGroup 0 0x404880cb0006198403d800706fd000e00185130006146400480070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41913 : (runProg 6 (evenMask 217) (s41913,get4 s41913 0) p41913).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h3 h16 h23 h28 h46 h54 h64 h80 h87 h91 h94 h100 h114 h124 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u91 Z3048 91) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s41913 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4056,Z7507,(R u1 Z4 1)⟩,⟨(R u16 Z783 16),(R Z4920 u127 127),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1876,Z5374,Z1876,Z1876⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6136,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z192 u100 100),Z4294,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1002,Z5048,Z1002,Z1002⟩,⟨Z2035,(R Z5573 u114 114),Z2035,Z2035⟩,⟨Z3328,Z6572,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z398 1),(R Z4650 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5151 u114 114),Z1235,Z1235⟩,⟨Z2226,(R Z5676 u100 100),Z2226,Z2226⟩,⟨Z3527,Z6824,Z3527,Z3527⟩⟩,⟨⟨(R u108 Z581 108),Z4796,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1606,(R (R Z5252 u100 100) u114 114),Z1606,Z1606⟩,⟨(R u108 Z2485 108),Z5820,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3762,Z7054,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4126,Z7556,(R u65 Z24 65)⟩,⟨Z869,Z4942,Z869,Z869⟩,⟨Z1919,(R Z5396 u127 127),Z1919,Z1919⟩,⟨(R Z2872 u127 127),Z6216,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z287,Z4442,Z287,Z287⟩,⟨Z1067,Z5069,Z1067,Z1067⟩,⟨Z2076,(R (R Z5597 u100 100) u127 127),Z2076,Z2076⟩,⟨Z3384,Z6672,Z3384,Z3384⟩⟩,⟨⟨Z456,(R Z4706 u127 127),Z456,Z456⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5172 u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5704 u100 100) u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,Z6869,Z3589,Z3589⟩⟩,⟨⟨Z631,(R Z4837 u127 127),Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z5279 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5844,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3824,Z7139,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4166 u114 114),Z7624,(R u1 Z40 1)⟩,⟨Z904,Z4983,Z904,Z904⟩,⟨Z1963,(R Z5509 u100 100),Z1963,Z1963⟩,⟨(R u57 Z2945 57),Z6360,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4494 u100 100),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨(R u54 Z1092 54),Z5105,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u121 Z2125 121),Z5622,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,Z6737,Z3443,Z3443⟩⟩,⟨⟨Z487,(R Z4756 u100 100),Z487,Z487⟩,⟨(R u28 Z1411 28),Z5199,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u126 Z2384 126),(R Z5755 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3652,Z6898,Z3652,Z3652⟩⟩,⟨⟨Z696,Z4868,Z696,Z696⟩,⟨Z1743,(R (R Z5302 u114 114) u127 127),Z1743,Z1743⟩,⟨Z2652,Z5968,Z2652,Z2652⟩,⟨Z3883,Z7232,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4206 u100 100),Z7722,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u87 87),Z5022,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1996 7),Z5538,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6448,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4571,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1205 u23 23),(R Z5128 u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z2187 u122 122),Z5644,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3493,Z6795,Z3493,Z3493⟩⟩,⟨⟨(R u91 Z535 91),Z4777,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1496 u94 94),Z5231,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2413,Z5793,Z2413,Z2413⟩,⟨Z3713,Z6953,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z725 7),(R Z4891 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1791 u3 3),Z5349,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2758,Z6052,Z2758,Z2758⟩,⟨Z4006,Z7317,Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4074 u100 100),Z7517,(R u1 Z12 1)⟩,⟨(R u1 Z821 1),(R Z4925 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1893,Z5379,Z1893,Z1893⟩,⟨Z2827,Z6152,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4392,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5055 u127 127),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2044,Z5578,Z2044,Z2044⟩,⟨Z3351,Z6592,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),Z4662,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R Z5156 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2241 u123 123),(R Z5683 u100 100),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3548,Z6834,Z3548,Z3548⟩⟩,⟨⟨Z602,Z4822,Z602,Z602⟩,⟨(R u28 (R u16 Z1623 16) 28),(R Z5262 u114 114),(R u28 (R u16 Z1623 16) 28),(R u28 (R u16 Z1623 16) 28)⟩,⟨(R u57 Z2509 57),(R Z5825 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3776,Z7062,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4139,Z7582,(R u65 Z28 65)⟩,⟨Z879,Z4948,Z879,Z879⟩,⟨Z1923,Z5400,Z1923,Z1923⟩,⟨(R (R Z2876 u87 87) u127 127),Z6244,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z291,Z4450,Z291,Z291⟩,⟨(R Z1073 u87 87),(R Z5076 u100 100),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2080,Z5608,Z2080,Z2080⟩,⟨Z3390,Z6713,Z3390,Z3390⟩⟩,⟨⟨Z462,Z4733,Z462,Z462⟩,⟨(R u91 Z1378 91),(R Z5178 u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2330,(R Z5719 u114 114),Z2330,Z2330⟩,⟨Z3609,Z6877,Z3609,Z3609⟩⟩,⟨⟨Z647,(R (R Z4843 u100 100) u114 114),Z647,Z647⟩,⟨(R u65 Z1701 65),Z5285,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z5854 u114 114),Z2633,Z2633⟩,⟨Z3835,Z7153,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4172,Z7667,(R u1 Z45 1)⟩,⟨(R Z913 u114 114),Z4987,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1974 u118 118),Z5514,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2958 121),Z6380,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4510 u100 100) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R Z5115 u100 100),Z1108,Z1108⟩,⟨Z2136,Z5628,Z2136,Z2136⟩,⟨Z3451,Z6743,Z3451,Z3451⟩⟩,⟨⟨Z491,Z4760,Z491,Z491⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),Z5203,(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨(R u126 Z2391 126),Z5771,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3663,Z6906,Z3663,Z3663⟩⟩,⟨⟨(R Z703 u94 94),(R Z4875 u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5309 u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z5988,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,⟨Z3974,Z7266,Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z157,Z4224,Z7784,Z157⟩,⟨Z973,Z5031,Z973,Z973⟩,⟨(R u71 Z2012 71),Z5552,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6468,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4595,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1219,(R (R Z5132 u100 100) u114 114),Z1219,Z1219⟩,⟨Z2206,(R Z5651 u127 127),Z2206,Z2206⟩,⟨Z3501,Z6801,Z3501,Z3501⟩⟩,⟨⟨(R u16 Z547 16),Z4781,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨Z2431,(R Z5802 u114 114),Z2431,Z2431⟩,⟨Z3719,Z6979,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z748 71),(R Z4900 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u100 100),(R Z5354 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2767 u118 118),Z6072,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z4018,Z7364,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4103,Z7539,(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4930,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,(R Z5384 u114 114),Z1898,Z1898⟩,⟨Z2836,Z6180,Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4407,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z5061 u100 100),Z1023,Z1023⟩,⟨Z2053,(R Z5585 u127 127),Z2053,Z2053⟩,⟨Z3357,Z6620,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R Z4676 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5160,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u108 Z2275 108),(R Z5690 u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3564,Z6856,Z3564,Z3564⟩⟩,⟨⟨Z612,Z4828,Z612,Z612⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5270,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2530,(R Z5831 u127 127),Z2530,Z2530⟩,⟨Z3786,Z7088,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4144 u100 100),Z7606,(R u65 Z32 65)⟩,⟨Z885,Z4971,Z885,Z885⟩,⟨Z1928,(R Z5405 u114 114),Z1928,Z1928⟩,⟨(R u54 Z2882 54),Z6264,(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z296,(R Z4467 u127 127),Z296,Z296⟩,⟨Z1077,Z5081,Z1077,Z1077⟩,⟨(R u57 Z2086 57),Z5612,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,Z6720,Z3415,Z3415⟩⟩,⟨⟨Z476,Z4743,Z476,Z476⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z5186 u127 127),(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z2342,Z5735,Z2342,Z2342⟩,⟨Z3620,Z6888,Z3620,Z3620⟩⟩,⟨⟨Z652,Z4852,Z652,Z652⟩,⟨Z1712,(R Z5291 u127 127),Z1712,Z1712⟩,⟨(R Z2638 u52 52),(R (R Z5861 u114 114) u127 127),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3854,Z7203,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4179,Z7699,(R u65 Z65 65)⟩,⟨Z917,(R Z4999 u100 100),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z5520 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4540,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5119,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5633,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3469,Z6756,Z3469,Z3469⟩⟩,⟨⟨(R Z515 u3 3),Z4764,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5222,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z5779,Z2401,Z2401⟩,⟨Z3689,Z6918,Z3689,Z3689⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4880,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1771,Z5341,Z1771,Z1771⟩,⟨(R u116 (R (R Z2715 u100 100) u114 114) 116),Z6008,(R u116 (R (R Z2715 u100 100) u114 114) 116),(R u116 (R (R Z2715 u100 100) u114 114) 116)⟩,⟨Z3980,Z7275,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4262,Z7818,(R Z163 u3 3)⟩,⟨(R u28 Z981 28),Z5038,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2019 71),Z5561,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,Z6492,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z364 71),Z4610,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1224,(R (R Z5137 u100 100) u127 127),Z1224,Z1224⟩,⟨(R Z2213 u44 44),(R Z5665 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3509,Z6810,Z3509,Z3509⟩⟩,⟨⟨(R u28 (R u16 Z552 16) 28),Z4788,(R u28 (R u16 Z552 16) 28),(R u28 (R u16 Z552 16) 28)⟩,⟨(R Z1577 u23 23),(R Z5241 u114 114),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2449,Z5808,Z2449,Z2449⟩,⟨Z3735,Z7010,Z3735,Z3735⟩⟩,⟨⟨(R u16 Z770 16),Z4908,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1822,(R Z5359 u100 100),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6092,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,⟨Z4030,Z7387,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4120 u127 127),Z7546,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4934,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z5390,Z1903,Z1903⟩,⟨(R Z2849 u23 23),Z6200,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z269,(R Z4422 u100 100),Z269,Z269⟩,⟨(R Z1046 u23 23),Z5065,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2059,(R Z5591 u100 100),Z2059,Z2059⟩,⟨Z3375,Z6644,Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z4684 u114 114),Z440,Z440⟩,⟨(R u28 Z1291 28),Z5165,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z5695 u100 100) u114 114),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3582,Z6862,Z3582,Z3582⟩⟩,⟨⟨Z621,(R Z4832 u114 114),Z621,Z621⟩,⟨(R u1 Z1666 1),Z5274,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2550 121),(R Z5838 u114 114),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3820,Z7101,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4156,Z7615,(R u1 Z36 1)⟩,⟨Z892,(R Z4978 u127 127),Z892,Z892⟩,⟨Z1954,(R Z5411 u127 127),Z1954,Z1954⟩,⟨Z2914,Z6284,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z304 7),(R Z4486 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u54 Z1083 54),Z5085,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2117 121),Z5617,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,Z6726,Z3427,Z3427⟩⟩,⟨⟨Z482,Z4751,Z482,Z482⟩,⟨(R (R u91 Z1393 91) u123 123),Z5195,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2347,(R (R Z5742 u114 114) u127 127),Z2347,Z2347⟩,⟨Z3645,Z6893,Z3645,Z3645⟩⟩,⟨⟨(R u16 Z663 16),Z4860,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1724,(R Z5297 u127 127),Z1724,Z1724⟩,⟨(R u116 Z2645 116),(R Z5870 u127 127),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3875,Z7212,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4188 u127 127),Z7712,(R u65 Z69 65)⟩,⟨(R (R (R Z943 u3 3) u23 23) u27 27),Z5008,(R (R (R Z943 u3 3) u23 23) u27 27),(R (R (R Z943 u3 3) u23 23) u27 27)⟩,⟨(R u7 Z1990 7),(R Z5529 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),Z6424,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4562,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1193,Z5123,Z1193,Z1193⟩,⟨(R u108 Z2173 108),(R Z5639 u114 114),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3473,Z6761,Z3473,Z3473⟩⟩,⟨⟨(R u91 Z525 91),Z4771,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1484,Z5227,Z1484,Z1484⟩,⟨Z2406,(R Z5785 u127 127),Z2406,Z2406⟩,⟨Z3707,Z6925,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z719 7),Z4886,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u3 3),Z5345,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u54 Z2729 54),Z6032,(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3998,Z7307,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z188,Z4278,Z188,Z188⟩,⟨(R Z993 u52 52),(R Z5043 u114 114),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z2024,(R Z5566 u114 114),Z2024,Z2024⟩,⟨Z3321,Z6512,Z3321,Z3321⟩⟩,⟨⟨(R Z386 u80 80),Z4636,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1229 u87 87),Z5145,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u108 Z2219 108),(R Z5672 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3521,Z6815,Z3521,Z3521⟩⟩,⟨⟨(R u28 Z560 28),Z4792,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1582,(R Z5246 u127 127),Z1582,Z1582⟩,⟨(R Z2453 u127 127),(R Z5815 u127 127),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3756,Z7024,Z3756,Z3756⟩⟩,⟨⟨(R u16 Z777 16),Z4914,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5367 u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6116,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,⟨Z4036,Z7496,Z4036,Z4036⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,Z7509,(R u1 Z5 1)⟩,⟨Z811,Z4921,Z811,Z811⟩,⟨Z1879,Z5375,Z1879,Z1879⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6140,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4302,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1003 116),(R Z5050 u127 127),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2038,(R Z5574 u114 114),Z2038,Z2038⟩,⟨Z3331,Z6576,Z3331,Z3331⟩⟩,⟨⟨Z410,(R Z4652 u114 114),Z410,Z410⟩,⟨(R u57 Z1242 57),Z5152,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2228,(R Z5677 u100 100),Z2228,Z2228⟩,⟨Z3545,Z6831,Z3545,Z3545⟩⟩,⟨⟨(R u108 Z587 108),(R Z4798 u127 127),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u28 Z1611 28),(R Z5255 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u108 Z2491 108),(R Z5822 u127 127),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3763,Z7055,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4128,Z7558,(R u65 Z25 65)⟩,⟨Z873,Z4943,Z873,Z873⟩,⟨Z1920,(R Z5397 u114 114),Z1920,Z1920⟩,⟨(R (R Z2873 u87 87) u127 127),Z6224,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨Z288,(R Z4446 u114 114),Z288,Z288⟩,⟨(R Z1070 u87 87),Z5070,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z2077 u100 100),Z5598,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3385,Z6680,Z3385,Z3385⟩⟩,⟨⟨Z459,(R Z4707 u127 127),Z459,Z459⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5173,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5706 u100 100) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,Z6871,Z3591,Z3591⟩⟩,⟨⟨Z635,(R Z4838 u100 100),Z635,Z635⟩,⟨(R u65 Z1695 65),Z5281,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z5847,Z2613,Z2613⟩,⟨Z3825,Z7145,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4167 u114 114),Z7637,(R u1 Z41 1)⟩,⟨Z907,Z4984,Z907,Z907⟩,⟨Z1965,Z5511,Z1965,Z1965⟩,⟨(R u57 Z2946 57),Z6368,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4495 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1097 u30 30),(R Z5109 u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5624 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z6740,Z3445,Z3445⟩⟩,⟨⟨Z488,Z4757,Z488,Z488⟩,⟨(R u28 (R Z1415 u27 27) 28),Z5200,(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨(R u126 Z2386 126),Z5758,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3653,Z6900,Z3653,Z3653⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4869,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1756,Z5303,Z1756,Z1756⟩,⟨Z2655,Z5976,Z2655,Z2655⟩,⟨Z3884,Z7242,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4214,Z7770,(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,(R Z5023 u114 114),Z970,Z970⟩,⟨(R u7 Z1997 7),(R Z5541 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3198 126),Z6452,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4578,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1206 u23 23),(R Z5129 u100 100),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2189,(R Z5646 u127 127),Z2189,Z2189⟩,⟨Z3495,Z6798,Z3495,Z3495⟩⟩,⟨⟨(R u91 Z538 91),(R Z4778 u114 114),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R Z1497 u94 94),Z5232,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2423,(R Z5795 u127 127),Z2423,Z2423⟩,⟨Z3715,Z6954,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4893 u114 114) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R Z5351 u127 127),Z1805,Z1805⟩,⟨Z2761,Z6056,Z2761,Z2761⟩,⟨Z4010,Z7326,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4082,Z7519,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z4927,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z5381 u127 127),Z1894,Z1894⟩,⟨Z2828,Z6160,Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4396,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 Z1012 116),Z5057,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2047,(R Z5580 u127 127),Z2047,Z2047⟩,⟨Z3352,Z6600,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R Z4670 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),Z5157,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2269 108),(R (R Z5686 u100 100) u127 127),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3550,Z6836,Z3550,Z3550⟩⟩,⟨⟨Z605,Z4823,Z605,Z605⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z5264,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u57 Z2518 57),(R (R Z5827 u114 114) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3780,Z7083,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4140,Z7585,(R u65 Z29 65)⟩,⟨Z881,Z4949,Z881,Z881⟩,⟨Z1924,(R Z5402 u127 127),Z1924,Z1924⟩,⟨(R (R Z2877 u87 87) u127 127),Z6248,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨Z293,Z4451,Z293,Z293⟩,⟨Z1074,Z5078,Z1074,Z1074⟩,⟨(R Z2081 u100 100),Z5609,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3410,Z6715,Z3410,Z3410⟩⟩,⟨⟨Z464,Z4734,Z464,Z464⟩,⟨(R u91 Z1379 91),(R Z5179 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2334,Z5722,Z2334,Z2334⟩,⟨Z3610,Z6884,Z3610,Z3610⟩⟩,⟨⟨Z649,(R Z4845 u100 100),Z649,Z649⟩,⟨(R u65 Z1703 65),(R Z5286 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),(R (R Z5856 u114 114) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3839,Z7158,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4174,Z7673,(R u65 Z62 65)⟩,⟨(R Z914 u114 114),Z4988,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R Z1975 u118 118),Z5516,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2959 121),Z6384,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4518,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5116,Z1114,Z1114⟩,⟨Z2145,Z5629,Z2145,Z2145⟩,⟨Z3454,Z6745,Z3454,Z3454⟩⟩,⟨⟨Z492,Z4761,Z492,Z492⟩,⟨Z1447,Z5204,Z1447,Z1447⟩,⟨(R u126 Z2393 126),(R Z5775 u114 114),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3666,Z6909,Z3666,Z3666⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4876,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5336,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u116 Z2699 116),Z5996,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3976,Z7267,Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z160,(R Z4232 u114 114),Z7798,Z160⟩,⟨(R u28 Z975 28),Z5032,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2013 71),Z5556,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6472,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4598 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1220,(R Z5133 u100 100),Z1220,Z1220⟩,⟨Z2207,(R Z5656 u100 100),Z2207,Z2207⟩,⟨Z3503,Z6803,Z3503,Z3503⟩⟩,⟨⟨Z548,Z4785,Z548,Z548⟩,⟨Z1557,Z5237,Z1557,Z1557⟩,⟨Z2432,(R Z5803 u114 114),Z2432,Z2432⟩,⟨Z3721,Z6986,Z3721,Z3721⟩⟩,⟨⟨(R u71 Z749 71),(R Z4902 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u100 100),(R Z5355 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2769 u118 118),Z6076,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z4022,Z7377,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4104,Z7540,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R Z4931 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z5386,Z1899,Z1899⟩,⟨Z2839,Z6184,Z2839,Z2839⟩⟩,⟨⟨Z247,Z4408,Z247,Z247⟩,⟨Z1032,Z5062,Z1032,Z1032⟩,⟨Z2054,(R Z5587 u100 100),Z2054,Z2054⟩,⟨Z3359,Z6628,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R Z4680 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5161,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z5692 u100 100) u127 127),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3569,Z6857,Z3569,Z3569⟩⟩,⟨⟨Z615,Z4829,Z615,Z615⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5271 u114 114),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2544 121),Z5832,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3787,Z7089,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4150,Z7607,(R u65 Z33 65)⟩,⟨Z887,Z4972,Z887,Z887⟩,⟨Z1931,(R (R Z5407 u114 114) u127 127),Z1931,Z1931⟩,⟨Z2888,Z6268,Z2888,Z2888⟩⟩,⟨⟨Z297,(R Z4472 u100 100),Z297,Z297⟩,⟨Z1079,(R Z5082 u114 114),Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z5613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,Z6723,Z3422,Z3422⟩⟩,⟨⟨Z477,(R Z4745 u114 114),Z477,Z477⟩,⟨(R (R (R u91 Z1390 91) u92 92) u123 123),Z5187,(R (R (R u91 Z1390 91) u92 92) u123 123),(R (R (R u91 Z1390 91) u92 92) u123 123)⟩,⟨Z2344,(R Z5738 u114 114),Z2344,Z2344⟩,⟨Z3632,Z6889,Z3632,Z3632⟩⟩,⟨⟨(R u16 Z653 16),(R Z4853 u114 114),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1714,(R Z5292 u114 114),Z1714,Z1714⟩,⟨(R u116 Z2640 116),Z5863,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3861,Z7204,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4180,Z7705,(R u65 Z66 65)⟩,⟨(R (R (R Z938 u3 3) u23 23) u27 27),Z5005,(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨(R u7 Z1984 7),(R Z5524 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4542,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5120,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5634,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3470,Z6757,Z3470,Z3470⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z4765,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5223 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2402,Z5780,Z2402,Z2402⟩,⟨Z3690,Z6919,Z3690,Z3690⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4882 u127 127),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1773,Z5342,Z1773,Z1773⟩,⟨Z2719,Z6012,Z2719,Z2719⟩,⟨Z3982,Z7278,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4266 u100 100),Z7824,(R Z164 u3 3)⟩,⟨Z982,Z5039,Z982,Z982⟩,⟨(R u71 Z2021 71),Z5562,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3318,Z6500,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z366 71),(R Z4618 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1225,Z5138,Z1225,Z1225⟩,⟨(R Z2214 u44 44),(R (R Z5666 u100 100) u114 114),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3514,Z6811,Z3514,Z3514⟩⟩,⟨⟨(R u28 Z554 28),Z4789,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1578 u23 23) u27 27),Z5242,(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨(R Z2450 u127 127),(R Z5810 u127 127),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3737,Z7016,Z3737,Z3737⟩⟩,⟨⟨(R u16 Z771 16),Z4911,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1825,(R Z5360 u100 100),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6100,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z4031,Z7490,Z4031,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,Z7549,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4936 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,(R Z5391 u114 114),Z1905,Z1905⟩,⟨(R Z2850 u23 23),Z6204,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z270,(R Z4423 u100 100),Z270,Z270⟩,⟨(R Z1047 u23 23),Z5066,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2070,(R (R Z5592 u100 100) u114 114),Z2070,Z2070⟩,⟨Z3376,Z6652,Z3376,Z3376⟩⟩,⟨⟨Z450,(R (R Z4690 u114 114) u127 127),Z450,Z450⟩,⟨(R u28 Z1302 28),(R Z5166 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨Z3583,Z6863,Z3583,Z3583⟩⟩,⟨⟨Z623,Z4833,Z623,Z623⟩,⟨(R u1 Z1672 1),(R Z5276 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2551 121),(R Z5839 u114 114),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3821,Z7107,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,Z7618,(R u1 Z37 1)⟩,⟨Z895,(R Z4979 u100 100),Z895,Z895⟩,⟨Z1955,Z5412,Z1955,Z1955⟩,⟨(R u116 Z2923 116),Z6292,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4490 u100 100) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u54 Z1086 54),(R Z5087 u127 127),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u121 Z2119 121),Z5618,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,Z6731,Z3428,Z3428⟩⟩,⟨⟨Z483,Z4752,Z483,Z483⟩,⟨(R u28 Z1405 28),(R Z5196 u100 100),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2377 126),Z5744,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3647,Z6894,Z3647,Z3647⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4862 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1726,(R Z5298 u114 114),Z1726,Z1726⟩,⟨(R u116 Z2646 116),Z5956,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3880,Z7221,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4190,Z7713,(R u65 Z70 65)⟩,⟨(R u91 Z945 91),Z5013,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u7 Z1992 7),(R (R Z5531 u100 100) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z6428,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4566 u114 114),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1195,Z5124,Z1195,Z1195⟩,⟨(R u108 Z2175 108),(R Z5640 u114 114),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3488,Z6773,Z3488,Z3488⟩⟩,⟨⟨Z526,(R Z4772 u100 100),Z526,Z526⟩,⟨Z1485,Z5228,Z1485,Z1485⟩,⟨Z2407,(R Z5787 u127 127),Z2407,Z2407⟩,⟨Z3708,Z6926,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z720 7),(R Z4888 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1788 u3 3),(R Z5346 u114 114),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2735,Z6036,Z2735,Z2735⟩,⟨Z3999,Z7308,Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4286,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z997,(R Z5044 u114 114),Z997,Z997⟩,⟨Z2030,Z5569,Z2030,Z2030⟩,⟨Z3322,Z6516,Z3322,Z3322⟩⟩,⟨⟨Z387,Z4640,Z387,Z387⟩,⟨(R Z1231 u87 87),Z5148,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u108 Z2220 108),(R Z5673 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3522,Z6818,Z3522,Z3522⟩⟩,⟨⟨(R u28 (R u16 Z563 16) 28),(R Z4793 u114 114),(R u28 (R u16 Z563 16) 28),(R u28 (R u16 Z563 16) 28)⟩,⟨(R u91 Z1585 91),(R Z5247 u100 100),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2454,(R Z5817 u114 114),Z2454,Z2454⟩,⟨Z3758,Z7035,Z3758,Z3758⟩⟩,⟨⟨(R u16 Z779 16),(R Z4915 u114 114),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5369,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6120,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,⟨Z4038,Z7498,Z4038,Z4038⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4060,Z7514,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4923,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1885,(R Z5376 u114 114),Z1885,Z1885⟩,⟨Z2825,Z6144,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4310 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 Z1006 116),Z5051,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2041,(R (R Z5576 u114 114) u127 127),Z2041,Z2041⟩,⟨Z3333,Z6580,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),Z4654,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),Z5153,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2230,(R (R Z5679 u100 100) u127 127),Z2230,Z2230⟩,⟨Z3546,Z6832,Z3546,Z3546⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z4813,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R u28 (R u16 Z1612 16) 28),Z5258,(R u28 (R u16 Z1612 16) 28),(R u28 (R u16 Z1612 16) 28)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z5823 u114 114),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3764,Z7060,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4136,Z7565,(R u65 Z26 65)⟩,⟨Z875,Z4944,Z875,Z875⟩,⟨Z1921,Z5398,Z1921,Z1921⟩,⟨(R Z2874 u87 87),Z6232,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z289,(R Z4447 u114 114),Z289,Z289⟩,⟨(R Z1071 u87 87),(R Z5072 u127 127),(R Z1071 u87 87),(R Z1071 u87 87)⟩,⟨(R Z2078 u100 100),(R Z5602 u114 114),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3386,Z6688,Z3386,Z3386⟩⟩,⟨⟨Z460,Z4712,Z460,Z460⟩,⟨(R (R Z1339 u94 94) u122 122),Z5174,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5711 u114 114),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3606,Z6873,Z3606,Z3606⟩⟩,⟨⟨Z644,(R Z4839 u100 100),Z644,Z644⟩,⟨(R u65 Z1698 65),Z5282,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R Z5851 u127 127),Z2629,Z2629⟩,⟨Z3830,Z7146,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4168 u114 114),Z7654,(R u1 Z42 1)⟩,⟨Z911,(R Z4985 u114 114),Z911,Z911⟩,⟨(R Z1971 u118 118),Z5512,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2947 57),Z6372,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4500 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5111,Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z5625,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z6741,Z3446,Z3446⟩⟩,⟨⟨Z489,Z4758,Z489,Z489⟩,⟨(R (R u28 (R Z1416 u27 27) 28) u60 60),Z5201,(R (R u28 (R Z1416 u27 27) 28) u60 60),(R (R u28 (R Z1416 u27 27) 28) u60 60)⟩,⟨(R u126 Z2388 126),Z5765,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3656,Z6903,Z3656,Z3656⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4870 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5304,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2658,Z5980,Z2658,Z2658⟩,⟨Z3885,Z7259,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4218,Z7776,(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,Z5026,Z971,Z971⟩,⟨(R u71 Z2007 71),Z5548,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),Z6460,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4590,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1207 u23 23),(R Z5130 u100 100),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z2200,Z5647,Z2200,Z2200⟩,⟨Z3498,Z6799,Z3498,Z3498⟩⟩,⟨⟨Z541,Z4779,Z541,Z541⟩,⟨(R Z1498 u94 94),(R Z5234 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2425,(R Z5796 u114 114),Z2425,Z2425⟩,⟨Z3716,Z6965,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z745 71),Z4895,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1813 u100 100),(R Z5352 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2764,Z6060,Z2764,Z2764⟩,⟨Z4012,Z7337,Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4084,Z7533,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4928,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1895,Z5382,Z1895,Z1895⟩,⟨Z2830,Z6168,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4403,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 Z1015 116),Z5059,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2048,Z5581,Z2048,Z2048⟩,⟨Z3353,Z6604,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R Z4674 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5158,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z5687 u100 100) u114 114),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3551,Z6838,Z3551,Z3551⟩⟩,⟨⟨Z606,(R Z4826 u100 100),Z606,Z606⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5265,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2521 57),Z5828,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3782,Z7084,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4142 u100 100),Z7599,(R u65 Z30 65)⟩,⟨Z882,(R Z4967 u100 100),Z882,Z882⟩,⟨Z1925,(R Z5403 u114 114),Z1925,Z1925⟩,⟨Z2878,Z6252,Z2878,Z2878⟩⟩,⟨⟨Z294,Z4458,Z294,Z294⟩,⟨(R Z1075 u87 87),Z5079,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2082 u100 100),Z5610,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3412,Z6717,Z3412,Z3412⟩⟩,⟨⟨Z469,Z4735,Z469,Z469⟩,⟨(R u91 Z1381 91),(R Z5180 u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2336,(R Z5726 u114 114),Z2336,Z2336⟩,⟨Z3611,Z6885,Z3611,Z3611⟩⟩,⟨⟨Z650,(R Z4846 u100 100),Z650,Z650⟩,⟨(R u65 Z1704 65),Z5287,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R Z5857 u114 114),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3840,Z7182,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4176,Z7675,(R u65 Z63 65)⟩,⟨(R Z915 u114 114),(R Z4990 u127 127),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1976 u118 118),Z5517,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2960 121),Z6392,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4528,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),Z5117,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5631 u127 127),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3456,Z6748,Z3456,Z3456⟩⟩,⟨⟨Z493,(R Z4762 u114 114),Z493,Z493⟩,⟨Z1458,Z5205,Z1458,Z1458⟩,⟨(R u126 Z2394 126),(R Z5776 u114 114),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3668,Z6911,Z3668,Z3668⟩⟩,⟨⟨Z705,(R Z4877 u114 114),Z705,Z705⟩,⟨(R (R Z1764 u100 100) u114 114),Z5337,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6000,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,⟨Z3978,Z7272,Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z161,Z4234,Z7800,Z161⟩,⟨Z976,(R Z5035 u127 127),Z976,Z976⟩,⟨(R u71 Z2016 71),(R Z5558 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6476,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4600 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5134 u100 100),Z1222,Z1222⟩,⟨(R Z2210 u44 44),(R (R Z5657 u100 100) u114 114),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3505,Z6805,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z549 28),Z4786,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1569,Z5238,Z1569,Z1569⟩,⟨Z2438,(R Z5804 u114 114),Z2438,Z2438⟩,⟨Z3722,Z6987,Z3722,Z3722⟩⟩,⟨⟨(R u71 Z751 71),Z4904,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1817,(R Z5356 u100 100),Z1817,Z1817⟩,⟨(R Z2770 u118 118),Z6080,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨(R Z4026 u114 114),Z7383,(R Z4026 u114 114),(R Z4026 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4108,Z7541,(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z849 65),Z4932,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1900,Z5387,Z1900,Z1900⟩,⟨Z2842,Z6188,Z2842,Z2842⟩⟩,⟨⟨Z267,(R Z4418 u127 127),Z267,Z267⟩,⟨Z1041,Z5063,Z1041,Z1041⟩,⟨Z2055,(R Z5588 u100 100),Z2055,Z2055⟩,⟨Z3372,Z6632,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4682 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5162,Z1288,Z1288⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z5693 u100 100) u114 114),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3570,Z6858,Z3570,Z3570⟩⟩,⟨⟨Z618,Z4830,Z618,Z618⟩,⟨Z1659,Z5272,Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z5834 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3789,Z7090,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4152,Z7612,(R u65 Z34 65)⟩,⟨Z888,Z4975,Z888,Z888⟩,⟨Z1937,Z5408,Z1937,Z1937⟩,⟨(R u116 Z2910 116),Z6272,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z298,(R Z4474 u100 100),Z298,Z298⟩,⟨(R u54 Z1080 54),Z5083,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2095 57),Z5614,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3424,Z6724,Z3424,Z3424⟩⟩,⟨⟨Z478,Z4747,Z478,Z478⟩,⟨(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z5189 u127 127),(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R (R u91 Z1391 91) u92 92) u123 123)⟩,⟨Z2345,(R Z5739 u114 114),Z2345,Z2345⟩,⟨Z3642,Z6890,Z3642,Z3642⟩⟩,⟨⟨(R u16 Z654 16),Z4855,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1720,Z5294,Z1720,Z1720⟩,⟨(R u116 Z2642 116),(R Z5865 u127 127),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3866,Z7207,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4186 u127 127),Z7706,(R u65 Z67 65)⟩,⟨(R (R Z940 u3 3) u23 23),(R Z5006 u114 114),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u7 Z1986 7),(R Z5525 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u123 123),Z6416,(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4550 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5121 u114 114),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u108 Z2163 108),Z5635,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3471,Z6758,Z3471,Z3471⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4767 u127 127),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5225,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2403,(R Z5782 u127 127),Z2403,Z2403⟩,⟨Z3691,Z6920,Z3691,Z3691⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z4883 u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1779,Z5343,Z1779,Z1779⟩,⟨(R u54 Z2722 54),Z6020,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3986,Z7280,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4274,Z7847,(R Z165 u3 3)⟩,⟨(R u28 Z984 28),(R Z5041 u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2022 71),Z5563,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3319,Z6504,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z367 71),Z4624,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1226,Z5139,Z1226,Z1226⟩,⟨(R u108 Z2216 108),(R Z5668 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3517,Z6812,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z557 16),Z4790,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R Z1579 u23 23) u27 27),Z5243,(R (R Z1579 u23 23) u27 27),(R (R Z1579 u23 23) u27 27)⟩,⟨(R Z2451 u127 127),Z5811,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3739,Z7017,Z3739,Z3739⟩⟩,⟨⟨(R u16 Z773 16),Z4912,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1831,Z5363,Z1831,Z1831⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6104,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z4034,Z7493,Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4123,Z7552,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4939,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z5393,Z1911,Z1911⟩,⟨(R Z2851 u23 23),Z6208,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z271,Z4430,Z271,Z271⟩,⟨(R Z1049 u23 23),(R Z5067 u114 114),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2071,(R Z5594 u100 100),Z2071,Z2071⟩,⟨Z3378,Z6656,Z3378,Z3378⟩⟩,⟨⟨Z452,(R (R Z4692 u114 114) u127 127),Z452,Z452⟩,⟨(R (R Z1313 u30 30) u58 58),Z5168,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2295,(R Z5699 u100 100),Z2295,Z2295⟩,⟨Z3585,Z6866,Z3585,Z3585⟩⟩,⟨⟨Z625,Z4834,Z625,Z625⟩,⟨(R u65 Z1689 65),Z5277,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2556 u114 114),(R Z5840 u114 114),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3822,Z7112,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4162,Z7620,(R u1 Z38 1)⟩,⟨Z901,Z4981,Z901,Z901⟩,⟨Z1957,(R Z5414 u127 127),Z1957,Z1957⟩,⟨(R (R Z2928 u118 118) u128 128),Z6352,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4491 u100 100) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1088,Z5102,Z1088,Z1088⟩,⟨(R u121 Z2121 121),(R Z5619 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3430,Z6732,Z3430,Z3430⟩⟩,⟨⟨Z485,Z4754,Z485,Z485⟩,⟨(R u28 Z1406 28),Z5197,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u126 Z2380 126),Z5747,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3649,Z6895,Z3649,Z3649⟩⟩,⟨⟨Z683,Z4864,Z683,Z683⟩,⟨Z1729,(R Z5299 u114 114),Z1729,Z1729⟩,⟨(R u116 Z2649 116),Z5960,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3881,Z7224,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4192,Z7718,(R u65 Z71 65)⟩,⟨(R u91 Z952 91),(R Z5015 u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u7 Z1993 7),Z5535,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6432,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4568 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,(R Z5126 u127 127),Z1197,Z1197⟩,⟨(R u108 Z2177 108),(R (R Z5642 u114 114) u127 127),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3489,Z6793,Z3489,Z3489⟩⟩,⟨⟨(R u91 Z529 91),Z4773,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1487,(R Z5229 u114 114),Z1487,Z1487⟩,⟨Z2408,(R Z5790 u114 114),Z2408,Z2408⟩,⟨Z3710,Z6946,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z722 7),(R Z4889 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1789 u3 3),Z5347,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2738,Z6040,Z2738,Z2738⟩,⟨(R Z4002 u100 100),Z7309,(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4290 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z999,(R (R Z5046 u114 114) u127 127),Z999,Z999⟩,⟨Z2031,(R Z5571 u127 127),Z2031,Z2031⟩,⟨Z3324,Z6524,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z389 1),(R Z4646 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1232 u87 87),Z5149,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u108 Z2222 108),(R (R Z5674 u100 100) u114 114),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3524,Z6821,Z3524,Z3524⟩⟩,⟨⟨Z574,Z4794,Z574,Z574⟩,⟨(R u91 Z1591 91),(R Z5248 u100 100),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u16 Z2463 16),Z5818,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3759,Z7046,Z3759,Z3759⟩⟩,⟨⟨(R u16 Z780 16),Z4917,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1871,Z5370,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6124,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,⟨(R Z4046 u127 127),Z7504,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4068,Z7516,(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4924,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1888,Z5378,Z1888,Z1888⟩,⟨Z2826,Z6148,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4372,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1008,(R Z5053 u127 127),Z1008,Z1008⟩,⟨Z2042,Z5577,Z2042,Z2042⟩,⟨Z3341,Z6584,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),Z4655,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5154,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2233,(R Z5680 u100 100),Z2233,Z2233⟩,⟨Z3547,Z6833,Z3547,Z3547⟩⟩,⟨⟨Z599,(R Z4814 u100 100),Z599,Z599⟩,⟨(R u16 Z1614 16),Z5261,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2507,(R Z5824 u114 114),Z2507,Z2507⟩,⟨Z3773,Z7061,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4138,Z7572,(R u65 Z27 65)⟩,⟨Z877,(R Z4946 u114 114),Z877,Z877⟩,⟨Z1922,Z5399,Z1922,Z1922⟩,⟨(R (R Z2875 u87 87) u127 127),Z6240,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨Z290,(R Z4448 u114 114),Z290,Z290⟩,⟨(R Z1072 u87 87),Z5075,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R Z2079 u100 100),Z5605,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3388,Z6708,Z3388,Z3388⟩⟩,⟨⟨Z461,(R Z4726 u127 127),Z461,Z461⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5175,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5714,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3608,Z6875,Z3608,Z3608⟩⟩,⟨⟨Z646,(R Z4842 u100 100),Z646,Z646⟩,⟨(R u65 Z1700 65),(R Z5284 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z5853 u114 114),Z2632,Z2632⟩,⟨Z3833,Z7147,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4170,Z7661,(R u1 Z43 1)⟩,⟨(R Z912 u114 114),Z4986,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1973 u118 118),Z5513,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6376,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4502 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z5114 u127 127),Z1105,Z1105⟩,⟨Z2131,(R Z5626 u114 114),Z2131,Z2131⟩,⟨Z3447,Z6742,Z3447,Z3447⟩⟩,⟨⟨Z490,Z4759,Z490,Z490⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R Z5202 u114 114),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨(R u126 Z2390 126),(R Z5768 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3661,Z6905,Z3661,Z3661⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4873,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),Z5307,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2665 u123 123),Z5984,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨(R Z3927 u100 100),Z7265,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨Z141,Z4222,Z7782,Z141⟩,⟨(R u28 Z972 28),Z5029,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2010 71),Z5551,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3231,Z6464,Z3231,Z3231⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4594,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1208,(R Z5131 u100 100),Z1208,Z1208⟩,⟨Z2202,(R Z5649 u127 127),Z2202,Z2202⟩,⟨Z3500,Z6800,Z3500,Z3500⟩⟩,⟨⟨Z546,Z4780,Z546,Z546⟩,⟨Z1499,(R Z5235 u100 100),Z1499,Z1499⟩,⟨Z2429,Z5799,Z2429,Z2429⟩,⟨Z3718,Z6976,Z3718,Z3718⟩⟩,⟨⟨(R u71 Z746 71),Z4898,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),(R Z5353 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2766 u118 118),Z6068,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z4014,Z7347,Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,Z7536,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1897,Z5383,Z1897,Z1897⟩,⟨Z2833,Z6172,Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4406,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1017 u92 92),Z5060,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2052,(R Z5583 u127 127),Z2052,Z2052⟩,⟨Z3355,Z6612,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R Z4675 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5159 u114 114),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z5689 u100 100),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3563,Z6850,Z3563,Z3563⟩⟩,⟨⟨Z609,Z4827,Z609,Z609⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5268,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2522 57),Z5829,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3784,Z7087,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4143 u100 100),Z7605,(R u65 Z31 65)⟩,⟨Z884,Z4968,Z884,Z884⟩,⟨(R u54 Z1927 54),(R Z5404 u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2881 54),Z6260,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z295,Z4459,Z295,Z295⟩,⟨Z1076,Z5080,Z1076,Z1076⟩,⟨Z2083,(R Z5611 u114 114),Z2083,Z2083⟩,⟨Z3413,Z6719,Z3413,Z3413⟩⟩,⟨⟨Z472,Z4738,Z472,Z472⟩,⟨(R u91 Z1384 91),(R (R Z5182 u114 114) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2339,(R Z5732 u114 114),Z2339,Z2339⟩,⟨Z3613,Z6887,Z3613,Z3613⟩⟩,⟨⟨Z651,Z4849,Z651,Z651⟩,⟨Z1706,Z5288,Z1706,Z1706⟩,⟨(R Z2637 u52 52),(R (R Z5859 u114 114) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3841,Z7202,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4178,Z7679,(R u65 Z64 65)⟩,⟨(R Z916 u114 114),(R (R Z4996 u100 100) u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1977,Z5518,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6400,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4532 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5118,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5632 u114 114),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3458,Z6750,Z3458,Z3458⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4763,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1461,(R Z5207 u127 127),Z1461,Z1461⟩,⟨Z2396,(R (R Z5778 u114 114) u127 127),Z2396,Z2396⟩,⟨Z3670,Z6912,Z3670,Z3670⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4879,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1765,(R Z5340 u100 100),Z1765,Z1765⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6004,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩,⟨Z3979,Z7273,Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4240,Z7809,(R Z162 u3 3)⟩,⟨(R u28 Z978 28),(R Z5036 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2018 71),Z5559,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6484,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4603,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1223,(R Z5135 u100 100),Z1223,Z1223⟩,⟨(R Z2212 u44 44),(R Z5660 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3506,Z6807,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z551 16),(R Z4787 u100 100),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R Z1574 u23 23) u27 27),Z5240,(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R Z2448 u127 127),(R (R Z5806 u114 114) u127 127),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3733,Z7003,Z3733,Z3733⟩⟩,⟨⟨(R Z754 u80 80),Z4905,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1819,(R (R Z5357 u100 100) u114 114),Z1819,Z1819⟩,⟨Z2771,Z6084,Z2771,Z2771⟩,⟨(R Z4028 u114 114),Z7385,(R Z4028 u114 114),(R Z4028 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4112,Z7543,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4933,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z5389 u127 127),Z1902,Z1902⟩,⟨(R Z2848 u23 23),Z6192,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z268,(R Z4420 u127 127),Z268,Z268⟩,⟨(R Z1044 u23 23),Z5064,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2058,(R Z5589 u100 100),Z2058,Z2058⟩,⟨Z3373,Z6636,Z3373,Z3373⟩⟩,⟨⟨Z436,(R Z4683 u114 114),Z436,Z436⟩,⟨(R u28 Z1290 28),(R Z5164 u127 127),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z5694 u100 100) u114 114),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3581,Z6860,Z3581,Z3581⟩⟩,⟨⟨Z620,Z4831,Z620,Z620⟩,⟨(R u1 Z1663 1),Z5273,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z5836 u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3818,Z7092,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z35,Z4154,Z7613,Z35⟩,⟨Z891,Z4976,Z891,Z891⟩,⟨Z1951,Z5409,Z1951,Z1951⟩,⟨(R u116 Z2911 116),Z6276,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4478 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1082,Z5084,Z1082,Z1082⟩,⟨(R u121 Z2115 121),(R Z5616 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,Z6725,Z3425,Z3425⟩⟩,⟨⟨Z480,Z4748,Z480,Z480⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z5191 u127 127),(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z2346,(R Z5740 u114 114),Z2346,Z2346⟩,⟨Z3644,Z6892,Z3644,Z3644⟩⟩,⟨⟨Z657,Z4856,Z657,Z657⟩,⟨Z1723,Z5295,Z1723,Z1723⟩,⟨(R u116 Z2643 116),(R Z5867 u127 127),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3868,Z7209,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4187 u127 127),Z7707,(R u65 Z68 65)⟩,⟨(R (R (R Z942 u3 3) u23 23) u27 27),Z5007,(R (R (R Z942 u3 3) u23 23) u27 27),(R (R (R Z942 u3 3) u23 23) u27 27)⟩,⟨(R u7 Z1987 7),(R Z5528 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6420,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,Z4554,Z334,Z334⟩,⟨Z1182,Z5122,Z1182,Z1182⟩,⟨(R u108 Z2166 108),(R Z5638 u114 114),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3472,Z6759,Z3472,Z3472⟩⟩,⟨⟨(R u91 Z522 91),Z4768,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5226,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2404,Z5783,Z2404,Z2404⟩,⟨Z3696,Z6924,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z716 7),Z4885,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,Z5344,Z1782,Z1782⟩,⟨(R u54 Z2723 54),Z6028,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3988,Z7282,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4276,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R u28 Z987 28),(R Z5042 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2023 71),(R Z5565 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3320,Z6508,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z370 71),Z4631,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1228,(R Z5142 u114 114),Z1228,Z1228⟩,⟨(R u108 Z2217 108),(R Z5669 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3519,Z6813,Z3519,Z3519⟩⟩,⟨⟨(R u28 (R u16 Z558 16) 28),Z4791,(R u28 (R u16 Z558 16) 28),(R u28 (R u16 Z558 16) 28)⟩,⟨(R u91 Z1580 91),Z5244,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2452 u127 127),(R Z5813 u127 127),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3754,Z7022,Z3754,Z3754⟩⟩,⟨⟨(R u16 Z774 16),Z4913,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5364,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6108,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z4035,Z7495,Z4035,Z4035⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4124,Z7554,(R u65 Z23 65)⟩,⟨Z864,(R Z4940 u100 100),Z864,Z864⟩,⟨Z1918,Z5394,Z1918,Z1918⟩,⟨Z2863,Z6212,Z2863,Z2863⟩⟩,⟨⟨Z286,Z4434,Z286,Z286⟩,⟨Z1058,Z5068,Z1058,Z1058⟩,⟨Z2072,(R Z5595 u100 100),Z2072,Z2072⟩,⟨Z3382,Z6664,Z3382,Z3382⟩⟩,⟨⟨Z453,Z4698,Z453,Z453⟩,⟨Z1322,Z5169,Z1322,Z1322⟩,⟨Z2310,(R Z5702 u100 100),Z2310,Z2310⟩,⟨Z3586,Z6868,Z3586,Z3586⟩⟩,⟨⟨Z629,Z4835,Z629,Z629⟩,⟨(R u65 Z1692 65),Z5278,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2579 54),(R (R Z5842 u114 114) u127 127),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3823,Z7122,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4164,Z7622,(R u1 Z39 1)⟩,⟨Z902,Z4982,Z902,Z902⟩,⟨Z1961,(R Z5416 u127 127),Z1961,Z1961⟩,⟨(R u57 Z2939 57),Z6356,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4492 u100 100) u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u54 Z1089 54),(R Z5103 u100 100),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2123 121),Z5620,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3441,Z6734,Z3441,Z3441⟩⟩,⟨⟨Z486,Z4755,Z486,Z486⟩,⟨(R u28 Z1408 28),Z5198,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u126 Z2382 126),(R Z5751 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3651,Z6896,Z3651,Z3651⟩⟩,⟨⟨Z685,Z4865,Z685,Z685⟩,⟨Z1735,(R Z5300 u114 114),Z1735,Z1735⟩,⟨Z2651,Z5964,Z2651,Z2651⟩,⟨Z3882,Z7227,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4200,Z7720,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z958 91),Z5018,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),Z5537,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6440,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4570,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1203 u23 23),(R Z5127 u100 100),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2180,Z5643,Z2180,Z2180⟩,⟨Z3491,Z6794,Z3491,Z3491⟩⟩,⟨⟨(R u91 Z531 91),Z4774,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1495 u94 94),Z5230,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2409,Z5792,Z2409,Z2409⟩,⟨Z3712,Z6951,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z723 7),(R Z4890 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u3 3),Z5348,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2757,Z6048,Z2757,Z2757⟩,⟨(R Z4004 u100 100),Z7314,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4292 u114 114),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u116 Z1000 116),Z5047,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2032,(R Z5572 u114 114),Z2032,Z2032⟩,⟨Z3326,Z6532,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z392 1),(R Z4648 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1233 u87 87),Z5150,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R u108 Z2224 108),(R Z5675 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3525,Z6823,Z3525,Z3525⟩⟩,⟨⟨(R u108 Z576 108),Z4795,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5249 u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5819,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3760,Z7050,Z3760,Z3760⟩⟩,⟨⟨(R u16 Z782 16),Z4918,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1873,Z5373,Z1873,Z1873⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6128,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z4052,Z7506,Z4052,Z4052⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41913 ok41913)
