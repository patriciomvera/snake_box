import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s36687 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 98967590600866) (lf 8855355984270085161004) (lf 98967590600866) (lf 98967590600866)) (node (lf 44535120437257) (lf 6493929530858903093260) (lf 44535120437257) (lf 44535120437257)) (lf 61029808136231)) (node (node (lf 81605370723245044590002182) (lf 3391851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926672416811) (lf 12482838586) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418185) (lf 6493974572352735019030) (lf 62127843418185) (lf 62127843418185)) (lf 129207784521898)) (node (node (lf 47832447000599) (lf 15436144742) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550856883) (lf 8855491109851092566092) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 8781587015776552484896) (lf 118211661586583) (lf 118211661586583)) (lf 1007715)) (node (node (lf 10738704532) (lf 1026906483658915868) (lf 10738704532) (lf 10738704532)) (node (lf 1564735) (lf 972865488294707232) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 8191327254005001420868) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3490125) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8264979113515059462196) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 6494001588452941152268) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 135805726941383)) (node (node (lf 3288473609) (lf 3424627) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 981896874993221704) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 8781442895090918227990) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 13503521126143666798638)) (node (node (lf 7895918115861830975622) (lf 756688305114120216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 17047388244) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106505241) (lf 7010555475006696325162) (lf 48934106505241) (lf 48934106505241)) (lf 7986798679)) (node (node (lf 12819112095) (lf 119857237147676) (lf 12819112095) (lf 12819112095)) (node (lf 516129) (lf 1044942873944719428) (lf 516129) (lf 516129)) (node (lf 53332690018337) (lf 8560289163674697580624) (lf 53332690018337) (lf 53332690018337)) (lf 3293467))) (node (node (node (lf 79791760605864921497911300) (lf 3342681) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 8634085131775761973300) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947084) (lf 8781541968785162420236) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 57731273269289)) (node (node (lf 1204243) (lf 3383707) (lf 1204243) (lf 1204243)) (node (lf 3288719405) (lf 1080983764853276744) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 936836688792256538) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9372026984762366017742)) (node (node (lf 5972959257) (lf 1144037460855750680) (lf 5972959257) (lf 5972959257)) (node (lf 450601) (lf 131956025983066) (lf 450601) (lf 450601)) (node (lf 1794139) (lf 8781695107665167712298) (lf 1794139) (lf 1794139)) (lf 892989)) (node (node (lf 88521223381137) (lf 100066832859176) (lf 88521223381137) (lf 88521223381137)) (node (lf 55531042086981) (lf 7010510420318724866056) (lf 55531042086981) (lf 55531042086981)) (lf 7181475939) (lf 3195179))) (node (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 12214403126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8781415872393642328084) (lf 7449731147) (lf 7449731147)) (lf 131957033566376)) (node (node (lf 99516071190675) (lf 117656804573256) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833321) (lf 116561923440716) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 7969786161343779700768) (lf 48934106488855) (lf 48934106488855)) (lf 16175194345)) (node (node (lf 972865490711134344) (lf 810733699665920028) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015911276715) (lf 131957099724906) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241869901) (lf 8560262124484747264048) (lf 6241869901) (lf 6241869901)) (lf 1974497)) (node (node (lf 1859747) (lf 131952670539816) (lf 1859747) (lf 1859747)) (node (lf 117661570228358) (lf 5534689831825006821388) (lf 117661570228358) (lf 117661570228358)) (lf 13134604257418583777378) (lf 3522869)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 125356406571176) (lf 119858310889516) (lf 125356406571176) (lf 125356406571176)) (node (lf 57730333810761) (lf 7674521151578461880332) (lf 57730333810761) (lf 57730333810761)) (lf 108203214755541699262988326)) (node (node (lf 1695889) (lf 3244399) (lf 1695889) (lf 1695889)) (node (lf 11068532865974057410572) (lf 8265123232001670463546) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901283135817486237712) (lf 7969714098252183502870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7315742765)) (node (node (lf 84023517546408279848181766) (lf 139653681307754) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12550824083) (lf 117661971955796) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 8560289137286418513952) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 111830139851395718072385586)) (node (node (lf 1302559) (lf 7822338307344378200092) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 1071950177655177258) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202833862871) (lf 8781695121958818873412) (lf 140202833862871) (lf 140202833862871)) (lf 3260687))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 963869282075738164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314784459) (lf 7231916387398939181068) (lf 129207314784459) (lf 129207314784459)) (lf 9076870068535266394310)) (node (node (lf 5436219409) (lf 3228023) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 13690830920) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 8560145016600784257046) (lf 6107603027) (lf 6107603027)) (lf 140203907735787)) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1144039664039788630) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 7969786166841337839658) (lf 53332287234073) (lf 53332287234073)) (lf 17114783975)) (node (node (lf 14966841503) (lf 123155772080156) (lf 14966841503) (lf 14966841503)) (node (lf 4094042145) (lf 972891876976427088) (lf 4094042145) (lf 4094042145)) (lf 12986944728738600517664) (lf 3490077))) (node (node (node (lf 756688309946753158) (lf 3473755) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318121824393) (lf 8855464075059188760628) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 8781695091172493295628) (lf 112713566560397) (lf 112713566560397)) (lf 62129453998121)) (node (node (lf 12013707411) (lf 963853892201398296) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672361) (lf 15033172040) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400518164) (lf 972885277557686298) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 9372026984762097385646)) (node (node (lf 119307280507029) (lf 126454038577176) (lf 119307280507029) (lf 119307280507029)) (node (lf 335897) (lf 126458870415456) (lf 335897) (lf 335897)) (node (lf 104576584825608357357961290) (lf 8560145030894435418160) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 17114783967)) (node (node (lf 8264866511433774596240) (lf 963862685005971496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125358554316997) (lf 8560081958509419560968) (lf 125358554316997) (lf 125358554316997)) (lf 15504023779) (lf 3326251))) (node (node (node (lf 94568470151309) (lf 3457381) (lf 94568470151309) (lf 94568470151309)) (node (lf 129204227498147) (lf 116560447045686) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448523) (lf 7674638249566820237332) (lf 14027448523) (lf 14027448523)) (lf 58830516477995)) (node (node (lf 117110136283283) (lf 589831) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855234388183685070992) (lf 8486484170782192386124) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 103367511432038939215151174) (lf 8560145022098342395936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16175194289)) (node (node (lf 85231410240267290920763402) (lf 8633886960198017777692) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550815914) (lf 666609718516678668) (lf 12550815914) (lf 12550815914)) (node (lf 6510321693) (lf 8560172060188781084734) (lf 6510321693) (lf 6510321693)) (lf 3195139)) (node (node (lf 12013887651) (lf 98967589650476) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 6272559594774731063308) (lf 44535120453701) (lf 44535120453701)) (lf 128108474425541) (lf 3440955)))) (node (node (node (node (lf 548883) (lf 3424585) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 125355869110316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877828) (lf 6493974566855176880140) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 135805726957799)) (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (node (lf 96768634470540) (lf 123157785346106) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353741) (lf 7674611229068567592982) (lf 132506252353741) (lf 132506252353741)) (lf 7315693645)) (node (node (lf 118207768879251) (lf 139654083960944) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170901) (lf 123159530176596) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061472918) (lf 8560081975002093977638) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1859795)) (node (node (lf 6375612447) (lf 8043735265026314502172) (lf 6375612447) (lf 6375612447)) (node (lf 140200551833775) (lf 972874284387729456) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161194702) (lf 8191327255104513048646) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227927))) (node (node (node (lf 1237127) (lf 3473749) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 112162266251316) (lf 26940786663433) (lf 26940786663433)) (node (lf 128657491853515) (lf 8560081960708442816524) (lf 128657491853515) (lf 128657491853515)) (lf 9076870068535266164902)) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 1035944469373550664) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 7969876227838769135638) (lf 14295916691) (lf 14295916691)) (lf 132507192058031)) (node (node (lf 2214797335) (lf 10201137176) (lf 2214797335) (lf 2214797335)) (node (lf 135801968320663) (lf 17047404630) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 7969885246033140170794) (lf 119311441764505) (lf 119311441764505)) (lf 16577781943)) (node (node (lf 2214830105) (lf 1144039660147474460) (lf 2214830105) (lf 2214830105)) (node (lf 5033730115) (lf 5460866824533992112136) (lf 5033730115) (lf 5033730115)) (lf 15101321433) (lf 3277089))) (node (node (node (lf 106507) (lf 3277151) (lf 106507) (lf 106507)) (node (lf 15637815465) (lf 8855491096656953032756) (lf 15637815465) (lf 15637815465)) (node (lf 114362968211596) (lf 7305631310497920057364) (lf 114362968211596) (lf 114362968211596)) (lf 13282160193960348811304)) (node (node (lf 945853788350218387) (lf 10470088732) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 7583703081) (lf 15435874376) (lf 7583703081) (lf 7583703081)) (node (lf 118761551708356) (lf 6494019613846566944800) (lf 118761551708356) (lf 118761551708356)) (lf 62129856913457)) (node (node (lf 88520954912905) (lf 17046896664) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064422427) (lf 126459138850916) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245066955) (lf 7969876242132420296752) (lf 122610245066955) (lf 122610245066955)) (lf 17114587327)) (node (node (lf 1008894837687255184) (lf 116559507521576) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1630279) (lf 8560172030501967134728) (lf 1630279) (lf 1630279)) (lf 15504007331) (lf 3506477))) (node (node (node (lf 112161730035853) (lf 3408231) (lf 112161730035853) (lf 112161730035853)) (node (lf 837765199746654370) (lf 125356540198966) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 13893198023) (lf 7674701299961603538964) (lf 13893198023) (lf 13893198023)) (lf 109412288167125515646877738)) (node (node (lf 117110136348821) (lf 13691314252) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 8412724216084984234060) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 8191237162221244547104) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 132506789224625)) (node (node (lf 18143888236565) (lf 837755297430192156) (lf 18143888236565) (lf 18143888236565)) (node (lf 4094124077) (lf 792710508083281932) (lf 4094124077) (lf 4094124077)) (node (lf 1826911) (lf 7674737355146901635140) (lf 1826911) (lf 1826911)) (lf 3383707)) (node (node (lf 15369314467) (lf 954857684640268332) (lf 15369314467) (lf 15369314467)) (node (lf 48933703852103) (lf 7305577262904345001996) (lf 48933703852103) (lf 48933703852103)) (lf 127558718603460) (lf 3244351)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 131952938975276) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979623499) (lf 7969714092754625363980) (lf 58829979623499) (lf 58829979623499)) (lf 128108608413863)) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 128655343566906) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 7305703369191469744150) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 62129856929895)) (node (node (lf 100615985488019) (lf 8412417942723020161048) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228309031) (lf 1144039663905570900) (lf 4228309031) (lf 4228309031)) (node (lf 48934106603593) (lf 8560145025396877279270) (lf 48934106603593) (lf 48934106603593)) (lf 958565)) (node (node (lf 4228112407) (lf 117658213859356) (lf 4228112407) (lf 4228112407)) (node (lf 1144019320927797406) (lf 1044931878828441648) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918370892693662) (lf 8781587038866296668234) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162395))) (node (node (node (lf 40134926016521) (lf 3408215) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241161) (lf 116560312827956) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 8560172032700990390284) (lf 44535388921869) (lf 44535388921869)) (lf 57731273498697)) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 14362001480) (lf 16040452263) (lf 16040452263)) (node (lf 981902380739747986) (lf 8560226081394077073430) (lf 981902380739747986) (lf 981902380739747986)) (lf 140203773485263)) (node (node (lf 5972893719) (lf 119856968712216) (lf 5972893719) (lf 5972893719)) (node (lf 1107986125593821334) (lf 1144037465284935770) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008925627905638552) (lf 8191291210914331230250) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 1007675)) (node (node (lf 6509830169) (lf 17046929436) (lf 6509830169) (lf 6509830169)) (node (lf 46734412128323) (lf 8559964864919107715080) (lf 46734412128323) (lf 46734412128323)) (lf 123709622460577) (lf 3260711))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 17047126068) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8781370836397368541204) (lf 6376005711) (lf 6376005711)) (lf 132506789388457)) (node (node (lf 46731190542357) (lf 12080701492) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 2080840) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761551593620) (lf 7010555469509138186272) (lf 118761551593620) (lf 118761551593620)) (lf 13577312605488510992464)) (node (node (lf 720660063086346376) (lf 7527046286976412385308) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 17047519332) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14698561738) (lf 8781541988576371720240) (lf 14698561738) (lf 14698561738)) (lf 140203773386943)) (node (node (lf 6644097059) (lf 123156577386536) (lf 6644097059) (lf 6644097059)) (node (lf 98531217785703672605851654) (lf 7969930263337716285448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 59930430972003) (lf 3391797))) (node (node (node (lf 253963) (lf 3228009) (lf 253963) (lf 253963)) (node (lf 1053944579064422562) (lf 17047142454) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 7969885233938512265236) (lf 16040714439) (lf 16040714439)) (lf 129207851638955)) (node (node (lf 954862087519248530) (lf 15033491552) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12282405043) (lf 8855464088253328293964) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 8560181050895361425440) (lf 135804250415303) (lf 135804250415303)) (lf 958563)) (node (node (lf 85837127663781805736280084) (lf 918820090991411228) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499741) (lf 972859990736568342) (lf 499741) (lf 499741)) (node (lf 52232909938767) (lf 8560199085085080240196) (lf 52232909938767) (lf 52232909938767)) (lf 3293449)) (node (node (lf 12148121769) (lf 11543314476) (lf 12148121769) (lf 12148121769)) (node (lf 48933166964745) (lf 8191020978444014092300) (lf 48933166964745) (lf 48933166964745)) (lf 61029942616103) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 125355869667490) (lf 112161729380396) (lf 125355869667490) (lf 125355869667490)) (node (lf 57730333745221) (lf 7231799293808627335180) (lf 57730333745221) (lf 57730333745221)) (lf 65427854647335)) (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (node (lf 11068532865974057410602) (lf 112162668904506) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192781) (lf 7231844335302459260950) (lf 62128917192781) (lf 62128917192781)) (lf 7584194667)) (node (node (lf 84022336846697872777953286) (lf 15435874315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 128656551526476) (lf 12282388643) (lf 12282388643)) (node (lf 122609976533143) (lf 8191327234213792120864) (lf 122609976533143) (lf 122609976533143)) (lf 1007699)) (node (node (lf 10738704524) (lf 1035913683047874588) (lf 10738704524) (lf 10738704524)) (node (lf 4228341815) (lf 972865488697360416) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 8560262135479863541828) (lf 123710025195735) (lf 123710025195735)) (lf 3162383))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 8855274923874838855732) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 6494019602851450667020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 135805726941351)) (node (node (lf 5435957257) (lf 3473779) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1008918473160097864) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069898653840) (lf 7231979443291280621590) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 13503521126143398363182)) (node (node (lf 7896026202252887867526) (lf 92369177608216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65425170161703) (lf 119861129461846) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287332425) (lf 7231916403891613597738) (lf 53332287332425) (lf 53332287332425)) (lf 7986798647)) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 4228259873) (lf 936857581996605510) (lf 4228259873) (lf 4228259873)) (node (lf 53332689952801) (lf 8781695128555888640080) (lf 53332689952801) (lf 53332689952801)) (lf 3326235))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879653543) (lf 123157382692916) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114897932) (lf 8560226075896518934540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129454227529)) (node (node (lf 1543675923) (lf 9060286475) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 14630469704) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 1044923081459761178) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9372026984762366017710)) (node (node (lf 5972893705) (lf 8634103130781108699160) (lf 5972893705) (lf 5972893705)) (node (lf 450585) (lf 17047437402) (lf 450585) (lf 450585)) (node (lf 51133398212635) (lf 7305766433879904206896) (lf 51133398212635) (lf 51133398212635)) (lf 761917)) (node (node (lf 123705863938201) (lf 8264979106917989695528) (lf 123705863938201) (lf 123705863938201)) (node (lf 46734412128261) (lf 8560036922513145774088) (lf 46734412128261) (lf 46734412128261)) (lf 7181492323) (lf 3244331))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 112162400469046) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 7010555462912068419604) (lf 6375989319) (lf 6375989319)) (lf 1925227)) (node (node (lf 117108257235091) (lf 123151745351687) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030800529) (lf 1144030867275546700) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641470535) (lf 8781442900588476366880) (lf 52232641470535) (lf 52232641470535)) (lf 132507192074449)) (node (node (lf 972865490711117960) (lf 7822230220953321111580) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155454634) (lf 17047568490) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241869853) (lf 8781623053369664536624) (lf 6241869853) (lf 6241869853)) (lf 17047617760)) (node (node (lf 11476983971) (lf 17047027752) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250566) (lf 666609712409772044) (lf 126457663250566) (lf 126457663250566)) (lf 13134604255219359170628) (lf 3277113)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 8781325796003048243212) (lf 48933703852041) (lf 48933703852041)) (lf 131407277777123)) (node (node (lf 1302663) (lf 3260783) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 8634058113476532584506) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298454544) (lf 8560009908611962896406) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 7584194661)) (node (node (lf 84023517546408279781031942) (lf 16107044871) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 8265123246295321624660) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 8781695102167609573408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023651)) (node (node (lf 2214846491) (lf 8265060165114212745244) (lf 2214846491) (lf 2214846491)) (node (lf 140200551866551) (lf 855780694075883568) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612375) (lf 7969930297422576746566) (lf 140202699612375) (lf 140202699612375)) (lf 3293455))) (node (node (node (lf 319495) (lf 3375445) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 1053941275965325364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 7305703363693911605260) (lf 129207314800843) (lf 129207314800843)) (lf 9076870068535266394278)) (node (node (lf 9731940489) (lf 3252619) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 981901273039798344) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 7305793441184017317910) (lf 6107619411) (lf 6107619411)) (lf 132507192090831)) (node (node (lf 18143619768341) (lf 102264782405656) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 126458199326806) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 8560081977201117233194) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17114783959)) (node (node (lf 999903581619609750) (lf 1144037461124186140) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 401441) (lf 1044949471014486096) (lf 401441) (lf 401441)) (lf 12986944728738600452128) (lf 3522845))) (node (node (node (lf 83572548509830) (lf 3490139) (lf 83572548509830) (lf 83572548509830)) (node (lf 128104984289447) (lf 125356405981236) (lf 128104984289447) (lf 128104984289447)) (node (lf 114362968260804) (lf 6493929535256949604372) (lf 114362968260804) (lf 114362968260804)) (lf 13282160193960349040712)) (node (node (lf 14161191059) (lf 10200743943) (lf 14161191059) (lf 14161191059)) (node (lf 3288702993) (lf 1080989262411497544) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 1044942872669356058) (lf 119311307530437) (lf 119311307530437)) (lf 9372022478413690945710)) (node (node (lf 88520954929289) (lf 8855491081263790243864) (lf 88520954929289) (lf 88520954929289)) (node (lf 1405152774043533336) (lf 128657893703776) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 104576584825608357357961242) (lf 8781505959779352690736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114783935)) (node (node (lf 1008894837821505688) (lf 11274879016) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14228750533) (lf 7305793433487435923464) (lf 14228750533) (lf 14228750533)) (lf 15772459235) (lf 3375405))) (node (node (node (lf 112160656195725) (lf 3506533) (lf 112160656195725) (lf 112160656195725)) (node (lf 129205167038635) (lf 117659958689846) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448519) (lf 7969786154746709934100) (lf 14027448519) (lf 14027448519)) (lf 109412288176133265261609034)) (node (node (lf 99516339658901) (lf 1105992) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080961229026328720) (lf 8855419052257054507084) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103366625961301253300994070) (lf 8781505950983259668512) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 132507191877809)) (node (node (lf 85232590831888008332066826) (lf 98966515908636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454634) (lf 666609718919331852) (lf 104466155454634) (lf 104466155454634)) (node (lf 6241820749) (lf 7674737351848366751806) (lf 6241820749) (lf 6241820749)) (lf 3252619)) (node (node (lf 15235113123) (lf 1144013272941756460) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 6493920523659648335884) (lf 48933166964805) (lf 48933166964805)) (lf 15638241507) (lf 3473723)))) (node (node (node (node (lf 548899) (lf 3490121) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 126455380754476) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877768) (lf 7231844329804901122060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 131407277777095)) (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8634103149472806371386) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 8781415873493153955862) (lf 123709085556881) (lf 123709085556881)) (lf 7315693613)) (node (node (lf 100615985504407) (lf 2080903) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148162708) (lf 1144037464882282580) (lf 12148162708) (lf 12148162708)) (node (lf 9076798001593970114710) (lf 7231979452087373643814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1859763)) (node (node (lf 2080595991) (lf 8265096193911231774748) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833759) (lf 972874284790382640) (lf 140200551833759) (lf 140200551833759)) (node (lf 8265145767599913156766) (lf 8560262136579375169606) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277079))) (node (node (node (lf 1368199) (lf 3490133) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 8265096207105371308084) (lf 57727649128487) (lf 57727649128487)) (node (lf 128657491869899) (lf 8781442889593360089100) (lf 128657491869899) (lf 128657491869899)) (lf 9076870067985174806694)) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 1080980466318344264) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 8781532967083465801750) (lf 14698602707) (lf 14698602707)) (lf 140203773485287)) (node (node (lf 48930482233367) (lf 112160387203096) (lf 48930482233367) (lf 48930482233367)) (node (lf 855784546461073558) (lf 8486511200076538052698) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509721) (lf 8781541985277836836906) (lf 123709622509721) (lf 123709622509721)) (lf 16577650871)) (node (node (lf 53328528777241) (lf 126454307012636) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 5903633718300100444168) (lf 5033746499) (lf 5033746499)) (lf 123710025179297) (lf 3162407))) (node (node (node (lf 221195) (lf 3318163) (lf 221195) (lf 221195)) (node (lf 15637749897) (lf 128654940913716) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 7674566191972782178324) (lf 1695823) (lf 1695823)) (lf 132506789404901)) (node (node (lf 1220629) (lf 11275395112) (lf 1220629) (lf 1220629)) (node (lf 62125695639569) (lf 15704342600) (lf 62125695639569) (lf 62125695639569)) (node (lf 118761551708308) (lf 7674611234566125731872) (lf 118761551708308) (lf 118761551708308)) (lf 62129856716849)) (node (node (lf 119307817394325) (lf 92369446043676) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638576115755) (lf 8855491123045232099428) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489244874) (lf 8560172052492199690288) (lf 122060489244874) (lf 122060489244874)) (lf 140204310388959)) (node (node (lf 1335331) (lf 117659019165736) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 7674737322161552801800) (lf 56630687899719) (lf 56630687899719)) (lf 15772442787) (lf 3522861))) (node (node (node (lf 253969) (lf 3424615) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 126456051843126) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966972619) (lf 7305793440084505690132) (lf 14966972619) (lf 14966972619)) (lf 131407411962059)) (node (node (lf 810733705035423890) (lf 14228185172) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3691421747) (lf 8486511192379956658252) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 8781532972581023940640) (lf 119311441748167) (lf 119311441748167)) (lf 16174948529)) (node (node (lf 18143888236557) (lf 8043618171436002656284) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094124061) (lf 792710508485935116) (lf 4094124061) (lf 4094124061)) (node (lf 53332690034775) (lf 7969885260326791331908) (lf 53332690034775) (lf 53332690034775)) (lf 3178761)) (node (node (lf 12148121763) (lf 981879282807144492) (lf 12148121763) (lf 12148121763)) (node (lf 57729796874311) (lf 7453151215494289850380) (lf 57729796874311) (lf 57729796874311)) (lf 1892455) (lf 3277119)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 17047060524) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979639883) (lf 8191075021639542636556) (lf 58829979639883) (lf 58829979639883)) (lf 131407143526599)) (node (node (lf 2214731789) (lf 3482023) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 7674638250666331865110) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 13503521126143666995278)) (node (node (lf 118209782145171) (lf 8486204919017992585240) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309015) (lf 126458065109076) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 7969876236634862157862) (lf 48934106603545) (lf 48934106603545)) (lf 958549)) (node (node (lf 6375596055) (lf 8265123215508996046876) (lf 6375596055) (lf 6375596055)) (node (lf 9371806279240076607646) (lf 972881981371777086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9371950412022486253726) (lf 8781695125257353756746) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3195163))) (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288670217) (lf 117659824472116) (lf 3288670217) (lf 3288670217)) (node (lf 42336231399437) (lf 8781532961585907662860) (lf 42336231399437) (lf 42336231399437)) (lf 57731273498665)) (node (node (lf 14027071633) (lf 3473789) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 1008926169741606984) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 8781587010278994346006) (lf 1744981) (lf 1744981)) (lf 140203773485231)) (node (node (lf 1677893641) (lf 8412724187497681911832) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220062870) (lf 125358956118106) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311374647448) (lf 8560226092389193351210) (lf 119311374647448) (lf 119311374647448)) (lf 1007725)) (node (node (lf 6509830161) (lf 6641602578033813061672) (lf 6509830161) (lf 6509830161)) (node (lf 46734412161093) (lf 7969714090555602108424) (lf 46734412161093) (lf 46734412161093)) (lf 1013431976446263456) (lf 3309863))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 8264979114614571089974) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 131957033582820)) (node (node (lf 46732801187861) (lf 100064618414134) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 8043735291414593568844) (lf 132503030849709) (lf 132503030849709)) (node (lf 1761367) (lf 7231916398394055458848) (lf 1761367) (lf 1761367)) (lf 13577312605488510992432)) (node (node (lf 7969714099905612644488) (lf 8043555121041219354652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665754) (lf 128658296356966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122060489244874) (lf 7969930285327948841008) (lf 122060489244874) (lf 122060489244874)) (lf 1148553160883421374)) (node (node (lf 1368227) (lf 125355600674856) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 8560226073697495678984) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 57731139264581) (lf 3424565))) (node (node (node (lf 385055) (lf 3309929) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 918836583665827898) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 8781541973183208931348) (lf 16040845519) (lf 16040845519)) (lf 130857656139978)) (node (node (lf 954862087519273109) (lf 15301640199) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12550840499) (lf 125358016593996) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 8781541979780278698016) (lf 119311441649815) (lf 119311441649815)) (lf 958547)) (node (node (lf 85837127663781805736280076) (lf 954848888547246108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 118755510911002) (lf 4094074925) (lf 4094074925)) (node (lf 105784551419033653416149022) (lf 7969930296323065118788) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326217)) (node (node (lf 15369347241) (lf 8043699245025388494892) (lf 15369347241) (lf 15369347241)) (node (lf 57729259986953) (lf 8559955859918876213260) (lf 57729259986953) (lf 57729259986953)) (lf 57731273252903) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 125356406538402) (lf 116559775957036) (lf 125356406538402) (lf 125356406538402)) (node (lf 48933166948361) (lf 7305586270103599759372) (lf 48933166948361) (lf 48933166948361)) (lf 108203214782563847118798918)) (node (node (lf 1302673) (lf 3457387) (lf 1302673) (lf 1302673)) (node (lf 90673421238059478307651596) (lf 116560715481146) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 7305631311597431685142) (lf 62128917192777) (lf 62128917192777)) (lf 7315742821)) (node (node (lf 84023517438318590189256710) (lf 139653412872294) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 131955086458956) (lf 12282388627) (lf 12282388627)) (node (lf 135804653068439) (lf 8560262115688654241824) (lf 135804653068439) (lf 135804653068439)) (lf 811091)) (node (node (lf 10537304204) (lf 1080949679992668188) (lf 10537304204) (lf 10537304204)) (node (lf 11732412989545260630046) (lf 1044923082332766240) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 8781623064364780814404) (lf 123710025195727) (lf 123710025195727)) (lf 3211535))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 102266661453876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416455883) (lf 8781415867995595816972) (lf 120410416455883) (lf 120410416455883)) (lf 131407143297191)) (node (node (lf 3288604689) (lf 3506547) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1026932871938015304) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7305766419586253045782) (lf 1728595) (lf 1728595)) (lf 13503516619794991923246)) (node (node (lf 7896026205551489900678) (lf 94568200896536) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642841255) (lf 123159664394326) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 7305703380186586021930) (lf 53332287332377) (lf 53332287332377)) (lf 7986667575)) (node (node (lf 12819095703) (lf 8486511165991677591580) (lf 12819095703) (lf 12819095703)) (node (lf 499761) (lf 972886379418288198) (lf 499761) (lf 499761)) (node (lf 53332287299617) (lf 8781695132953935151192) (lf 53332287299617) (lf 53332287299617)) (lf 3375389))) (node (node (node (lf 79791760605869320014209030) (lf 3391835) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11342766217) (lf 8486529193584326639668) (lf 11342766217) (lf 11342766217)) (node (lf 114912724082885) (lf 8781587004781436207116) (lf 114912724082885) (lf 114912724082885)) (lf 62129454227497)) (node (node (lf 1812127763) (lf 756688309341978648) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 1035951066443415624) (lf 3288703017) (lf 3288703017)) (node (lf 102762974708232082422267924) (lf 792726996127137818) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8855513644349823500462)) (node (node (lf 88520954929301) (lf 8855464059666025971736) (lf 88520954929301) (lf 88520954929301)) (node (lf 434217) (lf 125359358771296) (lf 434217) (lf 434217)) (node (lf 52232909840411) (lf 7674701315354766327856) (lf 52232909840411) (lf 52232909840411)) (lf 14020074998952721350716)) (node (node (lf 123705863938193) (lf 8633913988392851816488) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681079912863791333380) (lf 7674611221371986198536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6913024067) (lf 3260715))) (node (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 8265096208204882935862) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 7231916391796985692180) (lf 7449731143) (lf 7449731143)) (lf 59930564976683)) (node (node (lf 99516339626131) (lf 126452897726536) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 117661435084876) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65427317907527) (lf 7674701306558673305632) (lf 65427317907527) (lf 65427317907527)) (lf 132507192074417)) (node (node (lf 50031738724379) (lf 8264952078723155656732) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752216242) (lf 17047617648) (lf 12752216242) (lf 12752216242)) (node (lf 6510321749) (lf 8781695110963702595632) (lf 6510321749) (lf 6510321749)) (lf 3162371)) (node (node (lf 12013854883) (lf 6862999537914772619308) (lf 12013854883) (lf 12013854883)) (node (lf 126458200121478) (lf 5903624713299868942348) (lf 126458200121478) (lf 126458200121478)) (lf 13134604257418382426180) (lf 3359035)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 56628540153895) (lf 8634103141776224976940) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874249) (lf 891789696731136012) (lf 57729796874249) (lf 57729796874249)) (lf 128108608643271)) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 119859250413626) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 8781370837496880168982) (lf 123709085573325) (lf 123709085573325)) (lf 7584194637)) (node (node (lf 87421443301523) (lf 16107233392) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187605) (lf 119860995244116) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571222) (lf 7305676356389798494246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023635)) (node (node (lf 2214846487) (lf 8855355975473992138780) (lf 2214846487) (lf 2214846487)) (node (lf 140200551866543) (lf 936845487368699952) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 8560226107782356140102) (lf 140202699612367) (lf 140202699612367)) (lf 3326223))) (node (node (node (lf 581639) (lf 3391829) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 12080185396) (lf 1384489) (lf 1384489)) (node (lf 119860593524939) (lf 7674638245168773726220) (lf 119860593524939) (lf 119860593524939)) (lf 8781695141208057757862)) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 1008922871206674504) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 7453367393773962166294) (lf 14430150867) (lf 14430150867)) (lf 132507192090799)) (node (node (lf 1677910037) (lf 1008889885857742872) (lf 1677910037) (lf 1677910037)) (node (lf 135802505322663) (lf 128657222615126) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691792317210438467608) (lf 7674728333653995716650) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114783927)) (node (node (lf 1318945) (lf 8486529180390187106332) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 1044953869060997208) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 12986944727638820388896) (lf 3178785))) (node (node (node (lf 92368641532038) (lf 3539291) (lf 92368641532038) (lf 92368641532038)) (node (lf 128104447402121) (lf 1144039661758087220) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362968260748) (lf 891794094777647124) (lf 114362968260748) (lf 114362968260748)) (lf 108807456308923179341512744)) (node (node (lf 12013723795) (lf 10201653272) (lf 12013723795) (lf 12013723795)) (node (lf 7583703085) (lf 15301640264) (lf 7583703085) (lf 7583703085)) (node (lf 117112149942421) (lf 999917870841004058) (lf 117112149942421) (lf 117112149942421)) (lf 1974385)) (node (node (lf 119307817394327) (lf 128653061865496) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 7305793455477668479024) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114718431)) (node (node (lf 1008894837821505680) (lf 112161460944936) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15302492357) (lf 7674728314962298044424) (lf 15302492357) (lf 15302492357)) (lf 15369789603) (lf 3391789))) (node (node (node (lf 112161729937549) (lf 3539301) (lf 112161729937549) (lf 112161729937549)) (node (lf 129205167055019) (lf 119858981978166) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966989007) (lf 8560081965106489327636) (lf 14966989007) (lf 14966989007)) (lf 109412288176133265261609002)) (node (node (lf 117108525703317) (lf 589835) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026295952) (lf 119860458373196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 103367511432038939215151126) (lf 7305793446681575456800) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16175145169)) (node (node (lf 85232590957989897410068490) (lf 1144013271868014620) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499771) (lf 720652914045222924) (lf 499771) (lf 499771)) (node (lf 6241820701) (lf 7969885257028256448574) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 11611218083) (lf 100067101294636) (lf 11611218083) (lf 11611218083)) (node (lf 57729259987013) (lf 7010429357724455305228) (lf 57729259987013) (lf 57729259987013)) (lf 15369789637) (lf 3506491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 8855491092258906521644) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99135754527527676485861384) (lf 7305631306099873546252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 131407277777063)) (node (node (lf 1695919) (lf 3408241) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 7010555464011580047382) (lf 132505178579089) (lf 132505178579089)) (lf 7315497005)) (node (node (lf 118208171548823) (lf 6862891440528599253016) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 8486529211176512684116) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7305766428382346068006) (lf 1777753) (lf 1777753)) (lf 1728691)) (node (node (lf 4228112411) (lf 116558702215196) (lf 4228112411) (lf 4228112411)) (node (lf 860289795624386718) (lf 999895882152001584) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 9371954918371161194654) (lf 8781623065464292442182) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3293463))) (node (node (node (lf 1630343) (lf 3539285) (lf 1630343) (lf 1630343)) (node (lf 2751782921) (lf 8412670159695316156468) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 7305793435686459179020) (lf 1679437) (lf 1679437)) (lf 1908841)) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 14227767368) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 8781541974282720559126) (lf 14430134419) (lf 14430134419)) (lf 131407411994831)) (node (node (lf 1677910025) (lf 116558433779736) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220161190) (lf 8634085152666482901082) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622493337) (lf 7674755355251759988778) (lf 123709622493337) (lf 123709622493337)) (lf 1007723)) (node (node (lf 53328528777233) (lf 128653330300956) (lf 53328528777233) (lf 53328528777233)) (node (lf 5570617411) (lf 7010438362724686807048) (lf 5570617411) (lf 5570617411)) (lf 123710025113761) (lf 3211559))) (node (node (node (lf 352267) (lf 3342687) (lf 352267) (lf 352267)) (node (lf 128104984289417) (lf 1144042960293019700) (lf 128104984289417) (lf 128104984289417)) (node (lf 5436465227) (lf 7969714097152671875092) (lf 5436465227) (lf 5436465227)) (lf 128108608659625)) (node (node (lf 46731190509587) (lf 11543830572) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583703057) (lf 139653681070152) (lf 7583703057) (lf 7583703057)) (node (lf 972894631594852500) (lf 8560054950105794822176) (lf 972894631594852500) (lf 972894631594852500)) (lf 62129722695729)) (node (node (lf 119307280490633) (lf 6641602571436743295004) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576050203) (lf 128658162139236) (lf 34638576050203) (lf 34638576050203)) (node (lf 14899962066) (lf 7674737344151785357360) (lf 14899962066) (lf 14899962066)) (lf 140204310388927)) (node (node (lf 2886000675) (lf 8486484150990983086120) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 7969885227341442498568) (lf 56630687883331) (lf 56630687883331)) (lf 1053968771944571042) (lf 3178801))) (node (node (node (lf 385041) (lf 3457383) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 128655075131446) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16040714443) (lf 8781532965983954173972) (lf 16040714443) (lf 16040714443)) (lf 131407411962027)) (node (node (lf 954848893111279762) (lf 14362402902) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 7674737335355692335136) (lf 122610110881991) (lf 122610110881991)) (lf 1085498367650955440)) (node (node (lf 15944730714125) (lf 8264979100320919928860) (lf 15944730714125) (lf 15944730714125)) (node (lf 499765) (lf 891789700288266252) (lf 499765) (lf 499765)) (node (lf 53332690001999) (lf 8560181070686570725444) (lf 53332690001999) (lf 53332690001999)) (lf 3227913)) (node (node (lf 15369347235) (lf 1026915279751938092) (lf 15369347235) (lf 15369347235)) (node (lf 44535120453641) (lf 7674512144379207122956) (lf 44535120453641) (lf 44535120453641)) (lf 61029942616163) (lf 3309887)))) (node (node (node (node (lf 10872832134) (lf 3391821) (lf 10872832134) (lf 10872832134)) (node (lf 127005338443943) (lf 100067638165556) (lf 127005338443943) (lf 127005338443943)) (node (lf 99739700883462732043010058) (lf 8560009903114404757516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407143526567)) (node (node (lf 5435957261) (lf 3506545) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 17047175226) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 7969786155846221561878) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 13503521126143666995246)) (node (node (lf 118209782210711) (lf 85772107743256) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691307031) (lf 128657088397396) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348809) (lf 8560172046994641551398) (lf 53332287348809) (lf 53332287348809)) (lf 958517)) (node (node (lf 6375858207) (lf 8634058096983858167836) (lf 6375858207) (lf 6375858207)) (node (lf 4228358193) (lf 936856482887630916) (lf 4228358193) (lf 4228358193)) (node (lf 1843297) (lf 8560262142076933308496) (lf 1843297) (lf 1843297)) (lf 3244315))) (node (node (node (lf 79790579942186610048679940) (lf 3490135) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 119858847760436) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 7674737324360576057356) (lf 44535388872717) (lf 44535388872717)) (lf 62129454243913)) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 1026940568519524424) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 46734814781461) (lf 882793492458504218) (lf 46734814781461) (lf 46734814781461)) (lf 140203773452495)) (node (node (lf 2214797321) (lf 8486511163792654336024) (lf 2214797321) (lf 2214797321)) (node (lf 9076653868811560468630) (lf 126458467762266) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687640) (lf 8781587021274110623786) (lf 123159866687640) (lf 123159866687640)) (lf 1007677)) (node (node (lf 87046200935750735069642768) (lf 94569274638376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 8560009900915381501960) (lf 55530505183301) (lf 55530505183301)) (lf 1859683) (lf 3326247))) (node (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 102266795671606) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 7305676346494193844244) (lf 5302214727) (lf 5302214727)) (lf 1080992019110461608)) (node (node (lf 46732801122309) (lf 12214919222) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030849705) (lf 8265096220299510841420) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775721031) (lf 7305703374689027883040) (lf 52232775721031) (lf 52232775721031)) (lf 13577312605488510795824)) (node (node (lf 972865490711134356) (lf 8855211860285916020764) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178124558541550600218) (lf 131956831289446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321755) (lf 8560226095687728234544) (lf 6510321755) (lf 6510321755)) (lf 2089201)) (node (node (lf 1400995) (lf 126455112319016) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768226848774) (lf 8560262102494514708488) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 59930430971973) (lf 3473717))) (node (node (node (lf 647199) (lf 3342697) (lf 647199) (lf 647199)) (node (lf 33538393350187) (lf 954865381221662778) (lf 33538393350187) (lf 33538393350187)) (node (lf 1712209) (lf 8781587009179482718228) (lf 1712209) (lf 1712209)) (lf 130857656139946)) (node (node (lf 1237015) (lf 15301927012) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 8855473095452583051340) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 7969930276531855818784) (lf 122609976631495) (lf 122609976631495)) (lf 1007735)) (node (node (lf 85837127663781805736230924) (lf 981870486714122268) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 792721503199559712) (lf 4094074909) (lf 4094074909)) (node (lf 12913153249393756454942) (lf 8560226106682844512324) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178765)) (node (node (lf 15369412777) (lf 8412634126500250615852) (lf 15369412777) (lf 15369412777)) (node (lf 48933703852101) (lf 8781316788803793485836) (lf 48933703852101) (lf 48933703852101)) (lf 61029808365607) (lf 3522881))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 125356406571170) (lf 117659287601196) (lf 125356406571170) (lf 125356406571170)) (node (lf 57729259970569) (lf 7453160222693544607756) (lf 57729259970569) (lf 57729259970569)) (lf 108203214782563847118798886)) (node (node (lf 1433745) (lf 3162479) (lf 1433745) (lf 1433745)) (node (lf 11068532865973856059404) (lf 117660227125306) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 101553310987325458780586000) (lf 7674566193072293806102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7315742797)) (node (node (lf 84023517546404981246148614) (lf 15704580202) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824099) (lf 17047322700) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8781623044573571514400) (lf 135804116066455) (lf 135804116066455)) (lf 811059)) (node (node (lf 87971467526284) (lf 10469572636) (lf 87971467526284) (lf 87971467526284)) (node (lf 105015911309487) (lf 972868787232243750) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195679) (lf 8560289157077627813956) (lf 123710025195679) (lf 123710025195679)) (lf 3244303))) (node (node (node (lf 73735) (lf 3293521) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 918833285130944564) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509478091) (lf 7010555458514021908492) (lf 129206509478091) (lf 129206509478091)) (lf 135805189808295)) (node (node (lf 5436088337) (lf 3539315) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1080976068271767624) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 7674701301061115166742) (lf 5839167571) (lf 5839167571)) (lf 132507192090855)) (node (node (lf 7896026205551422750854) (lf 98966247473176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841239) (lf 125358687682646) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972287513) (lf 7674638261661448142890) (lf 48933972287513) (lf 48933972287513)) (lf 1684411688424226870)) (node (node (lf 14966579351) (lf 8634085118581622439964) (lf 14966579351) (lf 14966579351)) (node (lf 499745) (lf 972891876573773904) (lf 499745) (lf 499745)) (lf 12986944728738600517712) (lf 3440925))) (node (node (node (lf 92919001391241) (lf 3440987) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749927) (lf 8634103146174271488052) (lf 15637749927) (lf 15637749927)) (node (lf 114912724082829) (lf 8191327223218675843084) (lf 114912724082829) (lf 114912724082829)) (lf 57731139051561)) (node (node (lf 10134659219) (lf 83571943997464) (lf 10134659219) (lf 10134659219)) (node (lf 26941055115281) (lf 1053965465221333064) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726246480931749908) (lf 1044931877552914458) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9372026984762365821102)) (node (node (lf 84122774184073) (lf 125354526933016) (lf 84122774184073) (lf 84122774184073)) (node (lf 434201) (lf 1144039664710877280) (lf 434201) (lf 434201)) (node (lf 50033349713947) (lf 7969849220534656024624) (lf 50033349713947) (lf 50033349713947)) (lf 17114783983)) (node (node (lf 123705863905425) (lf 102265856147496) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377247941) (lf 7969786148149640167432) (lf 125908377247941) (lf 125908377247941)) (lf 6913024035) (lf 3309867))) (node (node (node (lf 112711552966797) (lf 3424613) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 8412670160794827784246) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 7305703368091958116372) (lf 7449862223) (lf 7449862223)) (lf 61030076604459)) (node (node (lf 117108525670547) (lf 131948912115719) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328744) (lf 8265123241897275113548) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 52232641372183) (lf 7969849211738563002400) (lf 52232641372183) (lf 52232641372183)) (lf 16175194321)) (node (node (lf 50031738740763) (lf 8412526031313100505116) (lf 50031738740763) (lf 50031738740763)) (node (lf 12752216234) (lf 936823497136144392) (lf 12752216234) (lf 12752216234)) (node (lf 6510321741) (lf 7305793463174249873470) (lf 6510321741) (lf 6510321741)) (lf 3187075)) (node (node (lf 15235080355) (lf 810742495758942252) (lf 15235080355) (lf 15235080355)) (node (lf 1035945575865442438) (lf 6124985642184786214924) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13134604257418583777348) (lf 3391803)))) (node (node (node (node (lf 286739) (lf 3408201) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 8855464070661142249516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 6272613637970259607564) (lf 57730333745161) (lf 57730333745161)) (lf 128108608643239)) (node (node (lf 1695879) (lf 3309935) (lf 1695879) (lf 1695879)) (node (lf 11611234445) (lf 1144034164602519610) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595533) (lf 6494019608349008805910) (lf 132505178595533) (lf 132505178595533)) (lf 7584194605)) (node (node (lf 100615582834835) (lf 16107044875) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363716799950764785684) (lf 1144034166347350100) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076770979996205891734) (lf 7674611237864660615206) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023603)) (node (node (lf 4228128799) (lf 112160655638556) (lf 4228128799) (lf 4228128799)) (node (lf 140200551866527) (lf 936845487771353136) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 8781587036667273412678) (lf 140202699612319) (lf 140202699612319)) (lf 3162391))) (node (node (node (lf 1122439) (lf 3424597) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 8855355988668131672116) (lf 3288670247) (lf 3288670247)) (node (lf 128656686547147) (lf 7969786150348663422988) (lf 128656686547147) (lf 128656686547147)) (lf 9076843046387410583718)) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1026937269984591944) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 7674728322658879438870) (lf 14698586323) (lf 14698586323)) (lf 132507192058063)) (node (node (lf 18143619768329) (lf 1080947480969412632) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 131955757547606) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 7674737340853250474026) (lf 123709622509781) (lf 123709622509781)) (lf 16577781975)) (node (node (lf 53328528793629) (lf 125354795368476) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 1071975466825269336) (lf 4765294659) (lf 4765294659)) (lf 123710025179345) (lf 3211553))) (node (node (node (lf 92369178402950) (lf 3162463) (lf 92369178402950) (lf 92369178402950)) (node (lf 11879653513) (lf 126455917625396) (lf 11879653513) (lf 11879653513)) (node (lf 112713499443340) (lf 7231844334202947633172) (lf 112713499443340) (lf 112713499443340)) (lf 13282128667113555558440)) (node (node (lf 14161207443) (lf 139648178380824) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 1080990361923141704) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307415701) (lf 1071984262045827098) (lf 119311307415701) (lf 119311307415701)) (lf 62129856913489)) (node (node (lf 119307280507017) (lf 131951596797976) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638710399003) (lf 17047486560) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 7674728336952530599984) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17114718399)) (node (node (lf 1008894837821472912) (lf 8265096200508301541416) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15302557893) (lf 7969876220142187741192) (lf 15302557893) (lf 15302557893)) (lf 15772475619) (lf 3457325))) (node (node (node (lf 918828892453732493) (lf 3359079) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167022243) (lf 123157516910646) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040730831) (lf 8781442893991406600212) (lf 16040730831) (lf 16040730831)) (lf 109412288176133265261412394)) (node (node (lf 117110136316053) (lf 17046757448) (lf 117110136316053) (lf 117110136316053)) (node (lf 1080961228892078224) (lf 1144034165810479180) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511405016791359471638) (lf 7969876233336327274528) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16175145137)) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 720652914447876108) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 8560226103384309628990) (lf 6241755165) (lf 6241755165)) (lf 3482023)) (node (node (lf 12148088995) (lf 102266124582956) (lf 12148088995) (lf 12148088995)) (node (lf 40136939708425) (lf 7231790286609372577804) (lf 40136939708425) (lf 40136939708425)) (lf 15638241477) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 128654404042796) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7674566187574735667212) (lf 1663051) (lf 1663051)) (lf 135805324288199)) (node (node (lf 927837191354318982) (lf 3441009) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 7231916392896497319958) (lf 132506252353681) (lf 132506252353681)) (lf 1957999)) (node (node (lf 118209782161559) (lf 702645109585575960) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405351) (lf 125358553464916) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348821) (lf 7674701309857208188966) (lf 53332287348821) (lf 53332287348821)) (lf 135255098540210)) (node (node (lf 6375596059) (lf 8265105201110486532124) (lf 6375596059) (lf 6375596059)) (node (lf 1144019321196232862) (lf 1044931878425788464) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918371161129118) (lf 8781695123058330501190) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326231))) (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 7046766631) (lf 8634031088580233429044) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 7969876222341210996748) (lf 44535388921925) (lf 44535388921925)) (lf 62129454243941)) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 1008923970718318664) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7674755344256643710998) (lf 14698569875) (lf 14698569875)) (lf 131407411994799)) (node (node (lf 48929945346057) (lf 117657945423896) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220161174) (lf 123159932829786) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159866687700) (lf 7969930282029413957674) (lf 123159866687700) (lf 123159866687700)) (lf 1007707)) (node (node (lf 6509830173) (lf 131951865233436) (lf 6509830173) (lf 6509830173)) (node (lf 1613893) (lf 7969669054559328321544) (lf 1613893) (lf 1613893)) (lf 15101272273) (lf 3227943))) (node (node (node (lf 614411) (lf 3375457) (lf 614411) (lf 614411)) (node (lf 1044931881915957384) (lf 131953475846196) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 8560009907512451268628) (lf 5436465223) (lf 5436465223)) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 954862086109429812) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494582086001678942224) (lf 16107044936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112082825364) (lf 8781415878990712094752) (lf 117112082825364) (lf 117112082825364)) (lf 62129454063665)) (node (node (lf 119307817394313) (lf 6862963500321660567580) (lf 119307817394313) (lf 119307817394313)) (node (lf 32439015923739) (lf 131956697071716) (lf 32439015923739) (lf 32439015923739)) (node (lf 14899962058) (lf 7969885249331675054128) (lf 14899962058) (lf 14899962058)) (lf 140204310257855)) (node (node (lf 3422871587) (lf 119858042454056) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 8560181037701221892104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1876069) (lf 3244337))) (node (node (node (lf 647185) (lf 3178857) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 131953610063926) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966972615) (lf 7674737328758622568468) (lf 14966972615) (lf 14966972615)) (lf 131407411765419)) (node (node (lf 954862087250813074) (lf 14630838362) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3959873587) (lf 8634103159368411021388) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 7969885240535582031904) (lf 122610110881943) (lf 122610110881943)) (lf 974965)) (node (node (lf 18143888187405) (lf 102265050841116) (lf 18143888187405) (lf 18143888187405)) (node (lf 499757) (lf 936825696562053132) (lf 499757) (lf 499757)) (node (lf 53332690001951) (lf 8781541999571487998020) (lf 53332690001951) (lf 53332690001951)) (lf 3260681)) (node (node (lf 15369412771) (lf 1080958476085690412) (lf 15369412771) (lf 15369412771)) (node (lf 57730333745223) (lf 7969660049559096819724) (lf 57730333745223) (lf 57730333745223)) (lf 61029942616135) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 837768491569725492) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291179273090748661770) (lf 8781370831999322030092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 127008828350631)) (node (node (lf 2214731785) (lf 3359091) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 954875276826345544) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 8560081966206000955414) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 110620845065368920025317422)) (node (node (lf 6715326495144419672198) (lf 1144000077459849240) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638307680295) (lf 131955623329876) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348761) (lf 7969885243834116915238) (lf 53332287348761) (lf 53332287348761)) (lf 2023543)) (node (node (lf 10805829783) (lf 8855419025868775440412) (lf 10805829783) (lf 10805829783)) (node (lf 516145) (lf 972885279906660420) (lf 516145) (lf 516145)) (node (lf 53332690018385) (lf 8781623070961850581072) (lf 53332690018385) (lf 53332690018385)) (lf 3277083))) (node (node (node (lf 79791760533807327459983364) (lf 3277145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 8412724202890844700724) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947140) (lf 7969885229540465754124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129454243881)) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 1035947767908483144) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 891800691847462938) (lf 48933972254741) (lf 48933972254741)) (lf 140203773452463)) (node (node (lf 48930482233353) (lf 123155503644696) (lf 48930482233353) (lf 48930482233353)) (node (lf 450613) (lf 128657491050586) (lf 450613) (lf 450613)) (node (lf 123159866671256) (lf 8781623050071129653290) (lf 123159866671256) (lf 123159866671256)) (lf 893021)) (node (node (lf 88521357631641) (lf 98967321215016) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042054213) (lf 6494001586253917896712) (lf 55531042054213) (lf 55531042054213)) (lf 6913040483) (lf 3162411))) (node (node (node (lf 81000833945388945089052676) (lf 3490145) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 963870381587365942) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 7674611227969055965204) (lf 6375989323) (lf 6375989323)) (lf 131957033582760)) (node (node (lf 86321931657363) (lf 12483354682) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318390276241) (lf 8855392030659290234956) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775720983) (lf 7674638256163890004000) (lf 52232775720983) (lf 52232775720983)) (lf 13577312604388730732592)) (node (node (lf 972861642219094152) (lf 94568469331996) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178115550791936065562) (lf 17047535718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869909) (lf 8781587024572645507120) (lf 6241869909) (lf 6241869909)) (lf 2089185)) (node (node (lf 1466531) (lf 128654135607336) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 8781695088973470040072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 107598678076773038304280644) (lf 3506485))) (node (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 981886979388538938) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395977) (lf 936831191234068502) (lf 53331750395977) (lf 53331750395977)) (lf 130857655943338)) (node (node (lf 47830836387863) (lf 15301640203) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 126457528238156) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 8560226086891635212320) (lf 122609976631447) (lf 122609976631447)) (lf 974947)) (node (node (lf 87971467526284) (lf 1008892084880998428) (lf 87971467526284) (lf 87971467526284)) (node (lf 4094009373) (lf 936836691678330912) (lf 4094009373) (lf 4094009373)) (node (lf 12913153249393488019486) (lf 8781587035567761784900) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3195149)) (node (node (lf 15369412781) (lf 8633995055385167888428) (lf 15369412781) (lf 15369412781)) (node (lf 57729796874309) (lf 5903633720499123699724) (lf 57729796874309) (lf 57729796874309)) (lf 56631493189671) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p36687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc240dc7f710351e6645787988257030c0958102809b00bc0264f1f85ea0dbc6e64f1d833e025a78dc10f01a13c660ed82028f831f0413045478a8e150c6e64e9580563a523c4c0b3009502063c480809e2f02f478ac46b012d3c4e2538dcc9e2302f4787c46d012d1db63b680609e1b09540264f0b8da61222784c4e509c63732783c8030ee53c163cd88049dcf0ecc7734e8f9d1e0202781c29d1cdd3c062b78dcc9dff02f477e48b1900a205645888149dfb0aa404b4e958632085a3c1c02701021e0c457877300820014739480781023a54082478781021e0c3c388af11561dcc403803f000e0f5a77dc32b07353be629783ca9def00cc15580969de706540298ef29deb0c847404ef3818a0c847594eef88aa009c1d98eee9de3009c777c3f507b13bae77580809ddb208c2444e799cf20202775c7870eea01023c6c78d01013ba6013812f02093b9e33384228ed7009c3b54ee58f060202739ce7304213b8e09a8e809db33b640404ee18de20bb276fc12f013e08c414b8e809dbb168c2454edb810a02443518e9d8d9a0bb2740c0271d3a214c3dd820f001e00147404e9d804e1de43ca8e9c9d1f3a3c10a4ed98f121fce44687f29daf1bc41744e8384f60b923b4c01501023a0c3b447c790a61f1a76ac031034e13dc090480d8fee2032769c6e505d93b4642987a08edb1db404047858f0a0202742c35501023a140b44de78102122c6f387829d9f076c1004ecd818a040a12ec35504b93b2e2ae84ab0ae6152a734c0331cd13b2615683968fcf22dc3f34ec785560892024c08501160122734c2ab1cd1211645b88449d8b3a5c3e1478b8f160202416c8b710593b0e10d83348fcb087c19a47718ee21f92760c14b009d3afe23780969d7b11ec2cb4ebb815601a23e0c0811d061f023dfc8af0f7d3ae62d7850e9d6f075430082169d6b22ac3db477591561dd2759c02901023a540854eb191821f92757c0bb0b72073a3bfc8b10efd39b673682d69b9b1c243a28dcd113d39ee3848e7b10c53a8e02a802b03aa3a8c12f87b51d2722c43e04e8f9d261eda3d9c02b1d451db63c188af0ef91d9e3d987bb0ece1db43b9880b1d1d3ab63c380808ed702043c187870ece1dac3b988071d1f3a3c0204eab81020f643c38ea99156201a753c7bb10a6202a752c4730b353a8e0ea82109d430ecc27383de9d3f031474847918052028411d813501021e0c3c387670ed61dcc3c88e9d807a000c0814e9b88d2025a74cce9501013a4674880809d2f22ac3c84e958f223a4e45587869d231e2470981029d1f001c1ec478f915e1e3a735c03d010239ac3b9479f911a1e7a73ece7d0f653a360c98102809700bc0254e8b915e1eca744c02f00911e6e458879a900722bc4014e8781023a163cd8e8391621e1273cce790f151e4e3c9888d0f713a06081803d1cff1e3c73ec8af0ee539ee460889e9cf3083c73bc76d0f7539d615b8338910322dc4404e738f7602043b6878a9ce30acc13a4e6f83aa083a736c0810faa39ae45787829cd3076c112404f805e013a733c033056e076c11348998db61dbe3b788989ccb11f422541e583ca079c38b4e63822e0ce2730c06508a1397e0b281788fb322dc3ec4e5d81d6396272dc72107a613a272cc2f90625393e3a285ab1c9e22d23fcce0900391dc63b887f89caf03ac72ac2fb0625394e2d38e51905a393e45b88589c9b070407681809c9712b42988e4981da134a723c2fb1c8b03bc1894e438a3a0f4c6ca48a191421c223d3c7a7105f22b441747ed909621843f64e419056210e46088429c7f02e41724e3d89d220ac41bc8c1106d38ee1b28367060e09ca3edc8ad0fb538e600d85d4838b01940e281829c6f07ac15a82729c6b1c9428f810109d938ce15982709c630ac413944a38852112a24cc4990112128a717c71b0a32129c26041df83be07741b44e2d86ca0da4715c1dd1c530acc1394e278a0613f40684e25805e02d412780489c4711c42194e21818e03ca70fce1f17b20fcc5ea4e1f9c362f6c1fb8bd29c3b022404981c89c3710241f88bd69c3300d41f1872f07c1385e01780b302a2012a70ac8091c2722343c9461787c6183630686170e2d3846047801c9c1f1a2c706c7190bce382e3a28867115a22e2704c1df03c21c5a703c03508e20f8a702c03508e20f82701c4730865380623d80969bff032c25c4dfd8e161c442864dfb969e1cac5924df9816637de01781570095213e457884e9beb031c07a41d18106022c0e641cb83a202140e54df38b6a37c623684a09bdf02440e64ded805e02d4127804c9bd700bc129804c9bd302e41754de7915e208a6f2c0e103e600726f1c2af0d911446238842c8a171444386850a9bc311ac2cac03507c516462ca80930b21377e23584a09bbb00bc05b804c9bb700bc23583e29bb300bc05b804a9baf1114234842c9bab11ac1f04dd3896a37460fb801c9b9f15243a288431b9b23044594dcb856a09d26e4c1e304e1219645b88649b8f0a0c6e2c7450f9e226c45d4dc38e2a1c3410f83389b831cdc2b084190a9d36fe3128db29b7b032c0c0495d86ee25726ddc4b1003936e63478db7859a1b7a6dac73905ee0e0c1b683589b67078c158822a9b63157439b8573095615226d7c51d08fe369a6d6c68d0ace10fa6d5c2cd0d1e0a0a6d4c481090a2bd26d3c3d30821) (ReplayFast.packedGroup 6 0x3f7e15983969fbb173400e4fdb90fe22a27ecc4af0aa53f062af8fc09faf0b341424fd5885210943624fd39d621e927e8c26b0cf93f3e13583629f9b207c4244fcb85f60d8a7e4c2f506bd3f1e0ee82729f8b1d5c1b2417b836e05ea7e1c5c10ce13f06254854e9f7f1cac3ad4fbd8056202c7548e771d5a002c108487590ea227a7ddc35507093ee63bf88049f6f0f647838040984f0a6c1538c269f6b068c05d8f0e9f6700a427388bd1c2a042a02ec0230052026c02e812b0efb1e3c3be405d82ee01727d8c021014208fc20380409f5f173c33d4fad80420fbc1ec8fab9e0e00fa7d4c4b30aa53b5e1288ed69f4f0c6c08147af80ba1ebc0de4f93816a3e4a7d2c11f024e13dc0b14fa3813a009421e80609f4310243284e7980a600ac15181951cf11f0e14e81d506aa0c843e14f9f8ba60072310c61b0c421c5a7cec2ad05d53e6e40683d69d0b015414f8e848f83015414f83550f813e6673e82109d9b0c847668793041d3e5e25684d09f2b223442385489f2709540264f919d8a09823e1c7c304c13b8605e8ee08f7f0a743df4f8f88ee0f9a7c6c031034a025a7c5ce8b1f053e263bd882909153e1e366869e9f0b172c2f84f8386323c0a78ec0311e393e062df85e49eff1d841764f7d8a8205b27bdc355032a05a27bcc3971eef0e647bac30106d138060d48e009ee71aac04b4f718ede227a793c1a500623c9a7b7c5f30b293db60de805f0f5f1dfc3d74f6b88f63d7a7b4c31504290c9e19783270e2d3d9e14b85f90da21a7a700c2bb1c013d9618e8e8d1ec71e4c10a4f618da61a827afc7591e913d7618e8e8c9eb70bd41ac4f59887a017a7abc50307c13d562d281bc9ea713d41f04f4d90c21e343b9880d1e993d4620580449e9f38241014f4d8082001c1eb4f4b89ce042a776c8611dd93d2615d86c89e8f03947a2c1ef00393d0e18a83949dbf1a042e585d3040d1efe0ea8e8b0f7e083c76f82609e83136c2f983e69e7f1d642cd4f3d9c12081a79dc77500813ce623c85949d431d641cb47c39d421f0a79bc3af07b13cd63fe87449e670aec798c479012d3cbe15d874f072d3c5e75a88249e1b1d6415d83989de7382c2f24ef18bde0f3a774c83d11453b9e055804c9dcb03140c587810efa3a5c3cc810302d23b7e18a834d072904ee09d803c9dbb00f473f8e8c9db70aec3a783989d6f22d442f85a69d47208445a4ea19d6a3c0a19dc12f1d190cce199870f06753a3e75383d88af306742bc4e7388ce3b6a3b6c0510ed9387e0158e729c3700ac7474617806a185a3b3c02d0ecd1ede01587b684bb015412e4dad88b23b726d5c0571dcd2576233858091830a8c77948bf805a3ada45ec45f1d4122ee31a8e1e8257063409548b9806a3c3245bc0351e2d22ce0c68ee8915f063476f48ad88ae3bc2455c29d1d4522862058e1a8083009c020403d804e00f2021c027008500fe013803e808b009c022466f8e6a19ba338c7350ce119b639a866c8cd71cd4335454d8e6e15322a4c7370a91178e38c85e28bcb1c642f2416980a605a2107c02b041d0186028806084bf015412f416b80a605aa0b6c05302d90f6e01683da87b300b41ec405d80a2017220fc057083d0f5e01683d687bf00b41ef43dd805a0f72109c02b0425085e0158216842300ac108421580560852085c029021504160148104820f00a4083410980520422081c0290205107602b841c8843015c210405f80a2017a44dc4831b590c3e38e830e898b1c6c26244c98e361322263c71b098d130e38d84c284c30154130442380ae108a1acc73906b1153e39b854e8a971cdc2a5435f8e720d7a1aec73906b90d6e39c835a89831c6c260489186f22572447c3771b55179e38c85e68bbf1c642ef45e18e321782446c8ad114121ce4568872907722b441d4811915a2042433c8ad10cd221e45b88b2903b22dc40e47cd916e1f32393c8ab0e4d21e6455887890c322bc7724015915e00523ffc8af110d1ff63ff87fc8fdf1ffc3f747e18ffe1f823e9c7ff0fa51eae3ff87aa90bf218442f484b90c2212a41ec861107920ce430883290432184410481390c2204a3d4c8610f51221644d888490eb226c43a481f9136207a434c89b10d11d96460876490ff230443f486f918221ba3fbc7f7112121f63fb887c90ab1fdc42a48418fee2102414c7f71051214e429888e90f7214c43d4851911a214241fc88d107d1f8e44687e28f6322343d84745917e1d1245ac8bd0e8922ce45a8744915322cc3a248a791761d12452c8b90e891c9e45487268e13229c38448a3914a1c2244fc8a30e111d9644f8708802b1d9400a4f0380563c0a746c0c500523a32796c0ab1d113b1e0198ec69d971cdc7654dd5806a37526efc0b71bbd37ce05d8df29b7f00cc6df422580660892115c033045508a60198228844f00cc113411f8062047a092c0310249049e0188126824700c40914121806204821f2c03507c90f8601a83e09e5702dc6f54db3806636ca794c75d0b313c9e15d8ebe9e4b070c3b147cf91361f3a76cc5cb0d013b360ca802b06423b321f1c01707c515e62bc810b0f2a1fd41c245798af23b641c24f238b721282790c5b303950f9e01a83e69da308c476845978b2e1664771c4b30ab11fd642987f49da3028477147bb9da21eea737c31d1d011ede151819506aa39bc1c287b71156)) (q (ReplayFast.packedGroup 6 0x459e1d783daa2cb02c4037516388ea0ad433b86c48ecf3edc3b347c983aa1f228b0c72b0966162c284515f8b16405a8aed15d22be1a343458af6a2bf45745a986911601457634186870d0a2be28adc72116bd456605e80b90b754536321914ca2af1ccc39883e4a2ab190c31e8b50a2a70fd46b851518e62172431448bb939618fc56841d983b222ea886c369051638b2450c1d917b622845ee41d9a21a07628a7cacd229b19244ed514b96360f0457f51498c6e190c56851478d16179c84b86daa28b1e4c084514384a20a2c2f7914183ba080a89fc4af0aa9397e2b18e5ea27b1c5c89dc5d1003944e61b4839aa26f184c79c4e3183c638c289ac2a30632386a899c13d013e00f27bfc0b91efe073a898c1a507311b0e0ed822a8d831b0404a86c29bcf0a6405486d71bcd44be28d851f162144b634885dea1ab180486a512b8abe12a42605129905a21642d64f6d80463db2816d02d0b59449e2d785410b25449626d88b2a247066c890c4e7020935c66b88401080e36326b8cd71081a35d202fc1770136017a7b6c1771ed9447e2f8871109ad447625684d6a2070fcc881511b864222ba88cc25b1b69445e3878512a22b0284118829710c2201c3b980030079444e1fb8403179544468888d73081e35d2888c405080e364a887c3ef07f60fe46c1510d87f20fd41fd8d9ca217075470f47b3853a1eca830c73320c14426166890ca20f2f5c1f58bd0a1cf1cb48735063a0c61812840c55f210107660ec840b081a364a0eccd8b081e36320ebc1d903ae1d92882c8091d52384c75680090209440e1f68bcca203170434285e0a1ff1c44385850ea1fb06dc46850fb8b7e177a318c2a31de918b6318870b0c5943e600683de981b303465f8175182930360bb8171181943de2568ffea1eb10a433d50f380ce1142825c193209543c634985e6a1df15942d44fb7802600147db50ed894e396a875c4a7098103ae0b0815f01d607427d6c3af1f592ece09c8bb2a1d3085c3c9810aa1cf00cc018838b06020cf2872c03300620be419c4ee98e423ba472d50e3894e396c2d3883710ad43863bb880907ea0f5c003803ea1bf04d40228e7f0211437614b8e1e9cdf04d473747678ece084286dc27921b30c041b250d7875e0fac1eb50d5854a084279dcf3b1049434e7088594a1a3186482950cf8d6a173c3144efb856e3bea866c1e50449432e2a2816ca19306741538384a18f064c062810aa18b00a40cd878a825b0664061812d1f4d4226041801c9157051409047c9853a085a169c0cf0a02049a167c19902150b1e02b866703aa0b1c70f821111561ef416787f70d3d0b1e163825f0f923a4c3fb878505a61a7a163c2c9058e422434f50c386920d1c4df50c188ea19cc21750bf914e221433550bd910a212285dc031012d42e602d837f213542de25690b58e661c5a859c3bf216317042ef50af822e1ccc856c4b30aa6381c28950ab834240aa854c68b0aca148c32183bf200912f638284bd0bc9429e214844ea14b208443550a3914e207c22150a18e661422751c5671d46226a84fc6990b8619aa84ec0670521426e0be87a7098d426629a9006a12f219c44b4f999f32010283ec68720f9425624086d8980716fc38c8dcc887710ec6048437180510ee21c843b195d424e2418eb6a12340b42d448a39146423e41984c08fbb21a43ee508d81a60612845c52f1fe94226429878aa10f17042f0508588321522841c525210312a4261507f8e72402a83ec5c104b61064338507b895e1562305c60b0e2d41e6453876f0db1226644c88a6a0ef229c83ac8690bbd41ce442866c9fb73f6c336505b8e720dc482d5071914e1dbc36e506f8e72416a836c68d11693f867f088a4a0d7402c260506990ca221c38085e0a0cf0ac40f18226a0cb0aac0ed8243044d418e37f870509d1418608b84ad20bf1434287905d88ee165282dc68904b622a47588358a0b307a40f58716a0af1c5c0f58368a0ab015414a878aa0a7076c1238226916311741d983df1162108a828c5b30b31127e05e849ea09f11841d9860107bd413630083dca09703144035049a02e10ca823c05708be2182822c2a3033a3ab209bc1370211410e2cf857e99e3410c2cf85a519e1410e6c085a319dd410605c81a1012d40fe05c81a3012d40f623c83e69a230aa41458bc983ba09c25e1cbc3179208d4688503b81663a225e1c23d045e08ec5e150398d16407a819c031206540de2e085e49f573eac1eb503597ee04dc5f05033806a142a818c0bb015a2fd2817c625045540b642f88b4a0570acc04b50298cfa388a813c0c3018a2f8a403c029100d40963988716a04711942fb83d89d33063474c810885df09641b142e785de021c173502180ce061a80fc5bf0bc1407625385170985406e4378862a03303ac18950178966155280ac7450fde0d72809c4af09a140464338882a01f229c3b786dea01b11241e5500b906622d2804c55d0b51401e25784d2a00b20b443285df0e0a1302801c4af09ad400603381849fff0f1c26b466f915221fc3374ffd8e66144a7fdc733066d135625684d49ff3229c44286709fef0f2c2f84ff5895a134a7f9c4290ab13fc63998117066d3fbe17d8fed84d60da27f5c5710aa93fa62e5867a9fcf10a42a947a98f5222d27f2c8590b4d3f8e39981170a6214327f0c82f0985) (q (ReplayFast.packedGroup 6 0x466c58d4e41a36a1c748bf826704c6388c12c84171c8226dc341866f1ff21a5c34c85bd233626ca720c41704b245fc8da871d0e6a036c7208683114a3fe48dcc7db23271c1c1874e4181b61d7c20b8b4d168246e48c9872b165e36c47208f52a3730e2c8dbc33f14ed46d68bf826704c6388c12c84171482295c8c586831ff219bc2de85c30d2e46ce527919b8e5218a4319875b0caa0e2c112517f94a645fc8c9870f06c9464e3ad918188ea10ca8bfc38b232528fe45088ab04b2105c51f8b63121229048bf45098a2a142251fc75f04ce098c7118259082e466c8d98a3f236a258c8c051b5a36a0dd438e910f135d46d638e837d221e036c39a8b570d0622947fc882f0e0a130c7a985150a4a2c9c2858947022e46528d9d1930716436a8cdc417233546c63d4817ca35f16fc31b868b20ed46b6242902ca3570e2419b517f92da45fa8d4c28b04ad467e1518e6e914322848cf51a7803a0c248b9c4b50e2d228623a848f051645ca0ecc1d9114145ce8b991a5851e11428d1cb4316be2b6459883d30ae636428d0c4b502363ff28b9d173079d299e19f8a66a33f22ac2195117a33e098c04b90ab033e445c1b2519f892a11428cec33f14d5466e5208a53122225aa776c0a91dd946661a289dea32f210c42b491186f2461a482c75d16c522ae48288ab12213f261b78fc88033006404682789157019c1339001202e060c2aa80cb11561c3438a801d00660ce48c8c8d9231f0cfc46e4f359e6a0eb2844c06704c6099c80090170306155406588ab0e1a1c5484483650eba42ac0d08033231d460638e9180a31b0f4c3024911922215528c4c8830ce124162aa8905122312dc0ee8910a2d71a0c8b55187a21e292a8b8c3bf1c5d44a61f08632a1c3145c06d81b722523d4a488c279011a0072482c555096e1c54388870d04ce0d948c69189120924261ba871d230d24161338263084a09648c8917121c20dd48c891710e3a105c484801d006600d431989110d063fe42e189049213242400e5171a2e20e2c3a7919301f2007401980350c66074447c890d11a243f448080db0d3231628cac33f14e1464e19f8a74a3231d7421290891f1a0074019808b231f0ce41cc518d8aaa099c25b88d90039462e1bc896aa3131d7c489801ca30f443c5ac496d86f225b28c2c9b701b62c7a520c71b147128fe1ba918492cb28fc4b28a41148e1c642e083791ff146165a2871d221d3a660148e989ff31cd47fc5183836e40b28c0d10f162d45fe8878a4ca2fb40442f0517b8d062d5a8bcc523159945de2918ad2a2eb0dd488743a9875216b24b0c37912c145ce2f786f4a2e323cc00e496386ea0de44b1516f946a28dc8b6c719221d2946321904c92d30de44b44a2b92d2294451581b7090a2dfc8164179836e05e28b5c485201d454e0f182b104f1315606d81b718a9444629185171571443e39a86850b823fe2881cb610d162d52870c2b50d8d42e628b8a3a8cdf1cd43374a4992d60dcc5124a47a172291c3418a48a1731a2c3428a50a13715b485c47af8ada426a04dc09b0f5d3e960d38fa49d0b065474247c1832a1f027b6c09b1ed9437e05190e09cdf08d4737504580564112821c4592085418629890609f67066c7d94fbb853e3eea766c2a31d993b4614b8ed0a19711f48a94e5f86e6397a859c3fb2205427e8879110a107157c8415051832e432a826c68521653d66232904c813b02747ac5041855a410281cc1a320a13b5e05e8ed69f4f06647d3425d853e09726d6c0a71b5936ae22e8daa92bb06744ae48bf854222fa45ec02d11793b3e1228ecea06f055c81d405f8046017a455c19f115540be34290369df7069477d501d8d06427a7dbc63720713d7e15c902e9e1b06a47864f538aca4072095c029025522e605a88b89c6f19d471b4dc985623722778c14d1c393a0630087669b8b1c142a74d3d8aaa34ee38a83689a7311dc7a94d378906169a696c71d0e720dbc45342859b8a0a12687c30106691e1e3c38001001a3eaa648c0c71fea0f3a114c1db0451231611a81351189317e34585de978b3edc10948e18e2618ba09dc08f02762382467c12f0c6123260508766827700cc687802f178a023c09d823511a504ee01980311922343c01a8d2f005e2f141fc83fb07de04d469b8d39066604ec30083d31a7a3a04464873306721c547fe8759119d04ee69d8031192200cc687802f178a34b400f8c5f099e3bc200fc31d026a08d4061801f0276040c03d8073042a39f401e413b803e08d43ca8e131cee1ddc10a807502753a060178bc5006a34bc1fd8d3b07f234dc1f78d2d1d0214d47784e81806a34bc0198d0f0c0234f42f98031192200bc5e283f907f60fbc6968d371a7634e4740853111e93a060198031066600d41e786591e923d7c29b872d22d2144a69cc31d11b9334e2988ef091c300cc68780311922238446dc31d11b523860188c91005e2f144708135118d23864708315006a34bc0198d0f006232440178bc5025245ac199916d02a6334c04f818d21be3a0427382a51a7234f43ac88eea2db04a401a8d2f0066343c0188c91005e2f140458c5f02b2030c00f80430ee61e3c7458103020e448c03d84db1a72085482886010eb234f28b5c0331a1e00bc11a8bc491c300d469780330062324469b84e111c21ccc28791698e2a0ce2734c2431cd1) (ReplayFast.packedGroup 6 0x40ba8fdc3b701a6135a8fcca430ad225aa587cb0f131e159c4d44b0f8ade15a457a4ae38e6244f24c9cb0f0ac22b8a16dc75d05b526464c8855d0ac6264a4c8cb0b0ad2264216dc2db16410dae180836aa3ef0254049801d07320c241b142db8eba0b6a847c693110d413671d90b09ff30efc8268e3ba11e21aa69ec4a91673129c591495586f20ddc4aa498b8ada262a2edc5db1b990b6e16d8b6295df1a441e0906a9337148c1df84c09317157c2b2899a85b71d8416d49098abe15ac57742db9316242416d84331c4611d4218848f1a7a024c04a871b082e2ce452c8a1b16be0dd434485c31ff2096471d42db92121cd44c58b3914b20b6c5838ad916862d3c34383bb0a460dd48e4c4a920d50b6e16d898b03ea4722589c21f162547d61df8ad89ef30dec648490993162422186c30d1b99242620b8a591672242412c833f1eea29e271dcf791c7547ce1a289d695cf157c2b5856515cd2ce62af8565167147c605680689eef3ddc1b351b5a36a21aa8f7c47d205947b60dc902c9317262c2aa87151c5947ae18091e98e620ce2835c71b20d5479e02c8288a3cb12cc8ecc733022e1432844c2e305ba025a70ece311a1d34f6329862d0dea45447344a678d0a299a589c7311a1d2bde57b86930d2227fa57bca0d0d2a2bda533c6890d0e27f24c5c75d1a7a299c2128e1d2112262c589856913292c4e4c587611625262e5338e1d084a15942b6908923b126264c591e51312159c4c951e58ad215bc56e498b8ad615942b6898aa3c7478c4ca856f15c1478e2b5856d131d478651b8a388fbb1f7418751df867e29ba8ecc761135128d651a8a429c3b387453351cf90d240ba8dac833099146962918ad0a3370cfc53150a19ffa428408b853ea3170d144e65175896e1552898c469085d402e80584c8a22f2d1428b8b26a21f11c42174a678aaa34f425b82671c2210ba52ac75d16410b6e16d91cb0eba07ec4504a37867e29a251ac34513b125b619f896e92c70cfc536466f937e0d0450e42db85b638748cd42db8cde0d9c1b48301088e3b6c3ae839905b61bd431a896d12c628d438e8b1d1922299a51aca41146a324451b496d92da2d8c1ba871b19222d624b6ca550e3629344b68c90a17f0d144a94e1d8cde34f2223c4470de60a42648c7350b821a14523ce0b0bc128ae39a85c10d0a42fa4b4c44508d21344257843292cf1cac38b493b88d21282338c1b7036224ea0e4d13f238a099c0e4806712ca19c48e149659b76134c073801c9223019c13391c51b76388c488867121e611a488b81828ce3133c0c241c9a27e19c40e449058fc20c3a338c3c7086611a48d241c984b2105c0e491b50392099c89f91c51b7609643388763238a36ec20b801d06120d943a587170b7a259a0e4c1c90ebe2d8a0e4c905227e07244b48a5316961c7428a8a2a839324145238267227e47146dd8259082e1344269844508660074044809301c607248ec8964948f099c89f91c51b76098c7118259082e244428a85310a5e00743388309086611a470e91310e561c5c2de896512cf259c38e91750d060dd47fc4967948e474c8c58ff892cb235c4b24961886611a4228491189a2142c648801c8ce344fc13182670eba09644828671226247148e7830908660d9404983990a7a220e0718f1a8ce34714711841709a2134c1db84450866007404480e30096244438c8685221e19c44418867216218d40ec837512c1244648491d31222259a898d1c51c4614c48ef80f32261477e7118309234210cc1b28093073144c600e830901a246848988364a3b32b4c5a5851d165946d63af91b523b147761ba918a945726d459f8ad322062d840db8737235925964b48a4723a628ac4b2496986ea25a28edc089086547668b68b58a3af190c5694a1f86ea0db450f51d59106219c85851d38e32292a8e7c2670039471e3f6835ea337024c2194fe5908a3f928c3c34513c122ae3af8a588cdf22ac337919a91430d144f1466f914222ac3374fc386ea229a337c66f04ce47147e1875f230e46ce1a38950a2eb1c748ba8b56a30f070c81080df00393f0e1338067238d235e1a3894c897b132425e84c08ce31a147e1466f94b2099c8e7866f0e82098c033825923021d7c33888d7230d19c620b8a53147a388c8e986710b7a170c8d951d38952019c441882f030a034c26383b72385474623e90f2a39f19bc3a08259082e294c51e8a390952019c52585c10ce2220c417818501a6131c1df8a2ca39b06fc04b51cb8eba2962337c66f14b147260338761238f461c8e2c08f0865470e879916f88d210ca337d16f04ce098c7118259082e29048c08a530eba19ba8e0c38b2381461e219801d0112024c0c2818301be073a337ca570d0619bc7fc86990b7a46ca8b7c259082e45bc20b82590e36461c5294a4986ea29228e0c72d0eb546fe26391bd906621aa6e2cdc50df21bec33890bd0a9d37164548ff910863712450c8ab1142466a8ddc7290c65466e0ee82791c8302542194a3f8e620cd2450c8ab114228fc720919b236b0dd44b6519b914222ac51f8e411642466c45088ab147e390438e8259082e2d945b187350d0622947fc89b90fb61c1c06d830ea33722844558a3f1c8229628bfc635076e17c2720d1b506ea46d438e917f04ce098c7118259082e390458f86830cde3fe434b86990b7a)))) (q (q (ReplayFast.packedGroup 6 0x61297dc8bb15ad4be6066850ea5ef07543e052f188fe4bc297acb8d201d4bce018808b072e0cca978c3bb0a4635ea4c9ca5705a226fa484c90913254bbe1bd8e0ca5cb0efc56b52e396ca190c56c4527a5ca4b8c293851b15714bb658f894f0a362cba975c3bf25214ba6254855f24ed4b9e397862aa5cb2c2449a852115694b8e4988519126d4b8607681c303014b7e49c856112654b768618926a333466452951b3a366296295ed2bd14ad19ae2e0866aa5b7012c12b52d98c722d7296bc7310c554b0e1e092c29ef317047bc52d58d32463280bc583202d4b4e1a38a38a4ef49dc45452d1a51e0a22967c3bf0c864132966c0890b354b2e2c28556a5934b242af856115c14b26586856b15d94b1e73d8fb6a58b0e3c1b252c3877e2aa295fc3c1257d4b064348fb6a57f0efc5504f138e4a3c4a85ec4a909562c2213ec6370d3209f2249c493091a025a6e0d0bd1b814af63218a2ca5772d343218ac8a5731c4490c52b7868e24fa95ac72f2279490641584c2a4370edc90d522fa45e4902223c44714794ace52c833f14f14ac63998e62a55f1a4c3428a16a55b477c52152ab8eba295a954d1b714ad4a4e8f38186a337466c518496392c628f2648c7cf111d09f63498719192209f48438894a3ab475494952a781521b4c14d8e6ca54b47dc848508790ca421a951ca69068624d2950c3c1077e2a9a7e6cfcd087d473e38c91cf114d4a7e23e844ca53b0bcc392888c9027204c435529b90ce216a94cc57309d127ae1ba89eaa52f0efc835517d890640b213ec5c10db609f48be9292941b283434186890d0a283a94ac3b70bc949e616683ad24f2223a949c5c10cd9415e82b8e28a5231cd470590b0a51f1f4c436528d890a47b2945d0970dbd41ce45385c120e54a260e080bea50f170c3918699041a181a798c0351e614a1631c901e93cf0dd44f34f798e4a373257bc7191ef1299e5338af6a5071c646485281890210fa93fc72509d949f62948ab4a4f7024c24d449f893e02f404a82eaa4f30e0412c8fca9ccb105c7325071859a0ddc8384fe58aba3f942a45245a4f2491244cc2cd113149e617d8e2ca4ef210c2a54e53877611fc2918e53225538d625585731c6949d61dd906aa4e70b3436d5271876e41aa937c607112721bc449526d8e6a2d8a935c55924d311cc217526789664862573c735110d005600a880107892b6e5738adaa4cb12a420c8523077611fc260843f24c7207c4185261867e2982585c181030a02b40364add89fe1c5a56dcadd0ace157456d4add95ba158458550258b92409254fca9f0ace2ab292fc37506ee27a292ed24d0a4a149c564525b85920a0a92cca6f0a46298292bc5650abe2cda92aca2d1486148c51c5253945a0d1c498466f8cde489619f9224a49b24fc4988523126949261a28922a48f11cc2cc5245a49223649265111a48e4444922512fa48e444449a912f1611491e9238b10a4a31574586524f87c218b2924d249231e49369188e2ca49711340328096a4930c047164e6181763982923cac90a322c92922cb090a3a2ad2513c483090a289a1d4c3a90dbd490e2e186990cd9490649383431439279e1bb89e6a47f479c228521589a2485426b523d8c7a293a91dc2fb01e20c4a4f5c37713d526ee1bb89baa47348ac1b281a1030148de9188364a46b12b44b352338112164a918c30706120072917c33f068e24a2916c4851b7148ae0c08185015a073a726c0ed030a39340365229859a285a913c7370e6a2cfa912c345138125864b0844ea127159c84952238ae63f946d849ff93fe1a1c344868314013a7e0148e9ea3db14a48f64b0196021a243418a18a443488434386891405488650b86951605487e398821f0b921954315521d8a2a13623f2c7310fc9486e25284d0a43318bc315921388f20f82905ce09040147f602c908ca3ef06b40c051c986020e2c1b251c584b23f1e180838b06c53f0e39b91c89c3b0c041c5872d1c392d4e241805b08812c065b0868f142d285687890971b7127fe4ff8b010d2a28524ffc68d0d1e27fa423c4e91076211a506cb530d1e1a2c5064b5396a61a4c50a4e41836e16a24cec5690aba2672218c0ed09b105e62b4817883931d745b18761241607242184447868e24e216dc2db0ac2157457a42db966e159c57641c98eba29643ae82db2416471471181c91c82111c6dd843304ce0224247909d21e60b8437784cb009a076456c444783923904905871d0e6a47dc342844721e60edc8b7902f10d23f0a223c2db1f8e375c2238968a3ef0b6c7e38b589c83482c7204e1d9c3a0d8a720ce41060e484a8b7cb430aba2d3a7bbc7311eeb174438b4911967615745a241c985b6482c90b89111eea07247bb4f75a42e0dd438e87350d0a229443391fd22dd2446905921705b624440e48f75232a3dd48e281f523ee10ca90bd20f166e158c4d4520f8aba15a44d0491185b6482c9078b58888f135c22380ed122214f2714c3691c520d9290ac0ed0a7939068e28e41242610cc18091f6a42739041b451c381da447a7e3c3c7238539067208fc6a4230c0485b4f77886602540498f76a41f0f1c8b7d16f08a210cc0448068a41b1f6c433830f23f617928ffc4af23fd482e89f82daa413016c0bd52078b92194c2f85205867e27b2901c75d16b148063978716a3ff0f3426851fd876e) (ReplayFast.packedGroup 6 0x35f29cec56d09914e6e019803127331c4c3858338a72f1ce417a8764a72b139c7d553918d523fa29c4c2b520b2436a9c2c62524f94e0672c820482f30de40bc50df88ae437a7ddc1951f753b4618e8ed09323019c227466b8d0a19aa4c5c98b132125561ba8954a1631a1485851d38e3a474a2a3c7370a8d15e601485789ce70a9c7394e9180523a42882c02922093a9e300904f1d4e0852747c6011d1e43529bfc401004200fa9acc7b90eee00f400282109f5704bc86f83f51c2622cc00880031f55412e029904a89231244353842ea11f1c6484750698e3241a29aac1b10f4d4c9e43285e6a63b02ec75f53138a6a134a925c377059a0eb23d3c5630952036426187a71cbd470e157903ea34706dc2b485a8a0bf417c5b0868d1605417e341868716093ff633e8dc90c6507667fe81fd1ffa07ec3b081d887db427c5e783ed17b940e608d90fe9213046c82f41d983b246ca477d315263d07664848ffd0cb207641e391c283b3076481c8ffd121219640f888ef0be21c4438991a3262600728d1cffd0cb223bc2f887130e22481c0f8801d01be492c06881110a6e0f948d1531381be45d40688559022204342128598a497037c389871126fe44424f5c10f067123be7fe81f1076e23bc925911113d64c9c50d524b803a037c25a811101a24c54959500d8e1a1c3c06848ef92123ff432c85cb11de385e1e385f091df3ff448481d90cb207c42e585f1263a4034222842711de40e400e9313012e4734171938891df0b7435686f483b324247fe8659248a172c2f883c711de494c29f922f1c2e00bc019803504ae1bcc0ec4e17860219642e585f1078e07c491b801d070e0e2498f923901560f9470b8fe90d561b9c9254e17a01a11140c18e1703b123be92289091ffa19642e585f1078e07c49aa802f006600d48c8825726fa1bcc29b81d911dd4d5691b9231003a037c1b481850302019422490ab0d563fa2979d231003a037c25a937e92133ff40fd8761121149262e480ab8e62087c90c406d815601b281cd2f3232124267fe89092072491492492f303e200740738b0aa4932424726922ea0733ff4484865903e2172c2f89249095e40e49aa931d25e6259400e842b26ca4c5426791750b3204640685355895e156489f933d242210ac9c2503992123ff492481f1232248bc4b2933d003a03b4725931d22ea10ac81c859902fe021403652498cb207c49ac933d005e00cc0478257085a1ba47f44ce7a492351c1d58ce692131d844844f5b84b63d6a484cffd03e24e44922890925e64e049c88adb26a94e4e0e0818292133ff49c881f123224c1c9c08908a7233ff432c938c9f87157c7e1538f82260e5a311c6230e2d4c3e0aa825692132424987538d8b963fda551c1a9072d2a7e54f85650ad62a8a9c5c7310c5d4cf6918933ca713011c05f5387a7060a4299bc7311b764cda99ecdbb267a00729c2c08b0b314e0e35386b104f14e0685e801ca6ff0444068537d86024ac27fec8a11ffa278c72e937b869225428c5d18b14614de68f98a3ca6ef076c958537584b60a0a4f2c36d13c94dce1e98b30a6e30f1c2284da79022369a911c55d24452a3e39b8739151d4d76353867ca6b34c749ac842d03ba4d728b9c72f22e54dbe1a089eca6db4db4588856715c14db62b2856b15e94dae34a847f0ace40b29b4c1a906c94d9e0728184a6cb4c5485a53638aca16b2933c70d24cd42d625990b4a49f4b9c9275361812a4d8299dc2a9055e19f2987d30f267549ee042927aa677286c5838b2126762d0a9b0c08905c90276012809ca6bf077413b535596424d545a7535d812a09c29adc105001221829acc5cb0cfa1a04355842ca61f4c3c583535787762b229aacb6315b22c1c9328b42a6a70dbc7ad5351856609e2992d32513d1097e333825ea69f1c54189534d86720cd40d28120a6974c7c6e852cd810a4b32520c71d14814d2608b92b11ff64d1e15b8226a68b491c2ac534385761b2a698c3d31a614c8e9918a1aa683139c825531d8b963fa434081dd26394cfe2b2905a97ab0be485a43ed87da2f52935c4b501a142f625b926b0aa92ce685e8b391619468e2c891a2a67b259407380d10302053491c533b86ee1a547e141ab871206fc08981aaa643374498c9320a6731cc499bd3150e2d4cd698c8716a6671a541445331868a272a336c87f0cd94cbe1a289d2a64f2c845a78565264d4cb619c932b819e1c5a994c087010a0e5a993d26d16622d8c253868920d54c96512825b14a54c8e5b1825b15394c860728312a63f1ccc8b9531d8d021ab4138531b81ca007298cc2fd05fe007298ac30326294bce019808d25e54c5e4fc8a0b0a4628120adc10f02b54c56182801ca4fb0ae411342c7854a0b1a88ac02b222949762b3847f0b59493692e924d24fa2c42932c68724c922864508a58a627037c0df817ea6231ccc25a83050e2d468e8d18b4ea61f2b641dd8b20a61b019c226530b822e0cca984c71506694c1e92a833f260b4964534530395b22c842918b4ea603070c2dd52dd951a36d45365249873e0e846704787805a1e1a861d2dd21864922494c92906820d0c491492992520d244e04ffd93c60d0453c4bc393a20d1451c411d823a3ff25dfcbc3048208f411b8bbe819303240658716a5ff022404981cea39b07048e652fd83420e5a0a9c18302a6)) (q (ReplayFast.packedGroup 6 0x408c0038040a8af17dca2ac8530d45514e14d80a9045a0fd4740824717cd17a60d285e9024a13dc5fb83f107f22fd46ec8bb08bd317a45d8814f02962fdc5f283f728a32fec7c9cf93289f0eac5f545e9834a00dc1fc83ef07ea0fec5fb8bef17ea2fec0a684f708da16bc7d285990b26033406787570e2e17a41e684450ab151361d58be4a8970a9c22d83e10b2a136c28184fb0be62fe45fb819d0d46410c428888a9bb72ff46ea8ddb09b6140c27d85f317f22fdc233944b17da0a9c0ce86a3111621442bf859d0b422f947fa814b2499512e7958bfd034a02dc235803120562fa41508dd50a062fe42338ddb0be62fec04b82b7055a2f9c9278beb03aa173c11982110f7a1fdc34f866720922fcaa24c6cf0da22fd45f582ad116d511e3af91b28c23116c051823b0da63e24022460b8c22182aa22c063030d2a2e39a8a8aa88703d472c4bbb92660d1c5184bb397662eec09a8c889767050c5d94ec584ba3b1486354418a0e1c5a79dd3151ff52a2e39b8739151510de0518f3b086d50fe8a58b50a87b06342708108a77b030c7484437886e4ef2086c10d01a1460e1bc9182a7671a9c9d9543b900e441400883d6a8731c4c33a9138a86f12ac274497186f20db44b8543587ea0fa45e854339fee0f22900c4ad240150c63898368a85f0bd46e6542d914e1f3c144506f86da0bdc1c1906ea2fb159c8be4f3586da3cd2515c71914551f2e38787130c5119b69ba825b0cda1f2a9fec21f04ad35c67588db4989b18d41fd8d70981b303462651838ad2460a470c70f11c14a5626783ce8c5f087c317871306693c1645e8f0520a13dd639485cf27f92cd62528705252a135a544c5c90c5218cc32a93c8934f1ca47ba4975932a15944d4497392ea2a242b4897292eb158c2ae8974884b10942c28552933b26744d38563166950ae1bf8569110d50a63198e050cf542968528a38a84f18cc32d50a5878228c2221c691088642942f354258d2e3f42a11c5711c9d39ee73d85dea8431dcc01e541f9e0e010a400c8031001507634590778b7e41daa0dc0db130d4a463429290a8332c5c8bc8b44a82f190c55a42dd85ba086c12b54158d22428a1afc2f504b60d7a973c66125cd504e2e7867ca82309ac1378202a81f173c359867ca81b120480750cd8c6643341928716a51f096c880928f111d502e27a8e04a19b0adc866540987260482a03c0c90039501619a8339034a4cb485b8120a8070e2c589540187020d629bac37126e94ffe82c827284cf099c1b453fd8d6618a29fdc3c709a123be477801ca38711ec8e1528b8d1608ec94585e6a7f310a42ab53f78e521acc31553f5a62a2b8a96ac63d25a9220e257830111054fce256850f8e66045c28753f18a6a13627f1c4ad1fc538f687584a71c7942162559084a7df045c0af535d8b9e4d729f6c6e522c54fae3538faea7d30c649f153e7856a4c729f2cb2b1292146c58d53e385460852984c70d26114f8612281db06560adc1124e8188ca3a029efc46b07cd4f761de912ca7b71c6c2b68886989b2fc46288173189922ee45d89cb13b6190c4f048bb91762b5c9ecc64716ad22ee32488baa7af08fc0224bb7826204f40a08bb6a7ab08c49ac53d3a0b209c29e8d0591c6527d6347868b13e90d6e17b835aa79f116c2328c3ca79b17b410353cb8c022b3a3e1cbed17c22f8c5f387c317d1345618e8d14934b17c4102491b934a06e448d4f55814e3d529e4c1e3056208929e3c2ab05d94f16915819f03014f0e05981cea78311c41f349ab9f7a0f644a0c00d0026387a48fc91f135606c44a0491f837206dc48f53bf88ce1a92091c0c7024540262b99008a77b115424453bb8ad242429dcc21d012d4dde98c801d01c20c4a9a4c2f926ee4d229dbc0f11cb14ed6239842c90eb21d430253b38b9e18aa9d8cdbb09a14eb61b988869f5317043d2c8690bc105ee17b856906e605ec1c187a51d620d6a3f6c58b1f51152e3f6854aa0e71c6483953a58e7206cc1b9902ca4c715ac28b889b24c643aa464c29711914e6e539833f149d463e136826324893c2e0548f0a9dd7009c77550fd8c321652873c2011caa38ca7a5c2451e1f076c1124905816e00bc0d48f0e91f3388c81485cf07cd23de22e83b307ad09d613a827103d619ea478c19302091df60cd8f4a80bf017c3be812a82c3172c33e413b8906393a00cc91311b223d4482871d275a463c47c808f010600cc018833f068a0dd446e88d321ce0ce446f87150e72058428a88eb11ee241c00c90fd0eba128448684850d0640b409d85690ace096c46888f111aa46a60769000a1fb00c401781ad274a43f247bc03300620ce438a88f911ee1d7448648f791d6439c46f939b006600c4199803511ee18d431e938b120123de4758485070246a43f5884926a6096433e86810eb2105c6d8855511ed46a63668035006600bc3b78db911aa4ec434b91bb0cfa46a40fd865aa7631b6434581fb11f94ebe354867c920b23649d6918f11f200cc018802f0a6e057c069919106720bc447a837511e63d4c482883483a320b44074161806200bc0b08e4903a14eb646c834711994eae0508040a753173c7e84ea38d1a3a8a7e2c70f0e1a3f142aa518f91b2244c396918ea74f105c33d53a581da056269bc5671a6d4e8e0b28ecaa7430bd41b7835a9a2b0c6c68a539f87de) (q (ReplayFast.packedGroup 6 0x2fcc02b90471daa0a5ca288bec8aff2fe4427859d038e2f940c8857e8f5f1ffc4278223011214ac1f783f507f62fbc5fa8bfb017a375c22284990dc62fac2a0842f0d9a2ff4331895d05362fb434f832b0c022f9a295c1170446200c2958be50f5e20fe5fa80bd289d1ebe2d18ab68a5704a40d69031038202e40e3814d07ea2fac5fb859f09ba265c86f90d707ae20fc1d283b50f5e14aa76ac18f0532218211dcbeb047602640439133000a3ec42f790dd17ce076c1239381044939f61fd824107b23c1c0224223822600c4094831508a652045d8947117ee51f41118bf108ca51ec5fe8be70572025a111c11708a60f9c0188117290251c40b1948517ea2fdc5d88077022604a418a8e7d17fa11842338bf317f23b547da822317cd39f62f993e70c4a184c5f48be717f61f2411a840f1cf9521603b807d08ae115422c845b17e22fcc5fc8bfd2782470ca2c8beaa8e3114c08b947117ea115ca41c3e117e151c6229811702260f845f8846308ca2fe45fe85af0e9a166276ac117290a2fe4a38847d021e044c094831529062fb4a3c80311daa40c4a3d8bf6a90b118ca384eff852e0a745f58eff17d1520e08b81130062114c231846517f22ff43ac8e010b3216bca3e5481822e052ca408bf528f22fb46ea8bf108ca210415d8bfca903045ca40547d822e51f40b180b717ea520622b845517e251fe7028bf2a8fb01dc03e90310172115c22a845908b62fac5f88bf317f22ff4a2c93c0a8f701dc03f845307f211945fe8097056a0abc5f48beb03aa08c41078e7d9cfa0112a3cc3a117c93b560a68ed4a8ef00cca3ac1db003951461958be6a17722c45f283f328a138960a78bf69bcf049c5f04dd9a89e2f92482c1db048a089a420c463120a2fe2325c0a3008114b614c8bec87ab04e45fb81571c4904e605988b1005e115c016864b001a004c1d98bf328ea376423a90bb0bf60f545f382b91e3a025c5f08189034606845fc8bed0b3e379c5f594770f2e04e4420852ca17702cc458802f08ae0f7427084dd17c22fe40cf8ec12176470c700822d17c60ae45f58bed032a2f9c05490dca8eb145431a88b108ae0f445fe864d0bee2faca3a83dd09b613845f0819f02963b040908249019e134c31693e4a8eb19345f586cf0bee192c00880b31012202c709887b1f4208b411b8e891d822f9c0948be11cd2138418a81068c9722c4a3a8bfd0c9a17dc81186cf17d6202c43d8fa1045a08dc3258be70bae39a40ed9380a8eb02cc45884571bb20f641eb85fb09c213745f38be117f20ae40cf847b2175376605988b1005e115c404880b1d52384c73b882528ea51dc5f58dd9270551de059802f055e470c8208f1d17f22fb45f0902706361df2a3acea9104a202441f88b108ae11ec5fc84dd0b3e4e0c5f5852d025238929c1c0a90dae122a6ecc59f17f2068c04b8293056a0ae45f48be703aa17ec119821091630fd41f88bb11bf22fda40bc24100851a6e2fb83b30cce36ac458881709ce13747548be117ee408c1fd8bb1029e3762172c113066d078e9e482a90656078c1728be083c71e5442993c920ce17cc0f182b1010a0e240d482ed22a62fe436693830cc62ff4233869aa8e338145f842e5862a0bb4172826b28e206845f18be528e704c474654718eba3f7aa37c02b0f1a387c40d80130845442e02a910a9207085470d8e8b000250823ead46d054a1804232869704160f4479580b717f618b448187d507ee012c5fb8df9029e2f945f080a5031a0c7470d47d59e562fec36882a508ca18043ea946d846608c45fd8bb128d23cac5fa47d58faa51ae30084651d523ad41ec801321a951a63268bfb28ce2ec46f580b32899519e05482a5046251961fa8e80a263111489852a7805e02dc700490588ae24145fa4f0b888a2fba3ebc5f904661ecc3de87f70d3a198c3338bf31e16388a16bc6d10bf208cc14b802b03a6002c009800503aa2fa4159827304f60b5c5f187d71d521dd4811804117e22ec49538bf908ce065c71952a7806a0acc23b81a9120a40ac5fa80b308b64a9c0c58be48d3b1b442fc82970d39518e36885f9046638cca2fc05317c538ce14b802b1c3e1e2c73681d303aa214c13d8be90d3e38cc33183611c513c2e119818900fa3c2c23e8ddb20622f947d8c18b17c5376e23880350da217e434b8233052e40ac5f487b30f721ef47458e130fee1dcc34f8663221e11145f78fb1176237540258ddb1c32136c259812917c21fe418e80c1020d3c2e36885f900fa062414b8bf50c9a2fc401a847128c22fb4a2f902b17d21ecc3de88290fee3c2c34f84350cc610baa30c19517c5209e4298826a8bf1a5c15f86350dea1b441058be303162f94059825713c151763fb86a29f3300040058f98a8b317cc0d18477006a18943098be717f60a5c11994571f6a025c5fa80b317621034a2d945917e5516e02b84550f05516623b81a3006a515c04b80b3176218945f38e050a063b467688be0a8af0aec77ac39f17d921e65f090351de9193611e85f707e60a6c36984570c9a0f64a2a880a8c9b1b4c14d85f708ae19343eac8890d45193600980070da60a6c05487d505ae09ec2fb83f30eea3ad443c8041042219345d88be70bae514e1228f188fab17dc14d86d308ae1f543ff86a28ef32fac14d86d308ae08b405483f528a62feca2b880b0ef2) (ReplayFast.packedGroup 6 0x2fb40d18bf917c6004404881db044e089449085f3062a2ff47468467054e1e5478e8853014239ca174cbb1002204bc1748bfd03b62482174cbb1025e027c0c490ab20760ba400080031d220a6c150821317d638fc5f442e9a386004404f903b03c73b745f1411997ee137ca2740398f2e20341ee4011845a021400881291d12470c5d84011845a02140268091270a2fec829938517f62ec40138189010a02442f986150c322ff45f8846500222f840d2819f17da2f8c5f282a700a6027c3c2878b1d26214c35186cd007208949e481d317d2097413d82c905d22faa01cc08b0442046400e4011a70a2fec30a8bfd0c322fc42328bb11e1e513c5f884e717fa17cc0c48093010a0c5408487971c26203486f88bd1bf20f7c5fa8bf300720fbc00680111d222fbc153829b054211145f68beb17d2078c217538584822ec2490c091044e18545fd938517e20214a108e8917620fec49054879c2a0422a10c091044a044c5f0942109ce513e5fc81a90346084c5f25421812208940898be117f60c5411385f3031204243cb8e13101a1ddc05a8bb107f6010c00383da816b02cc05a8dd88283067c0a08be4a83f2144404524f97ee40d409f819f17c9470e09e8be5033e44f609a8be0a1571194233846117e22fe4a058bf29ce739cc5f54df989ce0f7209cc13903422f946fc812f1d8b0b5c5d8413997da04e47624f339e662f92762cbb1026a2ec45f682a704262f940d18be317f2119c1218f1d01422faa6fcc2d703522fe42338be300a6024c5d8809f1d8a4d046fc8bf0a0770c54787c0911e1d40de18d8bec86770cec5f14fa187462fb27c9c28b05d13d9e98f83e09e670e8c5f54f1d818a014c0c4831b1d213b1615082a705362fa45f68beb1c7f39a41c48d109bf3412c6fbc4db07c1376e01382a50bf2387c430800528411f5e01a809720560a4c15b82ad17d22f9c5f5805503aa3ccc10880a121ba1ef43eb87f7080e10347b38bef17ea199c5f98ddb1bad36b62fb83fb283e0f724cbc5f30d8521de1958be1026a39f23ffc29505422fac5fe80bd08de3bda3c4c3fb047217ec5e240b5816a0924026469d97ca0cac109465181723c72326c32b1de90fde01983290e2e033c6dd84b8849b09241268beb0c9a2fea1eac0b328990b5e124944e846f02cc7c98be482970c6c5f0413984925222059d48f015302cc0548df717ed02a60548be7290e2fec3c4814b17c20c7416b8bf5027210245f8847924263b145f58a61046e4c2a16bd48717f61e245f3814b17c20c7416b8bf10bf60fdc2708ad114c22ae447092b085af02a43c4814b17c20f54094822d17ce42ac6f08dd517d217cc26d87b328e236b2054c3d5045a2f9ca438bfb005e2ff42fc8df917ee1e24094814b17c20c74054899708120fdc3dc8bf517e2384c6f08dd508d61cbc92784db0e221c4c08380c1227902a6a438bfb17ce2ff42fc82a507aa08b41278beb0da2194443b8e8b0ffe4fa410880a917da0b5c331869c87ab2f9c1ea8bfd1c7e3b066f68bea9c7f521c5fd85f9054a08cc368903717ee40ec0a58be1063a08543de887d1f4238fa1eac3d517d63b045f884791d8b02cc017948b28ae025a760d48717f640dc5fb81391c7f37745fa43d581660f540ab8e8887ab2f9c5fb802f290e2fec8e18bf9055e02cc7608be109be0bb471f86eb04f62fd41ea8bf108f242ac8208be917da07541908ec517c53b4e1578ed2a92302cc026548f816609140264237855a068405a802f049e3dfc094814b17c2521c5fd82371e66410423b847917f22ff40cd84df054a3d8e7b18108a91b381c5f9548b83423bd2855c479016600bc85582b517da5224127828b1c7d52261cf8beaa90f02cc6f54f338bf617e45f88f3317f902a60528be5045e02a45fa8075013200bc3d9821517d20c6418e8bed17c242ac793846b17fa1f545f8545d8da651743c6545586aa05b2a25cbfd0da6116c05485f30526025426d944b17c200a40cc90e917ce0ac45f4945520a943a60cc8029064243a47568eb31d6a003c10b50e98012002c874548580aa075486e9481845a08c40268bb0a8fb0a4c15582ad17ce2fb40ea832128f7085c3c990c69ddb1b4c776547397fa1194233846117e22fe45f984f517ee504c27a8e231fea160c2c59302858f1184163547197c251460c98be2a6570cac09380cd26554f9e05e8bf508ae116422d8bf117f22ff428192129bcf136c2738de69b7f36fc6d98bf10be618541ee935b87f62fea899c3150656431c5f050478a062fe27dac1a90eb219dc2ac859a9e0f198c13c4ed589b636b44cb85f91e562fea6d6c7b91c260c740844997854a0c7410a484f8022004c0828793042120fe404880b1c2639dc082800f042120a61168ddc8f6320944118e9726b51ebe1fa8bc50aff17cc2fd86c90dca2fea295c02f016a025a272c315065651cc5f0421387422fb20ebc3f507f22fd42d78bf6837b15fc5fc852b09ba2fdc0a68be50322138c2728e8b04460c54094802701320e845f6832b17ce08d402287770ef61ec441481bd10c2002c10741bd83220264044808501062da45b582971dfe0a945fa85a31b5a06f424383a70d1a15bc44388a9112a075c36d85fb042515fe5fc852b09ba2fdc0a68be507ea20fa295cbf90446009c04c857f0a560fd45fa9031017a2f943d78beb0322))))) (q (q (q (ReplayFast.packedGroup 6 0x189430c8bfd17f604540548bf5016e4ee46ee40a988b602a208ac00f05260a6c0c440a9831a00a405185a50d9e10243d8848a802302a40088bf508ee003c08a8293052e06262958bea822b11dc1f084db0a062f840518490815300445fa80b317ca11dc1f0850317c2063426d905d0be601fc22d8bfd226e2fec054831d1ec502d6190914527c502a61198ec0802302cc5f2847707c2140c5f0818d09b641742f9802f001e02dc0088bfd254e2fb4190809702120ad43ca8be91cee1f22008c0b317ca2f840c688291da9003e0548bb101662f940078bf90352084a007c0a91762021400781290095003e0548bb101662f9400780b517c1003e0088be701522ec400782971d81003e5f18053204e003c5fa8459014600445f38189063a3a42054c0a9001e2fd4051811517e200445f38093081610345fb8bfb0b2a0f8469c861309b613ec5fc8bfd17c20cec8e182a50923412c5f141a3a26e2fea054c00f17ea02a422c944e815302a45f281a317620eac76041a3a8be003c5fa80a3034600445f381890c362fec11c878305462fb40d2849117c22f8c02287730f1e3d7230dc11517e2024c30d8bfd0c26165230dc00f17ea028c08a8bf100222f9c01581890126470c1528ead0eea4dfc01f8bef000617bc1f083cf09b63fd4403819f89f62f82054c00f17ea028c0088be7031202a40cf81a117622f848cf8bec8147028c0538138834717cc08a8bf1012616520a0c2350ecd04560078bf503462f840cf8be5014e115c5f18053031200445f3802b034a2fb415188611046069c5fc85a3022a2ec41fa8487086a020442880930afa15042a2842d17e504560d18be1022a053c4674115801e2fd40d18be1033e2f940d38bf90b462fdc2dd814107e213744968115156d05065fb81a302822f820d1c00f17ea115c0088be70312068c5f280a70c36139c5fc81a917da2f8c81382a30642014c7488129025e2ec4467c0850095186e0078bf503462f94053845717c6186c098904a8c3700445f3829717d6003c5fa81a317ca115c0538fab0dd5068e0078bf508ae00445f380a9034606845d88be317f22fb405184e71181003e30d8beb001e1bae6f68bb08c37003c1ea8bb08677118c4678bf0801f00445f3833b17da06942488be117c6003c7098f5c801f003c5fd833b17da06a45fc81a117ca027c3758bf1119e2f8c029801117ce00ac0c4861b0101233e2338799a26e2ff230dc01117ce024414e82970c351bae19d8bed17c6014c0d08be5013e06a45fc81a517c212440078bfb00222f9c0c4809108c6139c88a934117d60a7426f8be886770cec5f0819f28f118c61d18be48677470c0088be706420a8c0c4863106762f9404f8e6e8c6300445f387951cee08d40088be70642003c5fd8189012218c478180a10c372fa45f584df85163b5a007c01117ce08e4007809f17ca067c0d08be117c62fb419091c306763b343ca8e13000a39dc3bb8e730be64f8a09bc6eb0941003e007801117ce08e40c4813717e217ec1fd89ab05462fb42488e891cfe011209bd1c3026d12460d081a517ca04bc5f04137826e2fcc02b801117ce08e43cc8bf9001e0624049808b1bb62ff42488bf709be00f400283e11bc21cbc27985f30c361c5c70f90dd24620a74459cbeb1a222fa226fc05700222f9c3b987750f1e41145f681a517c23d745f1449180222f9c11c879917f2103c02287730eea1e3c8228bed034a2f845f184df204e23c209bc01117ce08e43cc86350126381c7028e190be604dc5f78021080e01043b98e8b0f662fa482485cf0cee18aa09bce051c0e111493d910f2116173ca19400f80222f9c11c8093010a01dc09b8bfd0f322fe4231845f17e22fcc00784071c0e2fbc222927b09221272007c13717fa01dc3cc8bf908c62fc4007877308be2fcc0228041249e00845f78e05088a3be493d479980222f9c0c481a70352068c5f088cf17d904de03b807f00222f9c0c4846721562fe40d381a910f22fb2007ce8b0f321e3c03f801117ce04dc2f987b3042208545f481d3001e3b145f0832117da06840d48be517f222cc22f84db28fd3b160c480930122069c5f18bf908be2fcc33b82e984f210cc1a68f7c826f1e3c03b801117ce06241748bed026e2fe40d381a317c2233e4678be485d306840d281a917ca2f848138bf91166117c26d93c117e504de22f948c802304dc0088be50166067c89e8bb080230044762813d026f0ba43c7813717da3c3ca3c4f1d812602142504f0f833e052c19d4e8d814a028409ccbe501662ec209bc2e90f1e04dc00881a51d122f845f8813917fa076c7af4e89831206940d48be1204e44845fc42e980221dcc174811982322ec2174c01105d222f61238bfa85d3004417486c384862faa174c1370022024c04880a127ae103c1fd8bf717e21b0c31283e117fa13ec09c8be0826f004410f81371762090c1238beb17f60284174877327ae103445e42e9826e00445d8824317d60c541744e73807a010c05188bd87f62fd46f08bf08677067c5f08e8d17c50ba63c78ef5034206945f2833b17c10b5e1f38bf0826f004408cc0b305ae2f92008c011033e2f9405ac1a50425004605a903b17c200440c480911762470c45e809f05d22fdc08c81371c261ddc022840f07f22fec8688bf09c7f04d45d8492182622f9245ecbe50342) (ReplayFast.packedGroup 6 0x1194116824d17621de41fa824b0ed617dc5fd4119819e033400d822b02322fc430f86270e2d046606780cd003608ac2d18bfd0be608945f181150232084c5d8829303c6065c5fc846d17ea39a43bc429388ca030400d80a301422fd45f5846908da092c5f98bf917f60ecc2a283fb07b21a6c4028be90f3620548288249884608de1a68f0683c7168c1098bb117fa119411685f300a6078a109c3d10166084c6ec4119819e033400d822b0b462ff41128017001e025c08c8bb1049a02dc5fa4119802e003c04b8099019e033400d822b0b462ff42328225045a17cc5f18053022a04640f1c76b07f622f208cc017001e025c0cb818b17f22f94818903f0ef1045600d82930af608dc5fe8119045604545f080cd019e168a08ac293002e003c0f1823717fa006c2bd811904561ad404b861517f61a9c3598225022a2fc403d80c1065a09245d881350fff003c891810517f2136c270859917ee16cc41442498166092405b804717ca2fac5fa81310dae0fcc497436b801e1df4081810b17f2136c270859917ee16cc490432d8526005c00781e3046e2ff400d857b023208ac35a80970c2a2fec112822d0be604545f8807f00ea1e5c709880d0eee0a7c1f983d9000e01047a58bb0853f2fd481880bd016e2f945f58bb1025e0fec9eb4119846e2ff408a8bf103c615ec03f80c1001e0c5418281190be6185430e86b30d6a168c5fd931f019e12dc5f0859b17f21df47d9879717e6203433b8df917d20fcc3ff8bf482330c5408a8bf10af601ec03a82930182006c113822d20ca2fac14c8bed06562f8408c81350206384c3bb804520a64d6a11bc11517e2078c2bd807f00ea0a4c00d8697054e0a6c5f68beb046e2fcc1d98e6906562f847d782270492092c5d88bfb026a17dc73e423785362fac1538bed022a078c2bd82930036003c11b822b044a092c7ba8398846f078c1508be90cf20a6c5f582a717da1a5c08a8bf10af601fc03a832b065a2f8483285f30c520a7c11b8bb0853f04d47d6914317dd04560f1857b053e2fcc1988bfd054e04545f6433180363d7c3128673060a21da08ac293002e003c14f8bf308e2025c0f1857b00360a8414d811517d22fac33c9041066208ac112862705be09c48d38e55265605649174331853e2fcc23881e305422fa433c83051ecd0a7e2bd8331060a0a7c5f6832b06d6233c5fe82a1053622ca467c62524d640f214fc30503c615ec153829f17fa2fa4312867510ef4c7c81e47a3802e02dc78a436b8af6395420b836b17fa189479c436b83c6006c34b82a11fd22fa413582068663105c0f1857b0526006c1158f5f1f5d078e2bd81e317fa0a8414d8be917d60a2c71841e38af60a4c060801b03c611bc23c847b08ea2fd45f88bf917e60dac11583150c460cc45f084e70efa385447b4331803615ec149836b0456033c198832b17da4e24467462387ea42ec5d8436b83c611e45f8847517e60ecc23d8bf908de2fd42bd807f018217cc30a8bfb07e60f64402879b06d60d348288be286d7078c35e85f308ea2fcc23d8bf908f22fc42bd82930182006c007827917d20a7c5f6839b1df60c547d98be083c715ec03f80750526005c00d800f012e0dac13c8be9052a0a7c5f58bed0a5602e45d88be50a5a17cc30a862517f62fc47348315065621dc09e824117c2001c0f1452d8d8a0b8c113436b8526005c00780970af6006c918836b0b4608ac36282270d960b8c1c5852d17d5168e30e862286d7005c918834d0af60a4c060801b001e033c25b84b517c210cc5f18bf306d617cc3128bf106ca3c1479f8bf886d708ac365838b21b60daa2bdc01717ce0a5c5f58e73246244345f3829d17d20a8c5f68e73002e48c46ee82a517fa006c00786750af62fe42d184b5234e141406845a38eb23ed425b859a8af72f9c14e8be9054a2ff433b8bf30cc60a8c5f68e7317c60d3414b8beb1bba005c8208be51bb62fd403f807b0182168c2a290510f46206c42a84230af60ecc26d921317e139ce5f3829717d6003c1498ddd0a562ec41518bed002e41045f28ddb17ea0a745f482a517fa01fc03a801b04f219d41ca8fdf060a4c7c3ac8ad50d662fe4067903d17c24e545f84ddd97ce0a8c5f68293001e37741cb82a517fa11d45f9847917e20ecc23d8bf9002e0a5c5f5807f01820d349188be30a8a41443d1881b0846198c8864ddd854a2ff414e8be9052e2fac149801b0d7209ce14582729bb70a945fe800f08de3bfa3ffc7ff053a2f9a56ac7550cea1c5a563c4750ce6412245cc59f08162b1c3af8ad485a71a5c0e9801b001e17cc2e882d3062a0c0c7bb8731044214043158be7024222e4152821702522ec474587731baa2fd4051937f17de17bc1e68e0508990b4e00d800f024e0b4c3978e08956f0a94273860128f523c622d846517ea22dc5f848cf853e2fa2414cbe5001e03f40c68fa7020605645f68315072a39549174807874202e45f247b188b60a9c756461b83aa028c11a83191cf22f8a26fc2a909bd124611893aa86770abc75f425f81662ec45f382350d2e0f443168be70be602cc5d883f908ca050c02193e90f662fb45f482ad09bd010e3de8e8b101a1dcc1ec8007008509560a68eae84270954124862c83130a8412f40a9a20a0f5a008c47701662f94017800f20ba0f8426d84f50a062fdc5f0801117ce)) (q (ReplayFast.packedGroup 6 0x51b45f5852b014905ae08c8be70142151c5fd821317da033c066860b02d62fa412f80cd019e182c00d875515aa1c5c2f585d482d7033406780a1002e003c04b811917ce151c5fd860b092e02641098bed00562f8c029811501820964126871704be1d645fc819701021e343cf8851103605ac5f982738ce61f1212fc6c90dca08bc5f5424d8eaa0cbc89c416b832e2da45b583b30a8a4144211841d02d60d441ab86690cca15bc784858081430284116811917ce022402680a5846a2ec2050c11917ce02841398be917c6033c0528bf108ee11c423c8bf90ab62fcc5fe81970a8a199c1268b3e814b02945fa811917ce02841398be903aa114c0158be300a604540608b6916d6097c5fe847b08ea2fe45f981970a8a188c1d980811d5a1e3470f879f1d52206c2ff860320a205ac47b8423083a0d441ab84e30cca3c0212fc1d508a62f8c08a90d50c021ef4885880d032e0c8c5fc83b308e62fca052c0a104e62fa4229808904262fb408c8be717c604542358f2708da2fc45fe8bf90c02065c88540a182322f9c5f180cf001e028c1498bf517fa11ac236846917e22fe42ad8bf30c0215142d180a51762028404f8beb17ca09545fb83f904be2afa052cbe301462fd42348bf308da2fe42a2846b17fa0294795862c814b02cc5f280a517d62f9c0518bf508d62fc4300824f13a909ce229811917ce2f8c08a8273032e062c5fc8be508f611dc23680b317fa2fc45fa8bb10c0222c40a0427388a6022408c8be700562f8c029811501021e2c756878d0f3e39dc4298ea9103609245fe831f08e211a45f88bf50c020c8c00990d5045a51b45f582730cc63a7434f4273803609ca191c45301120f6445683f117623894025431f97c6014c08a845302322f9c01580810f3e1e3440d824917fa3ab4754808904262fb4060801b17e6093413c834d20a22fe423b846d17e22fd430083b31dde0f645d885e9021e012a126cbf317fa114c029811500561e3440d8ead1d521e2c42986631fd209342a28bf908ee11b45f88bf50c020ecc34f83d90902107a126c453084610841d88435079a2fba124c4530182006c23c847b08ea2fc45fc8bf30a8a41441d98248842704645f3802b17c6014c06681150182006c1c0819504260a4c2bd879f049a114c23c847b08ea1e345f88bf917e6206c2a2905107660d542be8422849b15ec3cf821305262f8c0ca838102322f9c02980cf019a045400d800f063e17cc310860b17e22fec2a386cb17d2093419186630cee2fe45f984630a8a51ba365c195022a03040ea835522161ecc0b6845d0f6a15045f98e930866198c1304547801e08cc11c8beb0a562ec2191c24d0cea19dc38b855910510c7e00b800f012e15ec3cf821305262f8c0ca838102322f9c06780cd0182006c24b8819063e2fcc3bc824d1c062fa42a09454863f084c40c86c517e20a4c5f18053022a065408c8be7005603340678017001e025c24b878d10361e2c3e3857b0fe61e7c1c080c100362da41d9876b049a1b2c5f4875303aa0d547428fbb04ba1c5c3e0816d06fe0c8c18f85bd0d12151a3b5c02b001e198c211854110521c5c33a876a90531d4c282859a9033084c1498be300a604540ca811917ce00ac06680cf002e003c04b84970f1a206c2bd879f0702030400d8bf910322fcc2a2905106aa2fa412686750cc61c5c21183b317e2141c81e481997c61de43e2c55508651de601586630cee1dae97b8be8892f125c5fc846308be2fc45f9869ba07a2b1ca204497801e1b145f8845717ea125c22e8bf2892f1a6c24a849724d2430435487170a0a1662362c503207915ee109829317c6065408c8be70056014c06780cd022a02042bd8bf90d8a115c22a8bf117e6140c31093c08d8b0334067821317c60654029811502322f9c01582930102005c0078453012e15ec5fc8bf520623c44799469b8d8a1b2433987530e2d15ee2318bf10c423ce2149c017001e0264051809708de2fd2109cbe3032a0e0408c8be7019a045406080170036003c5fe82130132028c04b8bf508d611b42348bf117f22fcc3008545052613745fb857b111620649df8dab0afb198c1268be88af7028c5fa846d17f211a45f9854500ee1e7c428816b0afa05bc2ce81b51de22f92149d04f283e2572109cbfd17c6065408c8be70056014c08a82930af61e2c0408ead1cee2144754821309b61a6c5f8860107be004c74a469b89b62f8c0ca850309f62fe45fb90430c4f37845fa421397c6014c08a819502322f9c015857b0f16214c3138bf9042618041f28bf0842704549df86630425189e08c8be717c6014c0ca857b1f1e2fc430091350b4751b411a86eb17d515ee066846708ca11845fc8bf117e6389c9e0429397fa04645f3802b0be60a4c39782130af6116c2328bf51baa2fc22bdc6630be62ff45f1819500a604543c588530d49084e5f1838102322f9c066801b049a2fa418c8212852717cc5fe8be3032a0e0408c8be70056033c066811500361c5c2e785c9049a2fa40ea83550526097413d832d221608b4101432d819a119c22d846517f22fd45f88e271ba90a4e029811501821f14749879f0f0a05b423284610a822fc47118bf2849b0d9413c42138f921ee43f98fba8233003c08c810f06562fb4109821f073e0e845f58f7f17c9084e08c832b17da0e7c8328bea83c7) (q (ReplayFast.packedGroup 6 0x2f8408a80c1002e003c04b852b013202e45d88be5025e0634a2f8e90819b01540158be1022a030400d800f033203345f5811917ce0aac45b8bf502d63bdc29580b917622f94097814b1d2223c40d1c45517fa2fcc31283310a59052e015814a82d703345f5811917ce0aac0158be10332015401481150036114c23b847108f202043c58bf917e62ff43f988530cce432418a86a50be608aa08cc02b17c2066402a8029022a0c8408c845308ee11e40408bf917fa1fcc86440cd819a2f8a08cc02b17c2066408a80c1064204643f8838482333a5c75a810b1e821f22066c02b17c206641c082590052030408c816d0a8208bc0668be703aa09345f98e230cc61f0c3e08233034605aa126c0c100562f840cc811902da045402a8541045e03345f383210af22fe40ea8029049a0f9c26d8eb3218e106c7c8424d8be60b1c5fe94590c6108be23b847117f215145f940cd80aa04540158be1033200a412c822f0102384c82a8853003603345fe824d0be6187c30c902917f62fcc36886670d3d09360158be10332045406083e709b60c6c75940cd85721894066422f8056006c229816b1ebe1894182926b07cd05ae2298bfd08ce11845fc8bf311f240a43898e26823300ac5f0819904b2015401481150f3a1e7c74b808108a602845f381190b2a0ae4092c45328e60f8208cc45300562f8406080170036003c04b80cd0c4a2ff422d8bf520621e8c5f283e1224a2ec2066c22b07ce0c5426d90c681431e843e3879d1d6a0754190825d058a083a015c115018203340678be300a602840b5811917fa0abc15d82b505722fac5f68be917ce3a341aa802b049a04945f886c517f21a6c5f9905108be3a1a092c0a102322ff41578beb05722f9c11782bb17da0ad45f48f83014204645fe82b917ce00ac5f182bb17da0ad45f4835503aa0abc5f58e8d02d60254029811501821ed475a8e930f363ab4130816d08ba198c092424d814204645fe82b917ce0ad45f481d5055e2fac74682bb17da02545f180cf019a04542f986210c162fc45fd82330d961eec1084119814204645f582ad05520aac5f68be917ce09343da82730be60c643e44273849a1ed4050811917d60aac5f382ad17da0aa45f4827317e20c6445f4273814202541f1424d97c6028408c8beb055a2fb41548be906aa0aac5f381d502d6025408a80c11d261e6c130816d0cc6199c092c54108662fca08cc0a102322f9c15b8ef48233028404394811d1a05ac050809517c6014c08a811917f2119c0928bb104262fc47b78e8d22162fa4159913517d9084ea3487d517e904960b5802b17c6014c08a8ead1d521e2c73b800f04262fc430090d51c36004c002831507be39ac26d81290249084e0b58be300a604540508095019e0334109861707c22fec27d8237881e2fda109cf6f0f05046608c845b08ca2fd41748bf0823300ac746816b01422f8c02980cf019a04543c58e7702322fb40b58be300a6028404a8f5717e2180489a41199d1a025404382b328c62fa45fd81d51bd643545d8811917e105ae0508095010e2f8c06780cd022a005c039807d032e062c0ca8bf917ca2fb470080b320820adc5fe8bb117d62f9c118811917e23a04a3383fb03ae2fd425086ed17f5046600787d70a062fec30683e681432f8c050827317e204640cb8f5717f1046600b800f0142025c11b8be5206209345fe865117d61b4c22d816b0132084c5f6811917ce2f8c029831f1c6508de1268bfd065a08da174c5031ba908de5f1818b063e08dc5f9824d17fa05ac00b800f0142025c04c811917ce00ac02981150182006c040878b0f3e214c88586a517d2198c174431f84e62fc40508f6e84e708dc5f9824d17fa05ac00b800f0142025c04c821317da04645f3802b17c6014c06781150c0211941398be503161e2c19188530f8a097e33186a4846f09345fe816b002e003c05080970132084c5f6811917ce00ac5f18053022a030400d846104be2fc4300827317ca062c040878b0646442c3cf885317f22fa482882370d4909ce04c80b3206222c47408bb084bf02841f0824d17fa118400b800f0142025c04c811917ce00ac5f18053019a045426d8e2717f2065c2a2808110a21602126c16b002e003c05080970132084c5f6811917ce00ac5f18053019e033408a827306a2198c1268bf3063e0cbc24b87170cea50e45f483150236075478187b51d6a3a4c40a8ead04c2059c12f432f84e6003c1098bed065e0e6218fc00f019a033c1098bed06a209345f982730be6188418f8bf0849b19cc33b824d0e2d0d46139816b002e003c05080970132084c5f6811917ce033c066811526861b1c2f986210c161b345f88bfb063e2fcc3e2842f086a12547868bf5062a115c1f984891e2e085218fc16b002e003c05080970132084c5f6811917ce2f8c08a80c108ba0c7c5fc832303162f94059903111621d9c5d8432380a6386c4d583150bd10c7e0158053032e386c04083150f3e0e6c1a6905084e705ac00b800f0142025c04c821317da04645f3802b17c6014c06780cd022a030400d87550eb21c5c5fc819704e62fcc22f854501021e2c3c6879f10a239dc40d90510b020d3426d825f04f22fa47a18f0284bf198c2e78423207a0ecc5f8416b814204645f380cf019a151c5fd816b0c2e2fc20b5c00f014204645f3816b17fa) (ReplayFast.packedGroup 6 0x64c0088bf1022a0304007809505760ad45f68be906420d54050810502da118c22e84570a822fe45f98bf508661aec2cd8ebd096a3ae201dc03f17ce00ac5f0819300222fc408a860108ca03340928beb1d1a084c01d8bb1064204645f64125819a02540088bf1007e2f9c300802b17c2064c060800f05520ab45f48bed03aa51f41aa8321156e136c27088bf00762fe45fb87b501461e6c5fa912702d903360088bf1007e2f9c300802b17c2049418e80cc824b00ac5f0803f17ce0c7401dc01117e211940158be10326045402980290f1a20343c58e77007e2f9c30080c11d22386c10b946d00262fac1ec803b0dd503360088bf100562f840608017001e0264051809717ea11b42348bf91f662fca01fc01117e200ac5f080c1002e006c007803f019a02640518e8d17ea2fac1558ef706763c44115822708d22ff45fc831504962fcc5fd85f71f650336066802b17c2049415882b705562fa45f68beb06360412092c12517fa014c0158be103260454014803f019a0204709801117e2030400d800f0456089c18a830503c63acc3be80d117ea136c2708bf9096e2fdc23685af0b250496029802b17c2064c08a8029007e03340408e13201a00445f880c100360ae41158315060a1df45fc847b06d61d6419b40cd80222fc400b800f08ca118c22b8bfd17f22fd415c931d1e22376201fc01117e200ac00b801b001e033415b812502962fac01f8225062a0c1406884b7096a04e4229846508c6025c5fe8bf90eb24b3209cc02b17c2064c029811501823a443c88131027100fe015801102d2091c01f416982d22fd406682b7024a00ac5f0819300a600445f88029022a030400b800f0c2a11bc98e8bfb012e2f9414f80b70ee62ec43c78861025e118c3ff875917f105a610f80cd056e04942f9802b17c2064c029801117e200a408a845703c61e345fe880d0c2a2fec1f98df91e1a2fe20a5ce6900a600ac5f08193022a033415b8125005200445f8814b17ea115c0408e130182003c18a913309ca3a443be84e117ca04a45fc8bf7017216cc0e7414b819a0adc008802b002e003c05e833b007e092c77041258be600445f8802b17c2030400b801b001e02640518e8d0526025c5fa8beb007e11b4234824b1d8e2fe45f983151f650336015900d003603345fd81251d1a052a092c0cd17f600ac806801b024a052e5f5824b1d8e0c1419b412580562f842f98bed019a2fec30a8bfd029600a40088bf108ca064c08a80530f16214c0828be9020e0d3412f9152820f00445f8802b17c2014c0c980c1022a3acc2708bf709ce2fe4748812900521e143cd83a302d22f940b78f20820b00445f8802b17c2014c0c980c1022a3acc2708bf709ce2fe4748812900521e143cd8f7b02de0e8c7908be4819b2fb40088bf10056005c0078635007e0ae4066845308ae025c5fa9031017a2f947d08bea819b00ac0088635007e0ae414985f317c2064c0298bf1005204540608017001e1e2c3c6886101021fd440687731c26052c3be8bf908f6025c14f83f307b20ecc5f98fbb070a2fa41a6867722a500fe80687cb0c521c440684011807e00440a58bec802300ac5f080290022041c0828be717c6064c08a8053019a1e2c429861917f618945fe85f3001e512435140cd819a041c0828be7043a005c00780990146025c2358bf4819b00fc0158be1019a012a08cc2ad05662fac5f48e8d0462442a066c03f062a006c76393c9044a2fac5f482b71d1a2fb41c180cc820b00ac5f0831d007d004601f802b17c2046481b81051762114c0838017001e004404b902b05760492008c0b700222fd422c8bf8823304145d880b317ca00ac0988be0820b00ac5f08119026a041208cc453020e00fc18a801b001e0464043822f17f608fc11c8beb1dee2f9a117c619034708d45f34119845a003c1128be7047208c45fd8beb0c2623c45fe4105823201dc03e8453020e17cc0158be1022a030402283e109b60414709935917ce189430c8bfd17f642ac11b411988a6030403e802b17c21dcc3c78df70209042e5f6902b17d1041e2ca803f062a00ac5f0801b012a08ac025c31d17cd00fe01f847717f200ac5f08453033611ac5fa80a3018204542388bf300ae3a440948089009638fa01fc02b17c2045400783e10b2a136c2f9803f17ea041c5d880b30f4602dc5f2804d00960634116821d02523d8c5f3410782322fac1f084db0b2a00ac5f080c1020e13d45fc819b0216384c09a8e8d0be600ac5f0811527aa2f9c3128bfd17c6119c825410782322fac74685950be60f8425a8e19005604545fb850d206a041c709877727aa2f9c30c8bfb081e4f5a08cc03f17ea16541f08017001e046405e833b1dfa51ca01fc5950be60f840158be1022a028c1268bf909ea2fdc1398bb1045e041c81a840b17d61e5470981a31cee1ddc5f3803f000a085a139c0b3002204cc5f2422f87c209345fc84f517ee00ac08a81070f2a384c81a8e7708161ddc117823317cd093605183e109b600ac5f081150182066c22c945f1d6508be74693d721fa2fea0d1c01b001e04641558ef7116e23c40d18bf4808308bc020423384621244117c005041d041e0158be10182136c27a9035020d05ae11c8f991c3504660158be10182046415582ad05522f9c5f68be907c2165426d85f3059e1e4c3e441198056)))) (q (q (ReplayFast.packedGroup 6 0x12845fb81d70b722fe45f281911c3600ac18a8de6828308d43d940a397e22fd422b80b317620fd4051814b016a003c77b8be7033e09340a08be8849b0aa414582ea82830a740a0424985523e4a0cfc14b001e3bdc5f38bf517e2000c5fd80b317621b945fe82a5046a02cc5d880a328c9029605980a48297000c0b5809502962fea0b5c25117f5041e1fa864a816b000c5fd8251016a2f9c2f9800317f63b4c5fe860117e2189c0018bfb020e0aa40a5c6ef05d90496205859f1f12192a083c0a300062fec7698bfd016a2f9c3008bf10be6381c5f9846100ae0a940598bb117d20754333859507ca41749b08bf904f619fc0c488b90f8e2fdc862819e816b17cc8324003800617cc1268003001e17e42fd8bfd17e20abc7984003800602cc5d8803517e20fec4728003006a00cc018863511c247a40018035006602cc5d88bf107f62f9c01888db17c1000e0598bb10482041c5fe863501662ec40078125047e2f9c31682a500063bf404b8be9016a0ab402a87b317da3ad4745877304920114094814b17c240d40cc8321215605aa124c0b31762103c5fb8d39215641145fc42398252047a092c125049908de0f28226824b041c5fe80b31762003c1528003012e02d42ca8bf108ca00da001c2a501662ec4007809508a6000c01b8bf1116e11dc2388bf517f22fcc206945b032e2f8a01bc3fb0ecd000e0598bb10022003c0018125006e202c0948e771ed2047a083c0b31762003c08382af17ea025c051845308f211d423d8bf117e62fe4777805710163aa473b8249047241945f390450f6608dc5f68be90d7234441b0910c847302cc5d88239049b41945f34249801e041c5fa80b3176211d45f9847917e23bbc4058e771d52015c23d8bf908a6028c15786bd046e2f9c11fc01128e908de0598bb1001e41143c48bed062a0e62117d04717c102a622b818d02660fc427080a9001a50ea054c13307e202a2059c3d51d8102a60c684e10151010e22b83e91e6d01065f88be7052e00b4051845301120044007946917fa11d423d8bf317f2015c1d98623008626ac3c588611d5a17ec73b87731d522fec1eb8de7062a01046f58bb080870044007819103362f945f080b300862ec447b880b101a39dc3bd8045008204a40b6421d83222f9210bc1db00223842109cfa517f1078e11882971d1a004400787751d6a01141198129206a05b618a811e82d33a3409cd38309162fec3698798822b2f840cc887880e701cc5fd847d022a04668188dd8822b2fac237800f022a515c04b8bf7005e00c401a8bb102be40d45f883f9118d0456371846f09422fac2dc944c80ef3b445d8407589be2fa2039cbfb08de02f437180730b6e1282039cbfb00e600bc018803317622f840af8be704a22312039c00f020d00de018809f17ca00dc7468beb01462fd403b80750132003c05a833b116e3c440928bfd17e22fe440585f707f639dc43d8043048236b432780050bae08445f381db04864e0473440438022003c26d84dd024205345fb40039d1a2fac0518bf5001e00dc05a88b717e20fec03b807517c244f400184e717f23c44019824117ce17ec18e80430429000e89e8be11d1a2fac0518bf5001e00dc05a88b717e20fec03b807300ea000c5fc8f1108da00cc5f385470bf6213c41f83d8800744f45f08e8d17d6028c5fa800f006e02d445b8bf107f601dc00181251bf200cc2fd8be680070fec404880d1c261dec8918003102d02d65d8809f17ca3a345f580a317ea01dc04c8011001e025415782ab05522ff45f38be90bf208e43d987bd101a02d45f883fb022a3d6402183b3075e136c0948bf317de048422290350b72126a05acbb11d1a2fac1558be704720abc5fe85f905522fa43d987bd10fa1ee43f182ad17da027c5f280a317ea02d40a58129029a2fdc18c8119081e0d2c327830b0bae04e4102414b8022003c08f83150f6e2f8a05acbe11d1a2fac1558be704720abc5fe85f9055a2fb40518bf500e604d405a84db1ba904665d8809f17ca04645f383191d1a2fac0518bf500ee0264116800f00620cec5fe85f927d21ee43de87e3101a21f409282d904aa2fdc0a1840f0696193c021830b0bae2fc4103813985a63782092c00f0132028c5fa8e8d17d60cec5fe88b7012e2fc4234811507662fca08cce8d0d8504561fd9022820f02f419d40a197620284082cbe7019b0044a3b40a180ee01f403f8e6e807f0ae415d8be722362fb2008c01117c500ee300946d00573ef44a083de8023028401d8bfd007e2f9c0158be10326045400782af052600442958e6f1761004601d8bfd00562f840c9805300222fc4014811508a611d423d846f0f1a2fcc5fc8bf5101a0ecc273862307ad02860158be1007e2f9c18e8beb014200fc5f3801117e200ac5f08017001e03345f6810508a6115c420809720622ec44578be4820b2fac0668bed1d1a00ec5fe802b17c2064c029801117e20454060800f1d66136c27384e117f22fdc23d87590b621662066c0a11d1a00ec5fe803f17ce00ac5f0819300a600445f88029022a006c00780cd0f0a230408281070f36205426d84e709c22fa41a68bf917ee092413c86630cee2fcc1d984230a82164c2d98630819b00445f8802b17c2005c007845308ae025c5fa80b720622ec488d8be481433a3401d8bfd007e2f9c015900d17c2) (ReplayFast.packedGroup 6 0xf401d8bf108e22fcc02b878d0fee2154118803f17ea11e45fe86d31cda09ec23b8bf9012a012c5f490430d422fdc33184f309f24ffa025c03f17ea00f401d8bf1000601d45f3829701662ec41188e8d004e442c82a85f310a6381c79c8bf317fa199c7b0403f807a00ec5f88035000601d45f3829701662ec41188e8d001e11ac01f8097056a2fa402580772215012e01f803b17e200d4235800f012e0aec025403f80762fc42358f6f007e2fcc5fe803b17e211ac007803500fa012c8158be90cce01d45f381d5007a000c14b80b3176208c43d987b50f7a3a4c40a87f704c21a7c366849d086a10840b38be280fb00fc5f9805700762fc4235803d006a000c03a8be7052e02cc5d882311d1a003c03e910b00e6042a03ec03b17e201de2f98de080e700f4001807517ce0a5c0598bb104623a340138011001e387c70d8005062a0c84735823917c1012e5f6846b001e06640ce818f17c22fe45f285031be616d4794403f80762fc470385f300ea003c01d8bf1006a3a6c00182bf007e0af45f6846b007a2f9c14b8e8d0022381470c84db21d22f842809059003901060598143176100fe01d8bf108d600f401a80b31762000c03a8be704623a34007902b17d2375470385f3013e1ecca428bef1d1600843b98491080a2fdc27d940b17c2066c5fc403d80762fc4020803d17fa1184a46403d801e00ec5f8803500822ff42308bf308a6000c03a8be7052e3a340598bb1046200f401f811517da40aca398e04808301045fc800300ea2f9c14b8e8d01662ec4118803d007e04545f6803b17e200d47004041800601d45f382971d1a02cc5d88231007a00fc08a8bed00762fc401a800f08b2119c22f8bf517fa2fcc15d8e9a807f00f45f0845300762fc401a800301662ec400790ab17fa01045fc845908be2fd45f98e9b1c0e00fc3588f2317c9010601d8d3917e100f601d8bf1006a0044007803d023e0484280850317f211645fa931515c6378201ec03b17e200d40598bb1000601d45f382311d1a004400781290446049c27d850317ee2fe422c846708be2fd45fe8bf300e63a6c20793d71e4e0ad43b98bed1f162fa201dc011001e00f403e80770076136c0908223024d00f603a8be700822fd405a8003052e02cc5d882311d1a0044007876707f22fdc0a5803d062a012c5f08127023e13dc0a6821d17f1012e01e8075009500f60a5804117ea02cc5d880031d1a01d45f38297046202d401b807317fa1d9c1f78bef042a1ef43fb803d01fe3a9c5f984692262067c3318f8681ff04a4008800f09b603fc0a0403d80ea2f9c0208bf5016a02cc5d8800304620a5c10a8e8b0ee61ef43fb880d02963a3401b807317fa1d9c1fc8bf70022003c01e80071f620f7c5f284db02d62f840cd8bf91be61b34351416b829a04820a5c07517ce01045fa80b500060a5c0598bb104623a34008800f00ee00ec26d812702420c540948902816b18040a5403b80ee00c401d845d08c62fcc05a8bf8807701045fa800300ea2f9c14b80b3176208c4746802b0076052e2fd807317f902d60208bf508da02cc5d8800f1d3602d41f781d71e16126a05ac04117ea000c03a8be7052e02cc5d882311d1a3a045fe8073056a17ec5f487b30f7a3a2c406877307b6001c2484077800601d45f380b300ed01061e8800300ea2f9c14b80b3176208c4746800f28ce01041fa845717fa1d9c2f985fb17f602d45f482b5012e00c45f0814b1186009c4308ead1dd63d343b98eb5000a0114080820e829706640b58bec816b01d45f380b31762000c118829708ae3a341fa87670bf62fec2f9946717fa0f4402080b517da0aec0a5816b1f1a2f820b5c19b17f21b847b5414b80ea2f9c0ea805508ae02cc5d883f500060a5c1188e8d004e004400788611d5a3d343b98eb509b6011410781290202050205ac07517ce075402a845701662ec41fa8003052e08c474680270022003c05a88611d5a3d343b98eb509b601141078129064205060908be0816b115c0598bb107ea000c03a8be7052e08c47468011001e06645f080b5041e1ef474587730922011400381290242136c7cd40b580ea0c645f340a39d52010a03ac075056e2fb41cf8002813f067c9ae913080eb00cc0078217012d000e5f5800317f601d404f8be70c32419204fc0b3176208d404f8bf517d601d401a80b501662ec4007814117d21ecc3da8e930146025c15782ad17fa2fb422d861a814707540518beb00ea0254238847917e62ff474181888283028c04f8bf517d601d401a800317f602cc5d8800f1dfa09248a184710d9a2fbc5f98021080210da051cbeb000605aa04fcbeb00062fec128800f00062fec03a846b1dee2f9c01a8efd17d2075437880b505da0b9c156827b17da027c3da8e9304ba2f8a04fc0b302822ec203ac00317f6028c378807517ce092c9e3407580062fec05186f102962fc40598bb1013e2fcc0cf8bef07de2fc40018bfb0296028c378809f17e6067c5f783af00e62ff40528074833f111424e409f97e2000c051807317fa11945fd86f1029602d40598bb10766067c04f8be5049a0f6440280751d2608b417682e7055209ec5f481d5031101d62328e8f03aa01d2126c0b317620fe425085b917ed067e02b8003014601cc5fe82a517e211945fd86f1029602d40598bb10022003c052876707f2)) (q (ReplayFast.packedGroup 6 0x46c00e40cd817e087c110801d01c24e0205fc2f9256102d62b680d91fc102ce50c8a0b0906280a052c5cf0b96196a050cb6d16de46c204fc68b0c6e16fc36c90970bbd01f62b0868708323f348424079817a37c203bcbb7176501d617a868506fa0d7c12d828702ea0c3a039c75d03b1015e25693fa809714c47fa40458d06490a01dc3010075010634b8160807f14f4269403d894e0f042b584c0807715542ac9369248d00de1358680805710a4340402792ea15b42b48b108043495c9288b108027112c2278011816201a2007c7370e364ba2006c7130e160cd2005c68f0d32170c3364007959a452456b40058d821b2423a86808007109c7d74001820a2f8c0008be1063a001414e8be90006020c6ed8bf5052e2fac00580b31762001c5f2812f01323d7476e8e1300421ddc5f78045228610345fd400b81662ec406681a2800f000c05c8beb000a0a5c0824005800a00045f080b30141001608280b3176200045f0813500022f84a2f9451000e2fac052800117c2000c04c808901662ec401388611d5a39ac88a87731d6a001426d804504220f4c2f982d6800f00045f08003013202cc5d880b917ca06347374001800602cc5d8800101722f9409e802b000e3a2c0018001017a2fd401b80990112021c0598bb1001a0c54399800f17ce004c11682df1e0600445f4830100160a941518bfd17da38dc1c587170f5e14045f8400b801e2f9c0038e8b001a0c54009822d0006000401580b917ca02640598bb1004e083c0058fb110c1004e0078be701662ec411a80128057000c9f38000802700340088037022e39548614011801e2f9c0038e8b001a0c547818be91a220002007c00d0006000405c869c801b00340098be6801b003c008811f0006000405c80370166003400388030006000405c8be5017a2fd401b84db013202cc5d8801107ea115c7ac88f707ba2ff45f985f30bf62fec9f68be9053a1e1c0c88212802739a4000400d82c613ec5f840078006001c5f38083047d001e3b980b3176208d4001800101722f9405e8bf5006e02640598bb1000e2fdc27d8bf107ea04f40224007881604fc0224001806e00045f884fb17ee02cc5d8800d0816001c5fa400d806e00045f8850317f213ec5fb80b317622fac01d8be7000602640f18825000e2fd422c859f0271001e5f5800301765132000cbeb00762f9c14b80b3176208c401b84db00021dcc4018e8b0056001c05a821100260f6a003c00d17ee00dc26d80010ee6200c01588f717d600ec5f3829701662ec4001809904623a045fe8e8b010e020c008800f16d22dac5fa845711920f5c30185ff000e004c1da820f062a00740ee8be9062e0c6444f8bed110a3c343df8bf9203a0492006c02b00021dcc745880317d600ec5f3829701662ec4118803709b6000c008800f09ee2fe4231800d07ae02d400980bf041e05340b6402b80021dcc5f5803b17ce0a5c01b84db01662ec41fa83f917ea2fdc05a84f7001a2fe2000c0b317622fac01d8be70462000c04c8011001e000408f8129008a0fd408c400181662ec45f5803b17ce08c401b84db0006026418a800117f213dc5fb83f900820112000c29701662ec4118800308c600040c88be5206222c40838233000e3e6c3de4001800602640598bb1004e00ac05a8bf507ea3d34000810680772fac01d800f0022193408f403b806e000c041801100762fc4280850703ca007201dc037022e04a40018099010e02cc5d8803b0ee6076c112822d048e4d6c022403b900600dc08b8beb09b602cc5d8803b17f2118c01e829b052a2ff46df8be8807b000c0438997001b118c4018003013202cc5d8802707ba0f7c1fa800d20620874430403b806e136c00180870166004427f85051f4a079481888b10456115c2f983dc806f00440078127007a2fac01b864d17cd00de01e8beb00762fc4008800f024e04841118129062a000c04c808901662ec40138231052e00dc30080b517fa2fd405f83f5038e05ac02281e30ee63a2c0de820f0b32002c3ac8ead28c22fb201bc03d17d60a5c0598bb1046200ec5f88011001e049c090822302520c5400180991f5a1d9c10a8903006e2fbc1fa8e8b00f22fec818877304762f9201ec03b17e2004400781270242088c0948315000602640598bb1017a2fd41fa803d17da0cac5f38235008a1dcc74581bd178a000c04480870c022ff43ac857e807b201c001403b800602241f0400381662ec4008800f000600ec5f8803f17ea012c02b847708f22fe45fe819103362f945f08073007a05ac5fb840b0b3e184201ec04b00762fc402b847717f2066c01e8be080e7012c01d8bf100ae11dc5fc819b17c202cc5d88011001e04a40a1812109f62fda02bc0570076520a02bc03f17ea00ec5f8803501662ec4001807517ce08c4746800f00ae2fb48158be900e617cc3d98e8b0ee601dc27d8bf702863d4203bd471009501ce01d859517e100f601f8bf5007a00ec5f8807517ce000c0598bb109f6140c5fb8bf90816167c0f1882502d1015e025803b17e206640ce822e8097012c5f4803f17ea00ec5f880350006003c02b85952056025c1f08bed056a512a02bc03f17ea00f401d8bf101662ec4001807517ce08c4746847908e22ff45f986d300ae01dc1f285f300e638cc5f6407789b6000c03a8be7052e3a340598bb1004e) (q (ReplayFast.packedGroup 6 0x504c1d9875507be1c3c0a78d070756358a3aac75505420a6c6688c231a5201740aa8c5a8eab1cbc14a8d3f184a335c0aa805d18c11cbe6b18c3319c6055402e8c6e8e1f37b41ef870e876709140268087120a183c0ed82250e6217cc0278129016e02246f6802f07660f7c2cd870f99260a54650459b8a2a09140268087120a183c0ed82250e6202dc04480852922013c0178329022e1a1c38b84e78b3636ec2dd911087bf37b415382a10536323c9f08d20876701fc03d831509c204243cb880d07be0f741d983f1262a1a1c2198d99054234d221bc4371ab20a846924437852a0a6c6994039807204220cdc19b09ce521c21b470980a63a7a378c55127691bbe6bb843d18811a6e679843d183d031633d869a814f116c0148053032603142fb8e91014e3372375c48b104e1a8e22d829b0da61a8a372cd8f22ce35fa371d0ff11dd1b5e16282d114311b4638c871b162d1b2e6dd84d68d8f15ac1e094148d5b0ebc35646c5985e338402e8c6a8c5f18bc67146c394d60d044e946ad805a119475546a18bfe057234fc7310d3b0be419b459b8b36164a007c373001d1a6e8a982908d0f1c5c33ac4b7003919ce538834113b519b653b8383153519a64a9834112dd10ee10285c91349068621d81a1180e10f465b4133831a04cc081466580ba319a2cdc75f0b35194636b864f847a2782326c1db22a2192e9bb82048c6329dc1a089e08c5f02a46ac462793c20b344de462599360174616448b88b61b4c245403988ca00e2311c42309c200e2024c147018e012409044e589ca0922310c4cd1bfd186e4a7834714ad186639c8a9c8c2f2d345978517163d184e2e982690cf9184613582908c1b372473883348c1712dc06846038ba61152279c4f31bf9089602680870449180618e8ca88bff00bca0345fb896614322fccad90a322cc2215c42b259517de22d8eec8bd72d7c5b2863716b117a65908525169d16e617c8e590e2e16de26683ce8b6b076c10280332792396400e80e9079d015602a82951d59147e564851f126116ce2b583c1236a04122d7c937157214a459245a38e1e1c4c31545a180d211322cfc06712c116662cc8afb0d2a28422ccc6930d22280a208d2af14221a245aa41d18a3238bc0e8841083ab075442b85a68b031a34454457f8c7216fc9ee457d8a3a12ac2b98ee88af70c1478d45798b7e0efc1cd455b8d16300a2a5c1b30a4a1e9a2a4c1650921151e38c868b032114b638c92908a571214516400f8952059439c800f1fc216840a545078d160a8a282c4830dbd140e22a804a89ff105c12e411d8b2a047227dc5cb0e2d13e6242918289c7138c4bb44f792a60b444db44f58ebe0e5a279d05d21fd139635b8fae86b715b40b284a90a960d6a26ed31509b9138e06d8a8489bf07b400e44dd8e6639d479d449d944a0d1c495449ba56e290a24bca910ad225da248c38306b512269ed88590e360eec23f8523034616b40bb90a288f306dc9dd447592d60d1c48e446d93b60d14525446b88d62514342894a88d71a2c341894288d32d340db89b688c7245c0dc897e88c345dc5a5445f928e0d1c525445d8eba29da22cc4192445106e255884708351156071801c88a7043c9fa44458d1e49ca21bc4631bf102a605380a8884704cca1e44218aca266a20fc3f32869107634493748837158484243e78e22499a09bc0bd026d0f8e147914087b7051c71043d98b9e4fda1ebc1e127990f5629893f2876b00bc3fc43b186ee49e21cdc71b11450e6639b8dc486d70c14996435f8d0a4b3a1abc56916a50d46347907086971a14826433b86ee4822198c56d21c10cbe38e929c865b1594729432b8d0a4752191c55f24c90c861818f76803f31c4653801f1a2d0c7e7028dd508990c663869168862f1ce479a42ed81de012a174c5a71cca152216bc3810d2e3efa169c8131b5d0b3e2df803d0c6e46f408240158b7e171c00a42c7901a010a15ec71b1fc10ae60768162856314d472442ab8ac6059493b40b58e3602d2151c37911490a7e38c86390b7e1a4470593dc853b1cc43174293878e481a06cc3c1094e036484d428b895e3d3a13cc68f24b509ce06d939c84c32d7c5b2869916c504de237813684bf0dfc02d856f285909763598fae84ab1cb419a94090671093638c871b155d092e2148559096e03d2124c6810cf60ad4364423f8c7e4a1a11dc2f506de0c3a11bc33706720adc11b423982ca0dcc0d883831cbe3f4c1ad423582ca0d6a119c2f9269508c62c591e4845f162c85742238b1612cc7f3421d8d2621943ec91930bc1085e2b28523077e12f210ac02b04271c447f9421184b63f2201ec5170079083e9508ab3077a2b7a0f3c5bf0e421c220f2c55d0a3a15cc75b41e38d0a4baa0ebc73522d50756390883710de418a0dec37706da255a0d1c71b2015068621d8cac833f006c07a419d81ca44ea0ccc0ad00dd064639c93ac831306840e68087072905d612d804482db032c00e416b89623d120b4cf8512c1059e17c8ae282970dcc3d48e5e828712dc6e841418e5e087c73187150e264ce209fc5a9232e1522093c3831b6a1dc41d64007800e45540938b568273298419f8a2c825f00340f3801c824f175c8aa92d8824b174c015411f8036080a08cd2d10bc1045625680aa8217044c18091aa820f1ab47b94105878244b207fc2f91ff6) (ReplayFast.packedGroup 6 0x1cc4017864d0c1e04ac01293b101f10096122804f000214540268087120a00bc0ed82250c9a183c04d869e800309140278ded2922031400081551aae0eac67b400182ee031404e82451dce076c112804f1bda013404389050e6200bc326860f025600e40948315016e0264a489381240e009460a8c41185600040c693cf0da6030c4878e90804b05dc062809d00720914026804f03b60894094831501325244028802518a233ec061845b1d22064c65f402582ee031404e8029048a3b9c0ed8225009e37b40268087120a1cc4017864d0c1e04ac01c8129062a02640c6805f18f631cc633845b087a00943b6827b04fe01ec62e405f831a0144061805f1d22116c3774177818a0274122804d010e2414017804f03b60894326860f062a02dc6f694911dce355461e8d8b19ea055463b805d04f609fc03d8d2e818b09140268087120a00bc02781db044a193477394911bda02dc398860f025603140bb8c2d0756305a0bbc245009a021c482802f009e076c112864d292237b404c80b7062a1cc4307803902560274062814f025201440bb8c531a02030c2328e91032633020bbc051048a013c09481db044a0c5402680b7013237b40c683ab1abe31a423293bc829f05546ad83ab19f904ae0ed85ef0b720812062c09d007209140268087120a013c0ed82250be602646f694911dce03140bb814f008620244058e1310a604ac0aa83ab183104ae2f98315000204ac3518c1e829f05dc0ed82451dce089402794911bda013404c8087120a17cc01c809d018a115c0948315186e30ec609814f02aa1b4c903890f034105de0ed82451dce089402794911bda013404c8087120a17cc01c809d018a115c094831500a2040c0bb81550342313c0618e91032632f20d0c457005206343c68e910fee030c3518c7482ef115c0148d8519de0634a2e414f813a00e4122804d009e076c1128129062a0264a48938102aa33bc664818d0e11040e0218295100a175c3bf8f1904f63e8a062c0c502aa358c6708c2f1aa2063402883e90d59031609483152702175c0628001182230a4163812a818b115c028829519b631940c693bc813b00bc122804d010e241402781db044a19342f980b71bda52447738103018a053c6408c01193632740aa9381189617bc0bb8c97013a3ee4021414f805e09140268087120a013c0ed82250c9a040c06285f3016e3b9c0a781552702175c2f781a11976302c6598295887a00941f483af008620041e241a1848a013406280b7292206841d58c868343040c122804d010e2414017804f03b60894326814f02aa4e042f79207018a524436981a115ae0fa464183a1194506860178245009a021c482804f03b608943268155270217bc90380c50c1e1cc405b80891dce0c943438451085a0684582414f818a0914a4883ab1911040e6f68245009e040c64c814f1aad040e1229491018a0eac64240c5848a013c6f6949127c2053c6734039848a01340438905005e013c0ed82250c9a183c18a8ded29223b9c01c843700f609ec0818295018a4f840a78d6d0532355a14ac109053631046ca8cfb00ba055463d41099aae337461581550cc9040e122804d010e2414017804f03b60894326860f0e6202dc044808529224c5403f40c5996a0a6c64c407f8a2a01fa04dc1db048a08940268087120a1cc4a48804f27c21a8203fc6870e2e23bc2734039848a01340438905005e013c0ed82250c9a183c01c9453013601ec0b083b300fd01ee0ed8245044a3b3c17c8dc900f60d9203fcded048a013c1ef870f029e01fa04dc02f03b609140268087120a013c112864d0c1e00e476794530bde04a405b80851bda524477380fd0d3e01ec0b083b301360a8414d8cc51846349c6688d2302e63b9404e409b80fe055472c407f9ac60a5469f407b848a01340ed8225010e241439885ff21cd00e603f807b005e09140268087120a013c0ed82250c9a17cc0948315016e37b4a488ee704f6026c01c80c5021216d41d58d0702aa4e0462c85ef018633cc08182c7858e1e5a2dacd9f1a0231140aa805d18f9042603f807b02520c5427081090f2e20341ee90d707e235fc2f7864a818b357c671872f07e2188a01cc09b005e09140268087120a013c0ed82250c9a1d5403d85f302520c5405b8ded05360314270803907e20fac6a785ef0b69031614d809b005e09140268087120a013c0ed82250c9a09ec3078731062a37b4a488ee70eb203142ff86c4818b091402681db005e021c482804f044a19343078731064a1a1c05b80891bda3b9c0aa9381062617bc228842d018a0e2c450475985360a9c6138cd91a8e01740aa8c6281370914027827b00f637b43ac82a705361d9c04d93e1029e351a04dc245009a021c482802f009e076c112864d0c1e1cc40948ded29223b9c64e8c95190230040aa90cd189623bc6dd802302ee14dc2ce809a8ecf1d640178245009a021c482804f03b60894326827b0c1e1cc4a4885150d420a6c153807b048a013c094804d016e37b4a488ee727c2051c6138d4519b2318c2d2802302ee026a3acc2451bda52443ac8ca119c64f841d08d4a8eb30914027949105321d643b393e1075633aa3b3c245009a021c482802f009e076c112864d0c1e1cc4a4886a08eb3053c1d58c8c8eab09ec122804d010e241402781db044a0c546f694911dce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272c0708f44848b41a444a42258e6e2b0a100c51f0b5d010612c8040839f1ce454041a98e6e373a0d0c0192635066e11092d6832724c41a18a60831f031c090413d8b864b5209acbb9027a322a098c13502622ef20c6c4a70579062e1b982aa82ff0dcc1ad4159895202d2075c3bf0b7e45c4047d1bd18bd02362df84a70735022e34c84448107150421640358d063732019c69914a5007e418868b0c6e007a018c5db20d500be1b68490803f16fc83a4019832603ac04185150032023404588dd11d60d044698035072a237c1c1818d03160fec1f783f502fe063c00f83d319a623d200fc033006200bc48086570caa4a540ac808f003d063e0198031031e328a01ac03500660bec72a8e47203207e40fe80d311e6234446a88fd0ada0efc34984c9106221a481792850bce241c48086350c8618b4353890c8327064c00c40838032020c0c9d0e50e5a244a041c08301d723741a188cc810703ac00c8031005e057c077808320661624489408381d60064046808311ba23ac47a88f30682146446981f911aa07f447e83cf0ec20efc17591091aa103ae00c8031005e03ac0458083006200bc0e78077119900668c8891311b21d7c1a388cd006600c41998319006a00641ea87512141063601a8033006206320c7c31d1a25063668a8ca4831700cc018802f17820c745da408f811e020c791417f806600c43008d1882ef1a14843414f8d061a6436c41338b9e1acc8dd40158b8a0052096c5bf0c6e177a095c26f06d104261358fed06ce1c4c18081a91db63f42081c719235d0316431886d1d621f4c3f0807481870ef402d847f088503062c6913e815302a40608b510c8e2b42060c6410c762b32054c9cb13b618e44ee40a784e219f204dc09b17b64e7c6c6409d848e509a04dd0cb083e2f5a03fc3c7223d01ee346909480c3032426687f880bf0c147f84017802e3d1c72c4051a162404433540438eba228201cca9b0c862a02014cb5523ae2d82012c7d30839008e0118ad727b22782011d14d229e19144e54001805e076c122804d044a021c04489050002187c47783e08003076c122804f005e4ddc122800100134cc45164001805e076c1228225009a021c48280010c3a37b405b861508764cdc39882011dce002418086110d0e0f2c8c0844c8013076c1228ee71bda013405b8087120a0004100861508764e1c0178225009e1cc430e8009076e09ec0148315292200940118039188632e402e8cfe807309ec18a80390756189201cc1db19be193c11e86d5074a0e7c4e88fc319ca01ec4eb4023840209ec0278129062a013404c8085010e37b4a488ee70072010c6458cf9183a030c011805100c21e0474b9123025a34247508ce880a310d4a194039840209ec02783151bda5244773803900870fcc3288109193100e618a803900ba0eac61840398756327a012c1db048a3b9c6f6804d010e241400082010c2a4e1c02780292922010c01281550072315c1d58c6c804b00bc0ed8245044a013c012804c8087013405b8ded2922013c0a78c53075631a201cc17f07e6303427b8c66805300bc0ed8245044a013428a804f004b021c482873100021874a4886a100130ca408b868707ed00060ed8245044a013404389050e6217cc0278129016e026404480851bda5244773802f0c9a183c01c812b000214542cd86e3001200a41f8802500a2010c64b805f190501ee192868680870fc402181031d5230045ff88250b4a122a028cc0b020632ca012c45707e20c5405484e103360f747548825004a121c028869a804b14542ce80251836040c67840518916121c66d843d182100a609480990052321c68084e108ca412c66040298be604a418a8099005213842118797101a014423290f91d3101466bf83eb0dc900a62f98cbb181232bc02883eb0d5a062c63f40258a2a164c80991108013091402680b70012524467a8ded1aaa00bc0438905009e076c112864d00021454307809b074635aa004c02f048a01340438905009e076c112864d0002166c7738ded0e62183c0958039062a02dc04c9491004a301460a8c41185630d4014818d0b4a4f3c1fe848b104a208c74b8861001204ca012c02f048a01340438905009e076c112864d0002166c6f687310c1e04ac01c9491004a32ac1fe843d190a32d403d80510b4a01fc36985f711ce1d84471407f825232646a68147087a3db4633407b804a09140ed8225009e37b40268087120a1cc4017864d0c1e04ac03d9381240e01fc0c7809d0da632649f08d4280ff0004122804d010e2414017804f03b60894326860f0e6202dc044808529223214194807e813b009400082451dce076c112804f009a021c4828731005e1934307812b016e063c04e8cab27c2359a04ec3fd087a1144553407b800209140ed8225009e37b40268087120a1cc4017864d0c1e04ac2f980992922051c6558c8519320ff402fc5a50dd50096000824503b608940278ded009a021c4828731005e1934307812b007204a418a9491004a33ec67683fd087a029c65f4025800209146f68039292200941d5862e804b0914773804d0132076c1128315009e04a401c8ded010e2414398802f0c9a183c095805f000216940c680fd0052014422d8e9110c203043d688231eaa05bc0128c7318ce0ff424540258002145412281db044a013c0268087120a) (ReplayFast.packedGroup 6 0x1d143e983810eb61a5c44c803106a6223a1efd1f724950f4655a8565078a29841b683d122be2ae21e8c02d156a1594452882f1ea643ac06983b707a20f7681090f3035a47ba1e8c3291cb228b21e2c36d005a22a475882f71b6a09648af8555042a2ae42528f7915a500c601885d90bba0e6a1cec42904b90e5633080231af90b1e1638ab4870b0eac80742c7959a1d7c1638ad6869f41ac452870510ce1792163ca8106da2a7c052824d005a1a2c452882f15520e8c5648ea3007a105c3f68ab884631454888924d04624c12154c4831af502963ae80a4854f01949c942958b9e3ff2146c8a9116a3f0c421885f076e0ba20a1c0252201029655a8ac31502050c052824d005a157c566828d0052008c003868506da229c3e78ad7052a2984153822b13f10a9e10f855f06da00b43a287e1116a20f43948635095207e495e82a70b4618b43af83d115920d1c49892b106722ae488880fd0ae613aa153c6bd0d7e006411d925301a60ca48e69020852b0bdc1c1905b13f20cfc0fc8a2c851b050c5408acd0abe0db49418ad284db1a2c7d4422b84b6223a112c74f0669050e5618acd0286073e3458ad68287157c1268a81005a050c31a8023000e3dd41ec85cf04ba1acc814821f04b20db43a287ef1b6a29820a1c55f095209345668a81005a050c396836d114e1d1443487ef039e2b442e7825d0d6619f420b8259035215c43ad838106b21c1c2f041cf805a157c540836d114e21a480f41438abe00b40a1836d0e8a1fbc5308db504b2503c56841438abe12a401685bf14c20bdc391836d1b9904be10f83d8804b009443640a58eba2aa455a8ad7158602945408acd22ba0f042b5824d005a0db42c088a710fe21a440f812f0052106433586cf087d04be1e090b115a50296052812f0d66050c330825d0e221c3421685110de2025404991bb0eb6087c1ca41439eea144412e412f955209340a18a81025e2aac5598aaf15620db42b0802d03d104be2b5800702862a041268acd07820db4016812f20ee2b3a097c02d032a2b42052caa9014a144409785cf0d663dd43308729013904be561856102860934016812f14fa2acc5578ab106da07a2097cad70cb6001c1e48acd078215840168a810ebe12646be8483032a2b12052c0a504ba19fc554802d025e29fc55e8aab15822afc95f856b032b0db4081412f8cb6001c1e48acd156a0f043a68194814b2aa4052812f04ba00b40e78a7f157a2aac5608abf13e64afc2b583710205073e12e856102860f24126802d000e196c56681cf14fa2acc55889f106e207a696088a6839f0f040ca8dc91a3a1d7c3a4874d09324f4c6c48d7d012a0aa42ca8d531aea1b4c9e5412f9552097432d8007079200b40978a7f157a2aac5608abf257e15ac6b48ccb069e040a097c25d0286196c00383c9049a2b342b0802d025e29f4559802d0ebe1264556836d090635bc1cf900e825f15841e08d691af206543af874d093219ec6be85bd0872041461c8869051a229c1ce8d52814b04bc12c824d070202940168aa114f62a9c552856302ca0dcc3459014814b15bc126802d0ea21d3c33d8faf014a001c0f48a7f157a2aac5608abf06e6073a0f4c00707920e8c0ca41cfa57e50720cacd871af21514665412f856604bc138827503d22b52097c26907020964126802d0ebe1d3c56d8faf000e0654097897b130225e44c18971130a0f04a0e419595b62aa450f824d005a28b40a188a91d624d4c54041438d1a1a44565412f834206140fc83e281474cec05782ea81330f3c251408188f6165a016c02d15b1014e00c8142805b1cd4569802d0a2a04bc112875f2222162c14a402d8eba028c2e58225039e00b439486b31fd205841ee858b0aa2381438b8301151100b61e2874d00320b1c0e7822501460f143a88b9b0b163e3c5d2802d0b1e16343af85cb025e1ce40b08baf21ea3fdc137826d054e119424c8b7b0cbe025c5d48053032a08b404c87b1010251ac3f98b87070a0c5411543c58146172c11283df21ea0f121efc019044a028c0e785cb0e8e0f147f3802b0e2a09bc34343c5844a028c8ba83c5025e0f2a1e2cf850cbe0d6e0f8801c858f1d7c0978225039e14dc2c5835a814704bc3af8225058e162c88880a287472ad49618acc858f1d7c0978225058e1454888829589661cac8b083c51c0e154a051c75d025e1d7c29b82250e6a0e8c2f985cf0d6643d45d783c909322e7c5d4845b052a2e6c1538faf0d4a381444480a317490f7639483c58d660a543ad42c7839e08948ba875f025e0b1c1ad85370746503c1d9c26f00390e8e003865b17590d6e8ba84b307aa00741838966858f45d41ea83b3003b006400e412f874600640978225095e0b1c80381cf06b6172c9188967075f1d7c29e435b844a12bc16384d71fe60f32097c1cf025e391c516412f8032089425781cf067e298414a872d0602220c0978716858f1d7c00c83c5075e089425781cf0a7a48c4163913f06b62592163c3af078a14f410081cb17060b1c23143d580323e7a1e2d15f04490ece13793ae875f0e8c00c81cf08aa48c4137829506c50e8e39a8ad286b7006491b83690eae4162194d41b15690c962989006863b038414c42c7836e06c449642a18d664ea214dd1a31ca23d4a14cc0191e890a5600c81cf0716498451682fb062629841a183411262)) (q (ReplayFast.packedGroup 6 0x2b2455c868b036e15a48be93bb2306221c55485710ae61fec56184af078a3f9c7ec8a6115a6105c39682a91455147e10f851185f20ce4087829889ef03bc72c44eb8ebe00944b885150a7a13ac92980a5095a1cac016819315ae2f5417c8acd0e321a2c5408931159206c41a4856923064eec4e585470ae207e43fd889513f2492c1548381088a3efc19a861d000d13ae012898685b30b6416f809687bf0f847ba4109810e37ba028c7290d661d6a012cad7021227d401280a500a21d7c1ef9245070a392c0168acd0e322b244fc8ab915860ddc2ae84ab0ae622940d48867082e09747db8ad087bf2b5c052805101da0f7c08489f5014a01443af80ed005a2b3438c84eb13ce2aa456491f722f913ae012805108a7391c052410995ae029402880ed200204221f5c1f300390426052802500a203b408483df014a1d7c725802d159a1c643458aa915922b0c55c84830ae6488c849841906ea2b4c7f78a2c821344fc83d80c1021210ba1c2c42920f5014601280a52476494a012c75f014a00b4028857109d6287c8e98385159a494c0768ad725761a2c0128aa921260f7e28a8115879a1362012c05109d60e145408acd014a008c00392530c6a009438881150271009656b80a501da001c31a8e4909ae34e427b83b71eea27e401482cd004a40ba1c2c4eb23a6287c02885710ebe02940168acd08a603b47258511094a12bc1ef8ac9158615740d488a5082e219c1c2851509b20edc87d929115a2097456943df87be40041f5451181da287c2b8802d1c92135c28a83b715022b5c564868b21262aa427b89f91c1a179c166855d10da21940a18ac30fa6225456982891b7210a402c929e89ef019c0a9445389d6494a028c0a509d613dc396925300a218d4011800700de087c22983a9067101462758acd15ae1a2c05292531c9603b427b872d23a6287c3af802d00a2129425783850a2a13641db8ac9158615747074385943e2b5c3458a2d005a0e148008a8115922ae456189f905ea15742b9823111322bdc0d48ad10d2e2b4c20b8fae80a3494c07684d7076e392428a802d070a0ea438b85bd0bbe21a44538ad7159215745618fd922ea3f9c20b844315a6014434c8ad0870b00b456b8aa91592159c241838522f9140e3598dca89ef13ac09c42af85d60ab4157875a89d7029407884e787ba0c4a270c0f1269d01be388811480c302bc03740198032018226fc0190d95137600c86868993006433a4493803223ba245c0190c05121e00c850288cb00643fc416b803205aa231c01909bd115600c845488b7006426e44538032114a22bc0192111033600c80cc81ff006407f416d803205b2221c019227510fe00c92b4833b00640ce41418032050221ec0192669059e00c8166820f0064083443b80323a6a21cc0191e7510de00c9338886b00647ee442d8032469a211c01926ed107e00c92f287ef00648e643f580324cf21f9c01926c90fc600c93208467006411943e3803225921eec01926310eb600c84928753006498a43a3803248c21cac019246d0ca600c8f46858f00646f2428380323742126c0191ba5025e00c809682ef00646dd40a58eba2ad456682830ebe0b1c0bb80a5049a00b456b898715921a2c1bc93db0ff60ca4926839506f200b456b868b0e8a1f4c0db82fb076227e41b4826b03f22b4c0119282865300b44c383790d164f6c3fd82a3105e1d140db872b23064eec2b882a9074628b4194908122be2b0a1d1c7d3036e0de4345802d05f60ec44fc836904d609648398ad285531a5c369875b07020eb2141c17722be1d7c141855f0aca2aea141cacd0ebe0294154817715ae2b24141924d1cae0e5692a833f14c20d2e180838b1fe10a0e052915f158612a4345824d050628b41f89245079e167a154c75f02ee457c126802d0792126456683eb15ae2aa41d18ac91586120c254839505520d2c45a86c71066016484684c686970dd41bb8a2d03f24c5a154c3c909320e8c5648ad71552120c1ca8fc306ea0ddc51681f913f1073e1ea8fd082ef2b3455c81cf0ebe05dc1639111014a093401684a7130e0de47f080d306523954516417795721d7c56682a9039e05da154c565159105de253875f055202945669111049a00b456b8ac9050628b41f8924515a60f8c1a58177076e3f8406983dc82ef05dc1a58859112a0edc879847d07510a0e01683750e8a41ac7f087d3076e034c1ee89f9059a0cfc14191c514c10fc601683f113f20ddc84782cd0e8a3f843fd87d301a60ec40d6929287e3019c13593671f960f543a78fd0855314dc88882a887d71a443458aa6855312641e48ad715520e8c1548ac887c707e401143df8d261a2c4fb43d186ea28b21a9c3c112f102963ae80a4858f15b42b2897e846316fc39092c6814b2a04052824d159a0b1c56b868b156a00b41b6875f1592159444388a50e8a216441787d3046215c42c59111157242442d391a31ea643ac0d6847d130e034c1db81870946408402c8ad313f2096c7eb423186da1a2c0168ab5159215943a287d3114a20bc44387fb078a2984118872d07a227e41f18ab91ea60d4c069872115a20fac3ad838107bd0fae16686b307d3107456943e38966088c2a98ad3082e096c8b643538e5a0db4016868b0aca229441788870ff63d4c069835307bf492c1ef81b7130d0d4e1b6868b094e) (q (ReplayFast.packedGroup 6 0xff45ed440797a2102c6be440180ca128209ac135080e0ffc2008bdc880f2f642038d9c900b2b5c554848315911a9e35382948feb360c1f687f517b91e56538896f14de29dc3ca8a5c8fb3381481e8fe884031f6410048039b522c1458f92f1169920068a0840c8fff1c6c12f4005800a19f23fcc2b504e110361ea867c826b360c6bd840d179d04c609881348fef360c5ee83ed08024f7c6ce47f5880237546ce47f38d321b6a3f8c2fb09b91fb638d917c8c47170c34c887481630be4398862280ef01dc4a8409b8162026a3f1d09f220d1486491852113a511de23b83e089cf133c27347d98fb214a428e89368fb324fc2908b248f2b121438c879482032c240808a688faf009c4ca893516222a140d98373170246b23eac937164a06cc4cc47cb84b628123e4c56d0abe26820bfc9af152a29c40bf8b3a8f8f11fc58241e38e32078a3e2cdf50625187e30f83388f871c6c4538869077e177c382906a8f8312143ca47bf890207461dd81d08b6718dc2df85b28b071ccc29981170b051ef621a83a9216d039e1e380e68eb31d64574855d15e51eee3dd856f0ac2256a3ddc9590ac627ea3d0c0ed0f411ee622184368eaf03bc3ab47b7878e07d426f47b5838251123d9c165005d1ec61ee90188f5f3fac8d147ad83ea1ea60bb93fa8dc71b8c9fd47658e6a17042ef921b0ec91e8e39a85c11cf51d5e1e3875709ad1e860e19021022b14d408a479f8b9248023cec47f145d1e6e71c8966829f12140a74791890a2bc2338c6710f210436184810c8ba31c749cb42b98a6a0ae210ec37b043903de26680f6833717440cd412d8d1604b23ccc73514a50ba62ae82e885571ce415547978e6a3f6a0a5c7390295079639b81e48f2b15a49d241198d26046209fc55d027d0906120928a8f271c44119412786da049a0f3c71903cd0d5e34a8356867715a419d413d8e4204f23c8c9190372268a327c5f71fe9192e1bc836d122910be83d864f085d138639484430c9500fe07884e1007d1e3e17c8731043e1e3619c811b05311e2e39483350726188a3c4c0ef269e4c4a3c3c47d201d1e161c7838d012d180e394816b0626180c38b478386ea26ea3c0d2450ed51dfe23e930c8efb0db41ba8a228ef7108c00d82988ef3110c3204777863a395220dc57308351dd62ac85570e2a4da23b9c7390e6a2712073c71101ce10d23b8c1ef0edb0f740d083128ed70dd41bb89e48ecf06dc18b47598ac2159c59940ad815a0a423abc4b1050517fe2b885fe8eab1d544c68561133d1d562b7856315d51d262e48e16816331348598bcb07fe2f4a035c0b100d51cbe1ee85f706250df62b6837c85530bdc154470f86fe3f0a351c4430c55164e0ed8226834f069c2c945ed8bda1a8a384c06d030d0b961c982e48e0f032407a46f187ee061a377c5c924311bae2e4931106b51b9625a86b68dc712c41ad42b18562485236ac6c706b503de06580f68da7051c18c46cf8cfa0e1c00245cd8be201fc38587130e2208dc0638121012206942e6463b8b9218ea365c4552625039e07384d68d8f172c9884173988e33340b98d028d8b419c93e867c8d7f046c11b45cd8b9a089c00646bd82260e24199415b81be056a35bc73312111ab648d81b1036e24f2352c1b724b91a8e26587168d4301ac148469f8e261c2c34f415f82be52440ae469f8672399c19b469b8c6a1a1e1e3807f0be219d62e68454892b14c402b448f892a123c04b437d86fa036c15e46518ae61942335ce39262119962fa87648ca30de49dd45b58e7216d2327d13f08e641ea13ac2750cfd19361e690028c9705dc38b4641895e1c5a31dc177086d18be0a683388c4b0e1c1c480968c470ce417c8121018e0c4a30ac1770c2918762e887110c2b115426941bd86f206f2301c0e9088518061e68f968a031c44280938a88f30de423c45ff882e3f622fdc4af1e790ae60e182b8806315b4253803084bf1a5412f45f781d200722eec443271502d625380b48a3f1cc428f45db860a27aa2ecc68d22f916e622184dc821304246f441678992059a2dac735152516be069823a8b4b0dac9a645a3858e39622c7c3cf21e513ae2c784eb12f9160e2c185fa8b3f019c0c1459b81de42622cbc6b50d6e025a2a3c02515b111c635a90cf08e23eba154c25b0551124682c827688a706dc050c05b014102960b284ab01490aa620c84ab02ca471c2a74193876e034c26a41398a7a401a012c75d004902966e0907c804b029401291c9027102960528453004902962a38025804a25c415480a5005a2b3438c819315022b5c4c3868b0ebe2b240db8569116a22a44258eb1092204e45168597158605940a593a32742034c55c838127de00049854597950200b425790072026038c1db8195003a0c84568449181de401c5618165092239645304193959a1c640128ad70326494c345872d05f22a04498898703620d244e581f913f20b343af81cb159215a418b8381066a372410f80070cb633541aa8cc28b1f158c2b78aa085532b3438c82a90a2a0094052802d130e0de42a385310a6a391c09c8ad70e5a0e2c3458d0f15922ae451681b722fa0d1455489cb1626086c2b4802d116a217c84890090ae22b0c8e08fd51fb1151e8e4819289d715844bc43c58e52110c38b42a9814a13ac298875f004a25c428a802d159a1c644c38a8115ae) (ReplayFast.packedGroup 6 0x26bc5388b451676284402d817a814b1a0433d86bb179102863ae80a5014210bc0fe80d888a7072c22940a58faa029439680a105f2205c0cf8dff0e2e07f42ea4817814a1f5417c80e904aa08642fb47d59cb202963af80a103f2072c0d881fd014a21840dc887d00b601c49af8c0f068629d412d8a5c81430bfc050425f8b6635c445440a1814207f43ae80d98cb622f2050c1f903fa0364069807101d224642cc81bd0ebe072c58781b108a62184050887c81b307f432680d884731f541e986ac81b30c4c06982390eba07f40fc8813037a214496486d10e1e036445a88a51066219c40b812d115a009211cc31301d224640fe831303f21d740698965047221440de8007004a237c48082cd0e3221e41de825f1c1e15844d0470f964e251c471851b162d036606c894e82d725f41db816a83d707ac91a819f1c5102ce2cc80b30e1e28623cdc4b50f350ec64a7882512910dfe31c8b488167209c2cc86d126da0ec405992c90e6e0dfc59e86371675079e17b87ef03cd261670589838bca40bc2df8b5a92fb237c4be8e0c920324cc4a489470c964b7c14f48bd8a76001c01283c90a4e22f20d8c90113d902860dc80a081b326dc0d880d8930326cc31b89ae88a72c3c4928933123a114c49f497f96c22c1453b8b2f143226dc3aa8b4105522a6a4bec89f12f7237c31b8a73068625224bcc1cb0e3219c45c24975962e14945a249738e721cd454c4971942e14b450847fd84b6049a3a3c70b0e8e19ea2d9c37906da25da059c37701650ec65018a13140a16cc50840b38e8a40b43fe87d3076202ca1bfc7370e021c0c5768b3b06fe2c3244fc89f129d25964db8a9b12ca253a11cc9ef124a27b44af82391411259653b82391681257634a868f1609256e00e816d018e14324acc75f10f5255e1ee9234929703a414c494583de19ac00e45b18ee207bc72c80f50b2a16c24a1c0e91cb11e3617c87330f1916c672c84930d6e46842d887e29283041c33e493d83de396449dc0e1003924be17c8117125e0384935492f817e08641ea8492925b2a8c2aa491b8baa42da43fc0e905f2246a3acca8b10c621a443f88a712e61d644ce875502ea1eea490c72d07223b0a35bc0cb0d6d246e1ea90b692331cb41ea8717280a08640bb49178baa42d248ac6ff10ed244e23d8248921b3724a074909842a36d2483c4832305241639486b31f5e0a56702829492071d7443d41b9837206c44d449018686249210ac259042923f64048d8091f31cdc5a14819961e20620f5c36903d638a247bce0720ba3f62461c377118523d65698aa908322b0a1bfc3c1237e04120acc37f02b2284a44cc377113123ce2b58aee91e30db454248ef96622544590851b16ca1a2c451c95113720de445148eb96aa2d5c4a38b17164e26bc341851b06f202d2473d3db11cb2c745028a85223229a2142c56f00b60a1241fc2cd25d9102e4a889b9143606c441f43f988160fe46d18de11b2d238e4a38b1716762a549aa89ae9017202c50c868b142123862698ff50e1a4ae2401c803116235ea468c37711a10d4e4bd8353130105ae0b584d691bf29c41a1894691bb2a5412d8a1088c311843e148db9276113a3ebc643004e072c92687c30fad10ee78e843a919f233c54148d98992155246ac8b10a8d157e5a1855f1641234e1a18a7491a30db44f748cf94c6280c88c8b02919b15945a745e18b7e181480d85e08f972c743e58a84919312145a548c78c6e09b2462c8910d222d5a364c08701121b220abc6191c1a2d62036c06d02ae061a461c37912bd230668283ab1ac122fe68583ab1ac922f64588d8291732c4458f848315c105ee0b2817a916f190c59748b38d162d92348c68b0d222c12458c8ad115e2c5a3e4c7c9161a158c4ca487b83de108c43d47f98d021fe433d48af87760efc57d48ad877a0efc57048059b522012451cb31164202d44dc489f868629da448c68d0d162bea445c693111316fc43b440d820e103243ec34314c521e643c898e90f725441a18a7890f32a0c531823915d921de38c8a468b2b165479c8e07012a09d203bc1cb00ed21be048808505d521861a1896e90af44047db8b5a814b253448e8937127224ac4a38933014a249242acd3d0579214e2f3901f07822bf206cca1901b2253a0bfc17f162d214639b87391519213e448884196c24a0c5ab427184e2001206ccb05163e26dc5ab80d9165d205e9f28816907f2cc45838b59164203644dc4829951e068c590413f895604fa413cb4d16222bd45a285b31691208e40b8823104b3edc4a34823902e3edc59d8b4521062c5a40dd3450aa9206640c8a1a86ff252458d8525169105664d9894916362cf41bf8158903326e448f8b0706fe0282387cb050e1e2d5c1e08b1e902f2cf48408b1a902b120c807481390261a3c346868b13f9204e4098a0f0d2a2be2409c6910d262802406c9b7163e2d0454d894f0a962d32387c9b7163e1c3c5a0480b8d1e1a4c5ab4809969e2d0c3b6c573166118060f9876c8a5f14bc30048079422190c50c47e38e221dec1ea853f0d6d187e17c87070f8a187a207c48916990bfe17f8298881336a4582847f1699100e15d8f8c87fb0dfc02d933287970f2c09ac3fd026a103c201840917990fb61f6909f22261f8a250c5cf22e60072203ce071e723fa2202c5cf24010ff609a8407080a)))) (q (q (ReplayFast.packedGroup 6 0x52c43d82f90a5e07f40f7891a8a5f052c18e861909d607f43bd88ef11d513ae4a58548873322944338b590bd6215c420431d829621ec17c81f9063a24bc399839910fe14bc10d87590e221ccc07a80c709d50c76043814b0a92252c0fe831d0c32092c477870e8a930e640a5c75d02950b9639682e48a5310443688973004e2a1453487cb04bd131e69e817f10a2009c88892970049052e0fc814a801f16cc4288027114a1d1400788b483731d0434581b882ff2cec593817f0ae62d12229c85125ba097c0b2896e881f29741a1892a82971dec0a5415990a2229c3a288690fde0562018c6d1101606f4453886908a61d143f7840f098e14a44db8b5d165e29dc30b901f0e420bdc01845299f6e26cc5398a1316920e0c1668766898f29c4484880288a72a5c54a8fb71535103e5428a6912122392007c82f10961fbc0f3800f081726544cc8f531351003e11a840b001e05940178a6e88172c8c7a98b36846b2c2458693a31621079e5428a871ea62a420dcc85116ba2cbc54d8b1f16ae29dc0f484a703cd05660f4854902b206e20f4c9b7153619b453b8235168105667db8159130106e62a481b9203e26ba0bfc81702fd06e62a4901f02b32a5453887b31675052e043814b03d207f40dc81590446206472c4159837207f43af81588473203420780250a7e1f5a0dcc1fd101607a40a582f9037a1d7c8af90b7004a001c32d921710a216f44bc8877152a26bc4a38b5703722d120f4c1fd02d71d7c1f2800704710566368880b037a21443e4880d081e07a40ac414b82d6052c0fe880b037a1d7c205440f928e25d4471440b804a001c32d853f249a2eb48af88e30fae20320b5c14b03fa202c0de875f22be0094003865b10a2485c4bc88a510ce07bc1d8864f0a2a0d0c3ca414b83fa202c0de875f113e237c4bd814b0a7244bc205414b8ebe07f440581bd03de052c2fb81388297237c38c889f12f6214490b887702d616fc06986ad029508e60e580250cb614f4100840f0472364a207c65b0a7a0804682440b804a196c5d687d6837314a43e0417b8da221544538b1b162e4b0458f40b3a5fa060a043c771010d02862408790810f07bc0fe817b10f6028424985d5010e0bec0bd887b03de028424980b306d219e477140a1814205ec04381fd03f21ddc20540b3810e02cc43d82fb098e07bc0fc8e551c52124c39781fd06d2096406988f90fc61d8420740b3810e07bc72a84c705f607e4069807103fa1cac3bd872f0ebe0d943ae88130ea2230c4ad84530a2a06e405944c7810e0bec72a836904b207e406981fd01420f2446a817b11f2103c3b085910a6e444447e440f8da223548f185991186131c4538b65192228420bdc1fd014207e42cc88c3004a1d743af840e8143021c4a58e54810f021c050887b05f21eec2ca839902f607f433588192562086400e481985f2067c48b417b814221ec0fc80870f760e6403880d30b2a06f40fe892f079223542cc901702f51eee3dd831d10491eee050861903f206f42ca91e30a4e14ec0fe83c911aa166441280d307ca35cc0d1875596122c6c1e98ab48b2b252c4124157960e15bc4dc4087810e028443d81fd02ae2512297c87b05f21f1419c4157904a055c050887b010e1ccc17c81f9125e1e3407a87c50436032c275cffb1546165428943538e361f2c5c4415782ae028443d808709ee07e40de92211cb2034c03881fd06a61d840e5881882972a5c4d9814b16790d4e91086c104c2001c32d852f0396114c0dc8d0a82af028443d808705f20e6485b80e907a9021e050808703fa07e491081bd09d60d4c3b0922116b2260c4328895037a098400381570eaa11143dd44eb96b22a3c14f84eb077a2c1a14fcb0715b20a7c5af4353961e055e5478b590e322612043c82501a6021c05081f903fa2a3c0de859923c6055c8f186d1151e1d844438809222220a442c885511620d4c8d18b1090534444414482581420e620abc6d1000e229c0ab8869287e407c5ac42718e323bca043c0a103f207f40de839901a601c407780870b321d8440485910396114c29e82010372340a043c0a1073221ec07780e907aa07e40fe81ef0cb61d64138808726764b6a3acc219043609c21ccce5910f502860fc875d014105ee0e5924d0a7e114c0dc8cee818718e406140a1904a2184050915f12e61d7c58789ff037a05ec17c90b70b7a07f41cc8025000e1c643ac888727ba22545828af515fe053c581486182f607f4409875f037a009405082f9081e42dc2e985f71cb1209e17f831282f705ec412c1fd10261d7c0de8025081f0f2424c8989000e196c4588ba11afa36a445c89b7081e2c120bdc75f01420bb48af81fd004a204c0de80070cb625e446f8b0f10a222a47588549053e2c1457a928d126502863ae80a081b32a5c5438a83152a2a6c54882cf150900f65958b1b15fe00f45a440a181420364077875f03fa05ea2a4ca9713662cf42a48a72898f22d4453883310d2179438285bf098e2c6a40bca95070629c21ccca67037a2bec5aa8a95135e2cec3ea816508320e62401cb55152a29c48378a108fab23745aa40d99cb21d7c0fe80d9120605ea3c4cb2b1636145c5a4417b8792009488885370932200a06cc1fd0c9a1d74050878910a207e40fe8599161e06f4003802501b2383443b83bd0b7e2bfa06ccafb152a) (ReplayFast.packedGroup 6 0xc6368801703ce202c013815900621ce4114c9c7068229720f3c8bb0da208a440980711312036439c88a710d20c9c0f38b1f10a62d5a193c9d113c227344ec89dd13b60b3c4e9431d93da29a453182c50ffd002e0058a9b14ee2c7c17b871b0639002e168834113da29cc52e800b14e90bfe28b8a6e83cf0b4417f866905ce079c36183410a2e29a217fc0b105ce0b44334834103ce29745348a63036e1ce43f64243848626f2106c20d13c10aa64ec89d30a2e274214cc9db13a6271c4e689d1094e1ce45774287868229ba11ac77313be26f401386890469079e5058a6f1692079c57a425593ae27644ed895313a6147438c824b836e1942121c9d712a6158c4eb89df12a6274c4e089c70552273211cc34114e908d64ef89d11382271c12d871b04bd07f624c880503f908364ef89dd137a271c313800a83fb0b446ae81f98c924bea0f7c517133107ae1a08a7683cf083402d8c20833b29a41a089d08273047c40040b192ba280c3468a18810f24a400bc087002e0bec058821f23d23964063829881631dc443d877b0162209c0fc801705f6021c3bd872903d6173c06482988163021c43d8729002e0bec41380b1033a04e40f784dc8273005c043887b0e520bec41380b1033a1c5c07280f1097102c60fc8827010e21ec39480b10272067c00b82fb1c52021c43d8729104e02c409c819f002e173c3f84139802e0bec04380e90ef102c6413808710f61ca400b82fb0162067c6ff87170b9e07e471440b1810e005c17d860310f5005e05880170f1e021a058c087002e02c409c84b3104e03841ee843e827302c443d801710a204e480c8e4b03f207f4178875f03ce2344368875d00422c0440188a50e8a219c3f788e5046a0c7209cc5b310a221ec0fc81fd12b21d7490b880b02721b44452874510ce1fbc0f481e7024e14a411ac54714a2190c23041e7802e021c2e782ff010e45cc14c413981620bb400b40b190f6005c8af81f90ee225640f3813907ba02c209cc771027225640fc81e783fa21ec3ae880b10a2234411c413983fa07e443d80170ebe151c3ae81390ee2202c4688851242e049c38c87450fde07a432182430a5a0edc88e4139802e021c17f8404816321ec00b8087095a03a44d384e0807f190c3e14017810e005c43d821f0a3e0be48f487310161005e01f82f90272005c043821f0e52176c0f785b8827300fc17c8087043e1e2a058c0b1066900fe3b881f90eba04e401f8b0112e60a1c01385b303fa1b4440185290da2229441791110a8e0efc71788b70f8504e600b813901de400c2739006834b26d42b48b4a824f26bc5ab8a110faa2d1454a8a71036e0b340934139802e0a1c09c80e907ba092a00bc087002e069428f887a834b005c4288287010e1ca40d281f905f2087c8f48e5d147e23440fe85db242e095419386d108220ca445288a901a620bc421840b03ce444411a43299cb2069212ac01709ee06963b881f9034a0a1c3ae803f160207f429485b3098d06961ee8e45002d00fe4828086802f021c00b81a510f5005e043803f06520be410f91e904aa005c3e243298ee20a1c01f92a30e361d7444f802110a216cc19482430d061d1445487ef108607e41a1403f810e00fc17c821f1286095201fc2870eba00fc143832903fa07e442892170486227c34185b311be1c6445488430e8a1fbc1a1c1b1081e096c90b83992232114c5378ecb14d50ca604381f912090a1e04389590e62087c2888286864f173c25c8326850f256404381a58e620be410f833523d202c60d280b08497021c0f784e08487234c4a6417b921a0f620b6c48503c905ae3478898829706dc09340878ee205ac0f7817b092607f42ea814b02d647240f782fb02f6124c72c816d01a607f40fc80870bee0f543c6892f0236116c121824706d20d947f982590cf238dc1c4824b091e1bd2125c7c911f21b44461880b1436254445a8745114e20cc3e98869050e01641258b650bd2208a125c3ad089905ee3b8814b03f20bec716814b0eee05ac0bd80870ec207bc72c85f722221d74125417b8ee2052c0fc82fb1c5a052c0b591c903fa07e40f78e5905f6021c2fb87770da2230c40580d301ea032c1b48ff304b223e43e48a1b02f620fc6e3416b90f61d740b5887b02960bec80c875f065248e20b5c1f902961ddc0fe816b10f6052c1a182fb0f360a621d8c4b312cd0d0e0b5887b010e088c1a1873707310d0e0b5887b03fa174c043875f004e088c368880b11862294433882f0762152406992a306860e648418a6e8ba721ec0b5872b02960bec256905705f612b44b385d30bee3952306d1030d0a45ea2f5cb1d0ada26d22d8c9b70ad22d322cac95f0ad2282a0b5c16b0652152672a814a8a5f008489788b510aa20f4534893516122c4471a8b0c82d7052c3bb81fd02d621ea080c71b16f2040449a44eb8d061a643cb439994da0d0c49c431d953628643368b4d267e2d820a5c771029621ec18e839903fa25121ccc14b10f60c7427581f9125e16c218ec4eb063a052c0fc839903de07f43b09111084614ba11ac855046914be30c841111450e66275831d029621ec04385490ec2444449e824b8496072c29c85911012247c6814353a6e62b6218ec14b10f607e40de82f90c320c7458086c104c214bc399860d0b2a0d4c0f781fd122e1f241cc4595863a)) (q (ReplayFast.packedGroup 6 0x2efc10640d585ce277c15489bd138e189c08240878ebe14da01ec6bb0d72025a005c00b0f62021a005c75d0015003e40681af001e19144a989d113b2248c29289d91246275c0d987a6801f26bc5a28b3b162e152c4a3400b8016005c318400b807a005c005800f01b218344b985b30ebe08a406a86d1004e06d43a287ef02020d045388645250504068af81ee81b3173c35980d925cd00f6093800f0016005c01e814b0ebe05640ff82d112e62c04334810106821c6c5378a6124b213e20acc5c921ee0c44900414b807a049c005872b0ebe07fc1688973002e052c33483410639052e00b82e7161e417c4b985b3095a124424c88051a4e2e344438745116a403c44a87ef1042192436e88cf15a6261c4fc8ac90cce0d5a01ec0170ebe07fc01e4127801e1724005872b002e1acc06c81610c66049c0ff824d27a1049e2e7872b00a213f421e40d98d664f24a09400f802e18c4005800f0ebe052c00b81ff117616cc06c89730c1a19cc38c81270369052e8af9216824f09b445340d98016003c06c875f0b66005c11181ff242e19cc38c868b02b10366007801701b207fc16885b3117622441a08a5d12de298c53887390ade1c6480784830ebe29ba06cc00f0016005c4e089cd03fe254c2b789c70e7216cc4ed87190b023ac48af8126801f005c007875f01b2286453b8a9b13c211a45b082c50ff9036600b800f0ebe00f4580936f04720d0411f8a72801f005c007863081ab005c1768928801f005c3af803d0016003c111936f059221440d8921701aa24a4334834105da06740db8a7314ba29b438d863f0952062c18b88990ae20b5a007c75f161e005c01e80d5037a0b44007834114d229cc52e8a6f14c61c6c31f87391029003e00b875f007a0b9c005800f0cba07f206ac68f26dd00f617389bd13b227044e389530c4e1a3c1c18569036e0c5c5be8189171500c620b8ed8801f172c4ab400b8eba16cc3af814b004e03640058017001e0354306803103d625cc00b81b5004e0d0401e8a7081ab1b4401385cf0d6619f487a82592792035446283d90c6a08a439c825f14ee1ce4168825f201e29bc2418a62801f07fc007414b850e003a06cc5b30016003c06c81ff0c1a1d7c00b81e7035e052c38c8851242e1d143f781e90c8a07be4e0812712a5079e005800f01b21d7c0ff814b242e005c94181b58472277a0d7c9c71536191454a417f82fe26842b0898e82ff15bc2b18aec824f1ecc4eb40d98e52005c2e786b30cfa4f24a1440318da225cc4ef89c1138e274c4e889db0b820bdc789400f8eba00c40058729002e1d7c007823503d62c0400b823512e6009c17381bd01b24dbc1648239007a049c2e481af0c6a192431593c902fd06be00b823526de0b243618b01125225cc01382e7037a444429b8b910e8a22d480787ef106611f440288e521d606341db845101a63aec8f8816281b308d417386971b960364324936f047a05fe888853715a62a04082c25b1a510366580823512e606f4334936f05921b6c44a87e711cd0356154829880631d74018403d8b82191443b403180161ca400b8031006b0a2c2e483dd0c8100c63af8031160225cc0de8017242e24a401a803d024e1c644548eb103d200944b981bd26de191438c88a710d20b248079101119100f65808017125200d41738973037a1d5c4bf82d1242e12644028b8d201e22a4324884315022b0c564898727462ae201ac973002e079c3ab82550a8d00c63ae800f80161acc394817b001e005c330400f852a3fa2005c75d001e25cc2d982430016005c3af8027006207fc368860d1176221c44a834114e629d453b82d10fe500c6018897313be27744e089c713a627444f085c305ee129c38d8034801f1d74005817f0ebe090c00b81ff0da222ec01880d9007a035400782fd14d1003e3af81b905ee185c3458739004e0414007837303dd041630b868b0e72009c58d82ff1329035688b8b16807b036439c8031001605fc3af8243004e005c0ff88bb007a29c4539896f14ee16fc1b9808d8d1621da01ec75f002e06e417b8739004e22ec3688327118a0c4c06a803d001e0dcc4d4899913660b3c4c7403d96ba2cbc107808c801f229c4528869105e00f42df855b020a003a06ac8c50e722d1447d89af16a22c9c47f8b5715f60dcc253848320d645f4849818d1b9a403c1dc83c3035e06d42ba80d50b8e0b0c3b44313918a1ce40138b1b132a2c5c17fc5bf06e621da06cc00b02fe1d7c12181ff01b206e62148ff30aae1c443a690f482ff090c005875f0eba07fc0dc817e83df07bc4d442fd85fe29aa0dcc6d1131616cc0dc81588487090c17e872e850f07cc39741b1850e27620a5c0170ce500c60188a6b0e4229ca018c7230e4a2caa005c3dd0015003e2538ae480171d740058243037a1d7c018400b8486003c3af83130eba002a080cb11150a29a43e5814a8017005c08081b1001608d211fc63f047d06c62e581b08203005c06980b1004e06f43618101068229a452e8a6f0e3641fc7a941018552271c08089d0836310a401581dd0ff1040639c818c801f1d743af831301a6090c08086d11016003a080c3130202048e07082828203090c3af81bd0626034c0918539225e06c444f885102021a3c2974243862603bc043423f85921a6436d8895112e22044398175047e29720f3c1bd0485) (q (ReplayFast.packedGroup 6 0x3c620b1c207015f0c0c12f40a3815e028c7ce800c81030204922401b82b2128c85382990801006629a861504320c0c00d8731064e0c7430e831323d20aec08983ad03ba094c00c8163038e08fc3af81459c5a0e5a00cc5350032051422585bb0ebe3a92007c00f27d50dce398821f0cae02ac2ed84428573195c9d941db8bae082405b8535079a134426c871508aa076c0ee930906320da408983db0ec21344388870d0572196c12b81351d910ae615d84f4816f070c076870905710136773804d016e114208ec45b02390d0e4198420864f1cc429a861d2432088430a42b388e20f7a153c4d10da61362059d09d00be086c159930a80bf07b420f81ed0eba019c059805f0039091e1538e4b079e43cc21d8990823b0e5c55180930239032e17c87310f8a510c8f480cb0c1e1c5a0dfc21f0e660c9a067c0cf06861d8c376858e819f019c3d080ed204206fc1a180cf05c242740f6824708c60fd40878fdf06650d0e396875d0cb60cf610f8326865303b43da43278bb6118a15dc095057644a218ec21f0fca4c2418186ca862712bc3dc431182ee0074071857a85ff43cc23e82fd874a1b7a176c38b1a1d0b5e00d830304324d32168c26521390b2610381dd1dbd0b1e0ee8206842710a42c28587089a019404b821309c90b0e1ea82951e920e5215bc9130cf50ac60058762855706e43b140819fe61c4404042a9914a46e443b4275812a109c13a8299884e11bc2254295876619f2143c67d020b19ec8c78104810310a487a93f90eea0202141c73906de221a136c5bf0ba109a62148213006d097e10c92b084ab0e9c2d6424d8e0a080a0aec11725623fc40ae82b704321adc55190d30a15057608b92b11fe2057415b92fc84931cb4359821f02b1090e2e78436847f165c33e42399c960ac211bc3c70b99027604e8660846b1a3484942318e6e3e52114c7191cf5089e2b58488844b172434f40b58a3602d20f5c1eb1e79083e38c8230841b1cdc2be420386e60aaa0cac739032903ae32180ea8077472401d41fda59a45620f9c39104364c2a0dac3a9217a06d2068c30101be043c6de80d080f701ec9408697274d06d621a864083670f4c61f41a18e2e19d4269419fa026400c22a853c82cf1d8432f40f9819203e209cd0d30a1d04c63998add1ff503fe2b3900e81eb09bc1fa40e9885243d4124847b0aad0386214802b04d213242ac40d9896a1cac97c896681ab10a487a82490d9211bc2d040cf9e4a061a007ce050d4d002e00780e9001e1d7400580cf0e5a0be400b80d501c206cc0d083c504420a0c19c86610a010356067800b001e397439682f901aa06cc072816704424d3206ac00f0016033c17c80d501ca03c406c40d58016003c3af8e5d0e5a0be400b93c501aa48ac1c98f19067903a60f981a10365038600580cf0e5a0be425a80f481b312e41e240cf80161cb417c8017019e0e2c7e390670669033e00781b301c21d7c00780d50016397439682f9002e3c6419a8393019e3cb49e18182819f035400b8f190eba033c32e80d881c307cc0d040d5801e06cc0728282819f002c00780cf05f2005c300872d1e32089409c40cf8ebe397439682f9002e07dc2e5801d0d8a1c5c07280cf067a0e4c91540878dae189a007c00b2392003a029c0172691003e3ae800e806b0eec71e400f8016003c2d1800f01d200d400580bf0442005c101800b05f203a401a8793204900d6074800b001e03fc01a8e5903e603840b3403581d2002c00780350442108a01ac01700160be4007872d0bb603a402983d9066a38ac07f803505ce1d7c04380d5177e0f9c1da408781d2002c39680ff006a021a029c0170cc2002c07480ff05f2014c8124035802e00d207fc00f01fe168c00540ff81d2003c005872d036603bc6ff82f901eb40940f540e98016003c00b93490016003c396801701d2399c0ed869d021e0072074c00b001e1cb400b85db036603a432e88bb07d6002c39682f9067205140a3814901de005c1738bbf0ebe0aa446040e980161cb400785db0505003e00791c90015003e3ae819f00160be407480ff044212840d98001036a1cb400b81fd0da21c1c07a861f0f8a16f430791a120721d7c2b8858b0a2a072c007898b151604c4325893f08d621dc338909083fb08842fb41b58e5a0be42e4879f0e0d03fe074800b002e067c0ed8e6701fd067e074800b0e5a0be419c811b0f8a063e256846481d31d740d9800b0e5a0be400b80e9031e1c1c3e285c923d200043af8539225e0f3c0da419d8c8a44020c7c00b036603a40cf872d05f2005c0ce8227268e02440c78336833b06cc00b800b0e5a0be40ce80cb018e08da0cec00b0e5a0be49a640e9850e002c17c81b3033a1cb407487110bee08842d240e9833a002c0d980e905f20f120cec1fd00160ebc0d9872d03d6005c266804f033907f60d981ef81d20a0a0f5c0171e9d07a62b684c083cf1acc0b041b5804a008c33087f4810b021491941b39cb2002a0d8ce071e7219fa0d7c53109a9067632f8135804a0fb46f081350049062e4a989cd00b626f20c4c751072905662e79428829710a43a3412795f62cec20c8b54820b109c04b400b802e041400582c71251002e0a5800b05f60da40ac81dd024d056600b94110015052e0828017024624a2093c2fb1c51041672a800a82030bec1b440d985ce) (ReplayFast.packedGroup 6 0x41c5a789550e32485c47c85d7082222d442f88a70f9e21a44048b63143640bc1db84d912c2145402c85a907560a22083c133020e077c0bb410780da00e4830809b024904164a08107020904ce04d806d02661c440bb821903ba4c2418c867d02263cba099c03920c2049626b84d3076e145400b8809242e23e404080c592aa1c6445a820710be06ac72089b8813700a43b1806d007241840628125070a026c2eb84110e32005c4aa926d114e21a407180d3095e007410c8133202605240aa80c3066618d416e892c8267175c20883b713050496257801712aa16548fc8ff3034a026c2e0873f095e156424b841705ea096c9069188818b12bc014806d0072418400b89550e32175c80183b71fe6026c208926d130a16548fc81a5092e0314817409b9106007410c86bd0135031606289b881fb122c06a40c1802e17ea052c35316bd00e600b81410ec6195c037812509ae0f5c055402980da029400b89550bae16645878025007200a4097875d043e500c587872d0bae166400b8955018203f410e81ea825f02bc22a40fd8bae00942cc80170e3204cc1de82490a5a175c1548970818347fc89f81490ea20cca014c5d70b32005c0148955161e175c01280398eba00e203acae507a62bfa01cc5d70932001c32d813908122eaa014c75d2806087c06088510bae00945878599002e255438c88a7114a22a43e787db1d6203f431a88070c8600e409789b714ae01d401440fd843e03042eb80250b32005c4aa871901fa08440d78132842303f400b89552806087c06088510e322c3c2eb8599116a217c4538869004a0ef490e90f104a504ce5728b0515ea2bb440281e481fb175c1e640c1864a10bc06083e10265030e38c88a710d2407c14c8a4e814b01b42eb8599002e1d8c07e81250186084483080a481872c3c01689b9169e286c58380c316bd08462578b0f12aa1c642eb88b510be04e40d583cd202614545af86390f5e261a09cc20711120e22092c0e30282195c22180aa81fb175c2cc806d002e03f410880a5015e12b429886e50271029658789550e3223e405281251111029656880a51691094e4af8a0b14061a944fc42118bae193207ecb0f0bae166400b89550282084440483cd01f90846398839881fb1c6480188f9114a20ec0d784d709b2129403785150c6a245407e42078e32094c83b8a12813712bc40d406d80da03b4800809a830f07b430a409b80da03b42eb81ed079a137a036c5d700da026c3ae880a813701b4040c693143501b672580170bae01b431a925f01021cb404d8211004a18e42fd81eb030e01bc39b8a13165615cc103409b802e497c72585d70722026c10ec6350e32175c012806f0c7206ac052cb3d15fe2cac23f81e4810301b472585d71c9a02044fc88070c720292040c211002e497c0768e4b0252020440488f9040e061a108ce4b25760dcc0d5420781da18d472587190aba229c84788a910d221644218b350352105c0e984d90a2a0ba20e9c0170bae0edc1eb82070156077434089828103005c11685d7200e400c04085fb058e14541db83d7040e1c7c39891570056074c10c898310c63ac441b8b63075e084452c41ab86fe2b220c3ce4b1586190c31c8b4106e62cf2092c63915b1026e07683cd09ad01b600b87190bae026c396802524be01b450581250bf62822092ce4b140e147439b855d095615cc0f288a5090a20ec50c8e5b014b0dcc509406d8136472404d85d701da01b439681eb0e2a248417280a50772175c00b85fb10a212c492f83b728ee179c984886307023ac407a81251522290c7ad8b4a824b005c92f855d1c1903d65468a3d1eb62cfa052cbc90e2203b4052867d084e00f41fb8065030d026e50d80ed00da392c00b85d70136164410e92450356049438884b105c61d8c143806501ea1032143c18708a20704373828685c703b41ca82c9070e109c22486f0824b03b400b84d707ae1d8c07a82c91282375c22482e30249087604d83930e2a1c3400b876b01da08741dcc4d902ee08643178180876b1c54388870d043e370c3f282bb271d0876547821c876712c4388820728ee0b240ee93090632109c33e932908050e4e54780170ed603b426b821d876e45bc7064125808e4a2204dc0ed00da392c0948017045a175c8039003095e020428a83b70752026c1b988f7072600740e9821903ba04942fd8a590bce1c7c10e886310723ac41d78b6304232a745988b5f26460d4c10893531a1a3b3427843af8ae244fa1c9c10f0c15026e076806d0102400c00b85d70bf60b1c1eb87310056196c360826126463502036c393075e1d7416d801724be03b403684d309b212c41db801d1c1a07747e3885080db0b6c0768e4b0bae0f34012849904721c5449083b30cb60f94036809a87674a0ca01885117923834a0783bd16050ebe1c9872d0733005c2eb85fa84a71c641299077149d0aa64b982a8872703b472580170bae497c1c8880905b623e483488771c1a20e437f87050b7e0edc11c84d90a2a03f41c4439181da193207ecdc301fa13b4598438995a20ef457f4327864e2d344028db6864f159c554922d16090c765a78567160d064e0c982988627087c8f442a984a6294a0b8c1711d950a6638c82a884bf47a4063934c84a71a4c977421d90ca08748fd90f0847f1cc410f86570d4502fe05f81c7802e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e61ba8a5882e711f491f416d81fa053a049d0a704ea1004251401b803600ec0028092811b18dc2df808c828f129c186818c8127175c0a3809302a21a2c2eb8007163616fc590822f0696008442888768127051c2eb80070cb60edc0a891110a6e2c4455a8b0916360f4c24287f71b26377c6ce401b843e00ec04980050036045c98592b126fa370c9cc82f1037e051c1c087310e324f440b683bf15922a044fc856520b6090c569416d8d161c645888ab5140a2a142428643059a1ce4807928f004200ac58e401b80760edc04980050bae051c00d8151877e151a00dc21f0e62006c01c8a0480371c6455a8b1116121a2c24281e5161a190c6dc889510ca41a4880802700362c720a3d2e5163d05162df863921d604be41888690bc5041641984c48187045c27991d90a1e381c15b403b800a005c01d8105020e030c081412d820e1d0c1ba80f521d628ea081c3751485030e00b8375018628b204fc7190f12023e1a787010e0638ec2f2403b8126001400b85d7025e00ec32d8007013e023c5a4809502060654548834b169d040e010822f169d02565a48ac90a6e44440a28b24811f1a2c2b2808f012a040c8d2409f8d1628e45888ab516361214096809f142a218c4328b210d3228147588895163a1b7c055839f150a06549a98215004100ee0978093000a00ec0a392bb02822b240a881e3169609245a74151a2222c94398821f0bb6175c01381511416019c067831f0bb9054634584a7059a43c4435886d10661f4c26291fd0511051e34580050e32159404788a7114a21a441784bd02824442047c7010e0600b42108643011d00ee3458b11156a12143218a15140a06fc55a8b110e32175c58481e5161a00ec2968b1d04d209241da8ff28077444429b821f004e019c0678d9d07ce0c7c78e803b0c5a3cbc14e412f8126001400b85d714ae2d3458f8ad70aca148c097865b000e2d742968b610272202c0a38b65069607cc1118a9b048e2d044db912b02ca036c41a87ab02f1051e5ae8b4d15ae2c7c2918537165e05161e983e51b2504e62918565026643ec09ac703068621aa097cb4d15ae001458f85230aca175c0978133101618340df824916c904ce38c834e825f1ce45b29403153504961ba83a514861414518411586ea293a083c375147104161ba8a5681fb224c09e40c38e861214854852310b20952049c4990bae00141e4801711aa4db434880c501fa087c061809326fa1df44788a1f020a0dd492a41058c86401444a82fc818714dc8888d7a8127175c00288d5079212640628b9d26da1a4438c88a5105e229c43480fd01261454706834f282e030a07ec65b000e35f207aca43217228e204ac719114e2294434882f018604b404a40c3897a2c7a04ac4bd1635024e24c83c9028200a646a9111018a35ea00cc72d05d9001601487610052001429a8186800b00a4083875f0bae4b8400c85350c2a086408283a901a6005c92f880b000e196c0ee81e1022a095c023815107b60a9c1998319076e179c50d88631d6203f447c80c301ea02540498005028903d61c08f490c4a19f4130843301ea333c2a18d9a81fb109407e8f4904c222fa08ac5350c2a4b8410c85d70032078400380af020a0afc127811503fa3e7417593092676134413083b7228e2d9208ac2bf0bae196c0038535095e109407e90131bc609841db8da5228e2f7c1fc8ad6803314d430a80af0031041e014875f0052041c970801724be175c4058535000e47fc0bf88f90271041e00b814103b504163af853521164c4c97080170bae041430a8019000e196c10c8319261207740898a1b020e095c75d81150d8209846248d4104fe359208ac7110d9e0eca083d3130e2a1c441568ec9000a38b2082c5d7022903164028b4d0f8e2b5a060c0e308c502ae180838b1f9d026e4dc8569169d00a6014806f83da0c42036c3011fd900e6398833c805300a43ae85d7005201b400b89551016026c0698039242e01bc003865b0156489c06140ab81c61cb4245801d0606086419c87170292051c266813480df175c01c921701a6202c00b8955280604bc4828851015601bc31a92830532294a055c72d03d5026e01485d710160094036801712aa1c6401c92170136489c45388690156001c941928516b502ae03680290136175c01c92170096202c012872d002e255438c821f0bb6110c0558635109e4a0c5a58b2d02da2cfa04dd1c9009609242eb80070072485c405801712aa214410383b709ae1c44188821926121d3c0ee867c80731cb40604029805201b400b89550e32175c01c90610ec6026c2c888f9242e041c06980c50822229c43481050392004c1db82070c6a074a082d21711f2255438c85d7082222943ed8a5904762a72062c10701c6034c3b1802900da00e4830809b101223e424580c5052a1aac22a9217002e25542eb82190d7a0b240828457082e011c12b863501861a4c4af8a0b13f2281c50481b70a3a04fa062c10701c6026c014876300da007410c80c526120c640ee932902261032062c0e3003a08642458039018a13440a48333265201a422886ed0de64c3a062c219002e034c8308809242e23e42c885d7076e133c0ee82c90cfa112437486e104ae0544062869312be282c4fc8a070a3a05ca062c955018603140d58b310a3a2b62083c02900da00e4830809b002e) (ReplayFast.packedGroup 6 0xdbc3a28e0d0fc20f044e685af2041011e02a8005146a477485f8569008e045445080ab2506466208ac005230e1a2c0b1800523ba0522023c005146a461c0238005217e477408a81638e7205761a289c6822b02cc1a2868b0e3215a44438859000a271c08a89d7095e15a43d785152026401c1db80e3032a1ee44ee41158ad21c6434588b510960594765932f0a6204520acc005114105464ec856912a505362b28bc28293009c14c8bc3068a036c4a9414593b215944e8413981b62742092c73126ba37249d9406d80da28b2090c52b201d045634581931c1d02ce00290c2812302ac3cc406d877e42a4242880f0482105202ac5d7000a0822022c4ad0642121a01fd34d1cce164c19b80910241006e46d8498800b005c00d80050eba05e2002c01b002e00fc00b80050036497c1b6849d00da03cc02a8017000a0db424e925f0c3647743a0811501661a648d98fc704b201141958881076e225417f81248267059451e412f82ca4e82096c7dd1f6d04a64668b2082172d2c2b38b02820f0224213848d0b4104165a4856715fd040e5a6855d168103465a68567160900ee1d591ac8037006c3af80d08037006c8e480d08037034400b800500361d7401d401b8206006a063c3bd05a615fa00dc0470035023e0638948808f47243b1401b811e005c002801b0166186c24d804724a612143458719093a1ce445291ed10ce407c4a440c7868e293a059c61b010218dc1a38948811f005c002861b0d16006c24d87190bae494c100865b000e14f45d691b30e5a0b5c1f184f908e9006e0818005002e031c00d8005002e00ee30d808f24a6493424e80b30e7200ec51c401b8036040e3ae80d08037006c02ad4030ec5006e00b80050036494c30d849b008e1a2c26d8005002e1c6418a848501a2015424e873923d9015624286430d1617cc38c892b124e232c39c82f51a5a22a483c900f10d23ac416a83ab073e4e848d68e4f26a61454233819704b2503c02a80f30e4e1d92068c005002e46ca023c005002e1d8c0238a430aba457c51e4047868e24fc2ae915f1271006e0028017018e011c00d818712e6005c00280f30d0a494c3ae80d081e7235c52940d1811e1c644528867105e29641a3893f042e24d200dc005008e14f432b873105ae087c470801b0039011e00b8005008e031ea0191b281874b4c49a4047802e0014929861b0c8608043458047011e127405987390f8628e2059c347093a24d439c803a811f023c1a3809f9486159451c408f927e159449a4047802e001429e873105ae05dc269801b07c603ca00dc305018e0c4a002c01b000a005c01fc75f02f1001600d875f00361d8400d809f0bae001c01f8047000a2c84047806d0165023e590856d0ad626e458381c30b3d011e00d8761013e00fc00d80050bae011c2eb880b1642023c590856d0abe26e40e1924501a210ac161409f8072027a059c5d70c1a49b48fa8e0c813f006c3b08141000a175c4058b21013e023e8fa87190bf2023a04fc00500361cc410f803f16262c848f58387021602641d6855f013215b404f80b30ada26e2059d24504264c0204fc14d029206044dc40998ad62c1a040ca570c6e293a01fc01b0ec200fc3af801a807f2b6401f8081003618642eb8007000a005c1df80990a66160c2af8e0d0c1a030c38a815c81330efc30c8b31094e456c28c80991c5e00ec4158a57153609b45ae409996621cfc1df8619094e456c52c8a9d05ea08a404ac5bf16bd02060028b20807f006c3b0801b0ebe4b8c56c8005003600fc59083bf0c3205042eb80810c1a3834598856b0ada146425383bf16ca26e45838b630386408452880d3020a21aa040c005007e2c841df8619010222cc70640818ad615b439f81410e62087c0ac8697077e001499388950e7e2d942af89b9160e1b64214877e807f006c3b0803e80bf129c28c8ff8807f006c3af85d7000a005c5908b6502c600fa023c01702c500fe59884a70c32175c56c85f914362a741df8643007623cc9478a150abe2c1c5b1847d013100ee345803e805312641e485370051006e00b801b0076040c00291dd24be011c0a080b3022a0dd492a8a2d14620e9c2bf929b24b9011e00b80050076006c083925f05c21d042eb8537222204b40238831022a21a47c0403b80361d7456c8b4f003600ec00280950102027c094863903c616fc1df852302661cec02f40b385c202ca02fc141002e0a7c52c8b6300be26e40978272826718e41df8138825302540a08b5e810302540a0803b119a47d409485bf0e32020401689f90d263bca040c129169e18e42df8017010204ca094c71916922b4450983bf0a461a4c04740cf845e008202fc2e105a2017a04fc2e1015e4db4013805f213a086c131826526a24c2a04ac5d7012a054401d409580361d7456c80050036027c52a85d70a6e4444170804716be02540a28b30812b175c9b680270aca033c0d58094808f04a411685f30e62087c32b93fd0bb6011c11f86af0d62025c1e781131a36354465882971eca332209ac067019e0c7c6c9409f800a006c01d875d013d04ce2b28207026a177a04fc17f030e2d3c8888565013e06bc01689f90d2604ca0d7c0810c7204e204fca130d26027a0c3c731043e0ae20bfd1110bae104493688cd026500ee0028a550037001401d801b002e041e08383bf07a1)) (q (ReplayFast.packedGroup 6 0x75c5cc9199073a197a006c075001902ce076817709be134c1d485ec80eb159c2b28569000a01d403c80b301e6050c375858b000a01e4399822f215a030c08d87bc81674db45878e4b177501e652589af162e0d1c725894680eb159403c80b3011e15942b38079016601d40928129020a042c08f8ae4825302f4079412596122c7458d811f8c7a05b205ec3c703e2067a03ac56500f202cc03a86350c7a3e1408283c7163501d62b2856700f202cc3ec84850d9a02f49b6849905b62c3c03a84af1b1a17bc90a40bd8aba172c2b28485017a36e444a87cd01e604fc01540f38aba00849078447078e03b40f884de817b28241c28a0481671cb400289110bf62c5a03cc56900f20062047c655249101e68d98129063a45bc08f89b8803300145ac400d890a050c396800d029a121400686cd00321a3c0588b011426049431e80790daa281a03cc3d300f21a5c0ea85710ae628240598fe680f3172c7f490f5082e488c5044019890a0034396925f00f248f452789e91b72225444b888110e6023c05e88870dee1be4520813100320d2c908820b0b96181c34c80f28263290425689e9144a05d452986c708c902f639b87390f3228f451285cb06020ec2047c07913d2121491e8db9113a217c44b88731076204452780bd14761bdc37c86fb0a3a0f4c72d85ad0826182430284ef0aee06ec1528e6e80f31214006925f0e3a04c431e808f14260b3403c86d506962d6c4b98a9704b6371a03ccb2b2392121438e851d14262a5c39c82f506a246b434b83a120b601e45ad41318e3a121492f813114260b34807873923922a5a098c71d090a003492f80bd02920c041c580190696082c0c086970d32470407985cb0261052638e925f090a05244b9900f20f21a6491441498e3a497c242814920f21ce4428822f093902f692f81791c3a121405e89730d3248a48074179890a0034396925f0b9605e4180838b00320cdc38b820b03021a5c8e08fe90aa205fa0c0d0790db21c0437e926e82ff47047f48473034d05e605e81498d2e01e205ec48520f21b6438087390dfa225c5438873231901e62e5872d02c237240a4403b890a00ec807400d8e5a497c366800523a6292c4058a11059a01e4a01821f152a1ce417a874506a2403c3f786970c6a18ac1ec800d0faa500203cc6cd000e196c8078bab173202f403c82ae82c71cc40a6c5c9043e05261b5835a82871b343b1413f84b2223a092c5150dc64c5a08fc4af023b0f1c11c41159d6e17fc751411385ea1c8425382c105960e7c14083590fd21f6c41d888d047643b42e285c701ae03742bb85750ed1041e2e590f482030edc6d340cd895e0ea40d040bf876e211442d82e8816b3fcc059c4b706b5025608d84b5023a10e2011c5cb07521902007c573027d001601185d702fe00140668052800b008c0bf85a3000a05fc01185d700160be40e3842323d2044c0f08731066a077c0a64005804605fc2d1802302fe397400782f9001600140a480ef1276078404a85d722821d8446185d71176197404382e710162e6405980d5020e19f43e483691e9221dc08a85bf152d02ce8f18e0d10ee16fc8a54055924601544a940958bae1d8445d865d010e0b9c059405593a602d44e8400f8046003c2d1817e80930d24499400f8046175c08080bf0046040472e80550c6a058c00580050bae0254398811f0286003c72a8465038e0c6435189e300921ba45df400f804e230c31a80230016001438c85d70c3204940078a1b08221d1454e87d3083a08f44f14143820213dc011410180aa0014011800b13c6191c1a48930815305e44de4095800a01542eb80a880ab008c2eb817f017e0014011817f1cba230c0b18055004e4a0c04a8101001f1cc4011800b001e2d8a04ac02302fe3974002816300aa002c04a81018846077408040959186009c30c809480ab3974461800b0bae391c30c81430e620a2c90b8809250601520a1c619118606040c38497161e485c2ca82c5028612bc7f981a4830f1864461809594361a4c04a8876830305444de888b13b905fe011800b000a4dec4f14179869224920b1c2b1004505664f08349129d02ce36080b2829b0aec1cb41499cb2008a090c73104bd04566a48d2b06aa331a059c2611ac9008e011875f02b1011e2b7940c8047011c01181588157096c39c8dc7073e416a011c0050bae1d740114091857e0c5a023c0050086011a036c345137901560078a99136a2cfc2088719049a21da023c0b3000a01540238a57137e02ac0488a3900da290a048c1151486295c72580ed0a5628ec0488567200228c2048ca570d16290c00289930dbe227442f889501220e9c2d685ab0a2a15cc8038a3c8123295c3458719110e02443b14115800a28941b687391326295c521868b0e3214ac80786df0ace157444a8a31147a21941559101233102ae0238055022a28948ee91f9000a264c52b8a430e321d8c055919903ae28b208ac047148647748fc80051326295c34587190e720482036d25500d9011e02391c902b1011e0028a35008e01540a4814d230e0d141ba868b20d221644e889c70e720a647078115097e0edc1e081ad231647449b14149800a28d402a8047016603b40a485672002462a0a4c00506ea1d8c39691870d164a0c8cc83451c96175c4e3873910ee16fc4ee86610565045638c89d1138e) (q (ReplayFast.packedGroup 6 0x9e28b85730115008e39b824a804327a43478a56802b278434789bc801b00540068008802b00345648015001a1d7456c4015801a28b4006801500421c744fc8ad70d1e0dec0118ad100da494c1a58a810daa2b4c34c85c304b61e5c83080ce804700340a09252802b0034516871d004e01b400689f915ae00b4347837b24a60b340118745002a1f4c568940304920fa454040238aba15942b3802a802b2b5c4fc82cd06f61a3c01688e911da2ae438e8023156a005454091c51b8d008e0168ad713f21c74396807515020c041c583371c3a029c01180c502fe1a5c1a8407593f20dec38e802d15ae1a3c453888511522ae439082cd05ea05d456980a700460314561900f06a212ac3324015894e145c2b28721059a0dec39c8283028e0634835889501ba035c00a84830a0a17d41a8406d801a2b62015caa9158602f455a4027801a00860028acc801b00340108b4d0eba2d3c010c00d004e4aac0068021004e1d741169186804f028c010c027000a003401085650eba27840368102804f00840068005004e27844ed81d902a1009e002800d005615942b4806d00ea001403c81d903e2009c243847480eb00640ec8b0f017a009a036cb570b62034458f80bd01ce0fca015c103241e07644884021801a01b4010800d00ea02ac3ae800d0056186c0a0822e8057003450c809500562d8403f91c9153500ae5978537163e148c50c890f121600145ab872d0b9609245ae87d907a602d48e48a9b0056031424c8d8a80571f6429183d3174a129c1bd871d012600ac1db811320d502d68c280f918f1025600680950b163f8c30d4095801a00145ab872d017a06d4011c72d004501d64f18021003202fc05a80c303b201d40a080cd03e202541808e28812b02541ad4075a49a14fc03a40cd8b960fca05ac019001a2d9432c9249003200345b280cd016a0c040f88e28819b0f940f880b504ee2cc429b9111264634c45af40b58cb202d49c640c3801a2d9205fc021003246cc0f8801d021e0ea422a860a80430034010806da396295a010c06d00420034055c75d13c101fe17a837b0e3a1a24055406d80421d7403640758186072c23a80fb18a901b6006806d0e3a28645a0837b0e6e186c03a85150a46147458f8b2f0dc6392c7f180c5016211a4a11407594320dec38e8075163e01fc1a58a9b143202fc36a8b00817f0bd41bd871d01561b545b0408b89521cdc146407f965e15cc1968b05011615cc25487211cb60f4c41c883b017e38f203aca1900ea392c5978573095601fc72d808b811e2d7203fc737107220ec422888710b625741e382e880eb1cdc50c846926d6029c582406d800a1d745ab402193c6497c8d9801900421454036911102821b941ad406d83e20c42010c8f90e3a1d8c0ec865903e2286c5a189b9036e4dac583802107520074590810f09520df4189868916be2d8c36384071012164429b83531b21008622a807e801b00341168a3500da00341168565178600340368567045a01d425790c300420d148fc811d146101d62ae822d26f101b6006822d146a01d4006822d011601b405184851482192411686cd05ce021c92f8bc3019a403c29184990e6a2e4c8cc82230a6d028e11688a08117121403a8a41001a1924116808b00db1a3c036408b8d9a021c92f900f0e6e4de203ac00d00ea08b451a4075801a192411686cd090a008486182e7010e497c036868f0116197c39880cd093201d4257920a80eb125434786df112a1f340518074819b2e3c97a40a38d1e0f1c13c828904b201640f3896081172e645cb900e80eb23e44048591172a403a036c06d13d100861168208801b00340108a34808b0114830402180ea0034366849b0042050483080cf0ec5008650582cd000a2d143668b25011e2d245a7863d07a6033429b911126da00848e4802b169604f4449808a8057172c3ec802b0852041c6ab8dc9026e028c22640cd8e5a1cfc07980c505b62c3c19380cd095e225c28a8101242903ce39681f1017a02cc90b4075801a01d451a40a7878e07c422a84de80eb0034521849b00ea05045a480a7169e1ce41a58a90814f282c521837b0d1e1c744438895093601d40578005168a18f4045816b169e2d2c34b834b03e6172c053407594161a3c1bd871d000a2d145a780750a6e444458880f32806487c28181e715222d2c17a80aa81e70b3459280f3094e1a3c1bd8b490c7a0f4c0859275020a2bd2085c735174a1f645a54105859a1a3c1bd871d20d6403c0b583b708fa1a642518b4a81e7129c347837b0e3a2cdc39b8fc30e8a49d41db87d315ea0a2402c816908a218d43c34075969e1cb45928005168a01d439b87390e6a2cdc5488b4b095e0c0427d40758e3a00145a286cd00ea2d2432a921f0e921a5c062835080eb1a3c1bd871d0e8a1f4c443889510e218f409e844516961a5c01dc5cb027e19f2006c005001a00ec2ae856713b605440a289d7139a0f1c25780e707e6485201dc00d0f061b3417390c3090a00144df89bd010e276c38e868f0076050c1a589c70e720d4480786970c6a18f44ee85c90336124a01dc9bf0e3a430c24286cd13a614740f291f30076462c24c8b8f1ab613e429b90bf095e04541db8238807712144df871d13a6147445081e523e6430c01d86350c7a1a6c4ee8bc30a6e17242538b9324e217c201dc6cd0076) (ReplayFast.packedGroup 6 0x498340fb8d1a141207cc68f1fad03ce2b3906c81db1a3407640f18d1e1a344fc80ad155103b624180fe80bf190c02f4041911e010422240e980024ab2073c71d06f61a3c45a404d817a0c2c00b804d13c103965a69183136d037600080e501ba270a072c01714420cfc52d40dd8682296a06bc1c30089035611d800114b900ce0198a56807b00f40e740d195a60f4c59640cf810e2872066c7211661032e19f800114e9030e000919a809b0d0400dc0010036287201fc03f14d901160268044817f258403491db002502f600092a8816f1d7c02140b58002299419f83411466005c4e740b38a8210ca04fc3b71321010e0008043067e027c00b8341028902c62e184ea815f461452b40ada00202b406f8092815b07fca23807305620112055c68d120d02a6000939b00162d7a050c5730aba4a92018c2590062153a04cc71d0505013600b804c812b00048f0408792de036c53440858002467451d40818102292a03cc3ff00ef01dc516800124c101de0008a61002e0d044e5407580ea28a4000833f14bd01d6000801713920d0452f405580021d74959405383fe013e000866e809b0004494404981e203b4022c001245d010e534856514dd00fe0dc8a78806f3fb4389803680732df40cc8b708037002c53c401987463fb2006c01727920da2002c0851be100060028019000200342e48232800b00040028019002e07dc03a8232800b00640008053000a000200cc00100360064091800c8037006c398800d0b92000417c80190242088401c84dd204a18842f8403980020be400d80190242003411085f707e2032a00dc001002e006c72e82f91cb2039401f872d000a0764000801b1cba4edc2938001002e006c72e800503fe4edc04382e70a76013c32f8bc71ac20f9497d83fb1aad006e00680010032005c0ff801b008a048c03885270a7602a41f2803900860122022c001001a07bc00c401b8002003400c81f7008a07fc49d800b05f2005c3e2853b009e01dc3b082e70cbe006c4f180a1177d011600b80ef0f5208dc0b3853c80870d244988937129224741e9805b187d00e64e589dd13a6062c29081b28037197c29382e7037a02a430c808702b21a3c6b081f900a9006672c8000801b00040058018801306dc9b14005802e00144ed8349128d0006000875f016100060008045001a00e404c8117044a07d42494001808a01e42e4800d003607d401c87310132025400486ef0002013405583e30796010c24c40ab8e6202cc29b404d8d0e14dc05a401b807228d403c8099008a02540068653001202ac00d918b093201345e1853725e101360fa80ed09bd006e022800d00f200e432980ab03ea026404a8067009a43cc00d8329038214dc0ad801c80f302640068045012a00e40fa807300f102ae2f78044812b02543ae80b0812b003402281f5012a011405585c90925025602280ab0b921cc404c80ad015e025205ac01d021e03240af40b180722282057c537015b011431d80ab8072026403cc7630e5a01e2051c48521c50286833934706c501e61d48078813300e486140758e2201d204ac0f900720074087815e812707d400e4079803a043c2ed9347066d01d639983a90d7e007202ec0ad0d41011601c800508d900e600681fb000a480c00681fb012600340fd803900ea0014525837508be045c5ab8b4515f6120c2b388c523a6003413d8315159a12640228079097645e445783c9173a32bc0d190a300ba40b2022c005159a292c1ba8afb08be011458b88d507922e74113407580720034002845f00ea1d8c0f9824680eb001401c845f015e121c58b8a4b23a62d5c4d780db168a26bc0db8565159a5064242936310b220b42619081094a1c0c59d8ff3013100e601c81fb001900e60029203007101be1b68375144900e600681fb000a01d401c806f0051023e2b990e2807300145ab806f001a023c24c8005159a2d140508039164e2b3432d800716a20f4c6c693c11f1e3f646d08573167501be0378093800a01d2037c00d011e01bc0498537007200145938b45159a1474003813507a62d42049d1a9001901be00291d3159a2d14593851d16ae121403785370126028c04a40938a3a196c00380931b3a0f4c9ef8d928147500c12485b5013326bc306918280df0034037808e8127024c58a4095968e26c45948a4d163212141984093935a0cc4522408f801a07ec002845e80ff0f4c01a406d805a02da023c5350dc500b607683c727e10036006875f114201fc01686eb001a1d7c006802d236614cc37280af003900b6049807f02c600343af8a59005a1d7c006402d808e003403f8b6516be2cc40168ad900da0264590406d87a618f459087bf160d00b656c8a1b24be290403683e5059a0f4c31e8b210a32025404786c104c200b46ac90d9038a3e7204acb210d1e23e45a1855f1f861d1480783b70fa605ca036cad90d1e18f404a806d24da09840b5844501fa17aa04acb3911f226e4590851906f9023e2e580e8808f00343b0800d115601fc047800d0ebe003492f807f236614d437180b700e202c438e8b6513722d7c56c8a1b014a2c1c31e82cd0902016c0238b7727be2dd2049c761001901fe002800d00eb1d7c5ac406d8b960352016c261148218645b28ad914b22cc45af8b21153a2d8c052915b0c7a129c17a85c310e900ae39b85730469)))) (q (q (ReplayFast.packedGroup 6 0xdd4454412ba2be02e2093c47f00ed0416005810482431c64283411d948625ac51293a3147504564b787251331040e3a5871682032d940ce8b6281e328343c0888681d744045ab40a7814e0112068c01b02b1014e0fd8052818f0ef403b40a385f6028a062c64300ed02e60a68100816b184c00e40a3a0320112047c31b24fd022e05c81cc80ff040c521407b80ca39840c14075860e04aa01ec3f7008900d601a861105be00f201ac063007900ce0648b0a800b1d7c002401f801604ca002c033000a00d42a0801f0086002c520872d14d200fc22e87290152170c39a872b0e5a29ac253871f0d063f1478f8a5c806b001400f81430e5202a4021800b14821cb40198a6914de298c01a8a710eba29dc0fd89ed00ea1c042e1803b14e901d6346872b0e5a29ac253871f028a3f1452e8739285d00d6395872d14d61ca405482cf08b900ce19f801e804f036c9204025877601da002c729015205a4021872b0e162ce400280251bf62c245918ae500ea0eec19184c1165a20c43ae881f0ede2cbc346863d00f500960028729015205a4021872d0e3e00945348a6f14da298c2b9807f14c1009600287290152023c012802700ee031c57640278e5202a401285bf0bae023c00f82f3001629040134025811e00143958b3902d200945868b1715c215cc39480a90e561c7c55a8755027a396c20d841710762c749c8885b1a6e2c7a012c08f000a1ca40548043004a01dc576847f07a6074431e875d16810096047801f05e600143958b390e5202a40b480430016290438f870b0e6e15cc01a8afb0066022c354867b082e04f4012408b96ae0dd411a4033824e00cc1184035803e023c2b982f3000a1cac59c8729015205a4021800b14821c7c04580a30b862c0c56980d10069028e2b9820d11ea08c2045c08f0e5202a40b4872b0a6e1f640458076811f007c002872b16721ca4054816900861c7c05a8b3715ea023c2df85c3168a2d2c3ae85370fb22b2424c80c50239023e39b82f326ae0e6a019c5bf0b862d52002c00500ee1cac00f8729015205a40058a410e5a1c7c047875d0065023e9138b39008618f40478b2514de2d2c1e982f30c45023e9138b39011e29ac59682f30229023e242811f163a023c59f403396c22d3453b8b2f1682170c179820c800b1ca405481690e56001401985370fb21d745978b4115ae2d34045c3d30e1615cc09e8417028e3642019c0050e56007c39480a9001629043968033169a29dc5978b5716820bcc2df820d15ad00ce019872b1672007c39480a902d2010c396871f0e161aa49d78537004a19ec6d98417278203ac1e980a3174a347c6ca8a6f01162d12075ca6b16462c9c17987370af1028e1e9813d1c862e9468f8b3b14da022e2fe83bf05e60e6a019c01f0e5202a40058a410e5a1cac05a8b0914d22c3458b82f30b7e009e1068024800b1cac00f8729015205a40058a410e5a009c05a8b0914d22c341798005162e16fc1068ab4800b02d45848b0d0ae61b3429b8ab50eaa1f642428d91000a362a013c72b00160214366801f0e5202a40b48043001629040198121004e2cec5a2880b142215cc1bd808a804f04840058a41008605a439480a9003e1cac59c85370fb2052c01380eb00ee28244d083d30d1e2e941be40278016497c0138077141218f41e984850d1e0b340b940278ae6009c05180f082971ca439581430fb214dc09080a902d2282c564863d07a6364c16682511aad048600580e900861ca40548033028604840fd8b3a82431ca40548169008603ae2b980a300ed00ce0758076803f1ca405481690086002c520872b148628ec51c875d017a00cc52580810d160b3c518801f13d209f4529814b147a497c013401f8e5202a4395800b1476292c00f83b7059e28c43968a1d02e205d423e90f3258220c47a9800b12d6292c345884910ba048451e826923ba1e64453417580161ca4054872b14760b3c518870b02ea20c442e8f530b5a034c0d69021036e25aa0bac68b0ede231c36c942514a5007e00f90ea8067050c0fd875d001602f451c872b1476129c39480a902d2010c520870b13d2008492f81750f3200cc835917f02d505d61668a3b148602a40218a410a6e1f64516863d07a612140b9cba5201d05c651282f70e72129c107403f807e29d20b6c00b01d105a6395911082771a3409d41638e6e158c443415f8cbe385a0adc75f01d1056600b800b13c505460058094829f1b8c3b086590d0e14f2018c5631d62210c0b280311f9100ee2b384830d1e0ddc1a888a70d2e1f3c01d410380ee289c3ce401b868208b4081801a829b002c5a141498ebe290a0a3c7530cf505160058fc50ed504e609c89be8287002c0274141946225ac02d89e8827f1a0c573413d8ae636c4255872107a6147442341378c7a01da01ecfed04d60c241b3838f007904d600b80bc82671d7405e41158b863dc408a404b8262012c02280ef021d012e0258044820b04145254131808a14c47fa80e30e56063a094c00b024b07ec02741238266289205fc01d0746099a016c7ad005a0f1c80980be824305c4804411d87a6362a07fc71901fd046e00183de822f00044b740c78c72031a07cc37701f1045631e814e82270004334410f80024aca085c00123bd041600091948207000491240038d6a000a080c00112c503fe34287a281fb) (q (ReplayFast.packedGroup 6 0x14c0988127820a030c0858419017a0dd439a8719018e3a8a031c0b3089900f604b8063007a060a01ac0d7019600d40a140d7824e035c0c1812702720bec09a4139851e0da209ac159004504c60bc80be824f01543b1412382063f0a08fc1450319047600d89e3002e043a08bc9ed00b6298a07cc13912a503be5a68db1165d02e63b68b4e811705dc0b940579156290c01789e900ae1cdc39a8a5914a61d7405e82cd011628c40a08483015f01845c7916516e5022e05080ee80af022c01789e912d6472c05e8021148650ac44a80931b72460c06280570209022e01789e912d6290c0db8021003600344aa87450f56229c40f87cf01162894518814102fa02bc08b825901f2472c09a40af948600340108171015e01f40b98417017102be521802f12aa03d42ec80ae822f290c0178955001a00840a08a31114e207c08b40af94b21d740574117801a008405c84170832294ca1886808173049c220408b92d600bc4f48955001a008439c81910e8a1fec3d58a590e720d3452181b700421d7407f80bd1462492c166828506aa0cea017c023144a1ce40068a490042296445587450fde25ac0c88859148600bc0958a3b011615c408391a2811729644558023144a1ce40068a4900421d743a287ef017a25ac0c88a43036e00bc0958859017205dc07a80930b5900be0118a2512d60594017808a80ef0fbc03b411587a601da083c51d00ed040e29180768173155405c40ef8aae02e205ac5590171028621480b8813f163405c409b896e02e203ec4b30171017e39b80a080472964011805f0b1645d404d405f94b21d7c011810300421d7405e80190f32290402f896b148603d40c3405f94b201f43af80230206010c51c875d017a006406580ad22be041451d805f00ed008e52c875f0172008c92a80b914b21d7c521875d017a027c049896b14b2008c520875f148600643cc80212305027e05c8023147212a452c807d0ebe290c2ae875d017a006406580ad020a0d7c03b402394b201f43af8a430eba006406580bd026228ec03b811f01521ca40c48a590eba02f403e875f148601dc2428019026228ec28e855d0ae6169c42c886509563f9420b80cb004204148e986430046027c858407d8032032c52c875d017a008451880ef016a474c4558a430906041c05c8419022a04c451d9223095615cc28a807d035201141db843123b9045651880cb017204f451c410794b2457c45580b514b21d7408a81070051045651d88ab148602d40828a3114b21d7405e8115147242949314115803210ba083ca310032032c20c80b9082e41ea070c1b7027502d60948a588127121403b402194b202d408a91cb017a1a2c08285cb0d1a28c401086b3012607ec0af4093822a472c05e80210d1604140708107137e0d0450e86c70125041e8e580bd0d1604140fd802081c3045408b816f239602f434581050b961a3451880210032038405c81070ebe0472083c115239602f434581050b9628e43468a310042038405c884510b2052451d8117036e42e42b990ee816b472c05e868d1462008408a868b020a006451285cb022e1d040838161016a048c12c8a5902ae213442287ef10b200bc1ae8a1d07021cb4363875f01921d6c52187b70ae203d48d14157a39602f43468a310042045434581050032045c0838a591fd2105c09180b90e7e153c7e084ab147204c451d405780ee290c28a92550a3a015c51d4115822a032a08bc96b239602f4010868d0d1628c40568104822b1a2434289e9024a041207fc0ff1486053408a8116829b010c2ae81a2822f03fc08b91d31482172c053815e822f09ec01080bd144a0dc439c8a43110e225403b923d2459045607f940f04b209ec0bd8635017a290c03b922d112a1f3444740ff817a09ec9928a2501fe36d404540ff99221faa077c5670291022e0008a1c80c31d74437800b12d605040db80610116127c60b409b88c6050a023c0db005b0c2c04a400d82ae01140b3809b001a02e43af859b021d003604d81670a6a011c0168105001a01dc0d08563133225dc255800112de0bdc0778643033d03be0658105034204544b78167013603fc1db93f101de045a023c16701361d7c0d2400d81361d840b380470136053400b82fb0002011400685350eae03bc33088e0829b053404d41a18356026a08bc33f12d5029619f8116808f055c04d875f0136068404d8761034e059c02383e5070a0292023c167008e026a0d5c75f0343405c0d340a584c21b0405281a0834f02e42b189b8834b26e42b181a3870a02e20d0c65b000e365a0abc09b0ebe055a0cfc761136d059e0008167033e15b44b6419f946e059e00d8167002e25ac2b68a3882cf254c2b689d0808f0114343804702cd06262e4809301921eda04dc09b0016067a081c4af03120c1c1ca81e1020506260c488d8833f47e4000833f01d215a44b7419d836e257a0cdc01b138d008e5218a3b12d61474011419982d227a20cbc2f505e629720cac01b137d064e2c580b880ab034402a418f803627420c5c33f14b9032e0658b62830f13e403b40cb8016032c5294181817a00840bfc68f02d105e68ba80b882ef12bc05c4175a00602e20b9c553017105c689f80b8826b04d44f04169800248120acc30b029b1d7c087414b8616043a0a2c51900ed04160828b58827b0c8c03b41338e3a) (ReplayFast.packedGroup 6 0x7fc01080ad0e7e12a47f2857100a209640388031004d01c64cc89b9096a0014022940f0222101c289405185ea1d041ac8fc9070205944cc89b9096a001402280511f7e044433b81b10a25018601c805b00ba488c34581050d06032c00a81ff004207d405685cb0d0209647e481651332124c6da896e80bb1a2c082801503fe0084056874100ba1f7c01dc1fb0075017634180cb0d1604142e584170d02096402d801503fe008401c873f10be169c2a28fc90fd21f6c0fd868b020a00540ff8021015a1d0401d405b812600e2023ca8509c6420201dc001003603e4064401582fe005201cc68f007205a400ac6cd0042005c00a40398d16041401c81ff004100e6070814a805702d404d801c804b002c07e4003808e007c02e8025009616740058003069a01bc39c80830eba126401c8a3b020e00ac01d84171c0a016c42c807d1a6d016e24185670096167440e888711362e9c5d183b700ee14f40ba815516cd00ee01280470016000c1a6806f003e01740258039147600ac0bb80b48057041c241802b08b215cc25592230dee032c69b841710b6097441d80a9022a13a201cc0470b3a1d7424c801f00ba120c2b380250096002c001834d00de1ce4041871d013203cc44a884b007203b436e8635026e031434b80a9020a1ca42e486290c5638147f480cb22a600ec09284191b6234d412d8a068077012c702817708ee05ca01cc00b00060d3403780470e72017438e80250096007c042810707561762012c00300162904041834d00de011c2ce8043003e030c04a873900f6040c01282351d4641ac2b88417094a05ca01ac73905ea083a001c00b0ebe03a400f80350246020c0058003007a25540068039114e1f3c030805d02d2029402d803a8073048c01e800300161c7401c896a80c31d7400580bd00e228c201cc59d02de1d74005871d13d202f40a0807f059a06dc0308038808f002c0ad403b859a0a2201ac00b01f61d7c01e80030eba002c01a89e9017a0504521807f059a02ba01ac75f001603a401e80a5000605a400f805d006a041402d873501961c0439e82cd07fa04643e89149104213fc1ab40358e6a032c3af803d00061d74005803a8007002c0018035150628940ae800b00de1d743af80dd1536032c0fd81050ace031c062852c806b032c02380010096002c00f80850016008c01a83750e3a020c006873512da22d4425833f14c602ac20c8db101c31d7c08540ab80161d7c07480e100fb15c40b84047800200d4005802306ea1c74041800d01961cd4093875f116a20cc002875d00ba05b4023910f022e28dc7a9896d067e29dc53580ab00fa064c2844117806a002c08b8022808f1cd401a875f02da002c01183750e3a003445a88330252011c05241298016008c51b8f53067e29ac03e819302e5049e3af808300ba05b4005802306ea01ec04a405d8016030a001c1230ebe000c1508129020a007c8a4805c8247002c07dca2500d700040c5405d820a0a8405485bf0016008c1ba800d23a6020c3ae80bd018603a424187a5114e017415f824501f50176135805d0c2201ac5c783ab16fd020e3ae800b0105048638e87450fc200040644101803200d4091810524da0484433810f002e04044f1412383fe043a090c00d16ca04844dc4117867e033a084c0c50179028e01e80a281af28e400b818e8147037c051875d0295028e06b80a301bd03de050844a81af035c0a580de81af037c0b480df014a012c0a8868f0ebe0c2c095873701ae03f41be40158036005206fc0d1009628e44b580211482015c2b88a590b12064c5218737020611e2064c30f00360bcc4e040bf8b7e09c205dc4a502ee15cc2ae81a881470c2c05e409f93d21d7c07f409780de00d492f4071a3ba25ac02b857101c100ee038871d000202f407480a5067e05a40db803b022e0b345b7810916e5020e05e868d018501ee012812280cb005c0cd403d8006000453c833f01462962014ca0b01262862001c035248a000c03a80ba800700d4922875d0006202c1ca874f0ea205840148fe880070e8c01a875f248a020c03d8417007a000c021800106ca1d3c39b80a90eba002c7f48065020900ee4f68a77007629ba041c0350016497a03dc07b006a49141b383690e261d3c33e407b806a002c92f83a3001600f4520803501ae1d7c02181a90ae21cdc0148003000249143ae92c506ca3b6c7f481050152019604692a8806702345a64029807a00140018035248a09bc8c7875d0016458c33c875b071e0d8438b80330052020a019c427012e01ec0328183030a0fdc07b402980663842001c035007a00a4005875f248a497c3ae809f101629040218737114e21a412e8005017e000c35985cf07460a541ca92c50e2e1e14064922b038236f206bc4a902a102fe4058105010611c431a88d50bcd00a601a875f248a1d7404f825d007a0284095802881770e5400e875102f1027e01a9245281e09bc359825d007a00140008a89248a173c2168e0480c7024c6dc403d8ebe00f201dc03b14c500f601a924500ea0fd201ac09f007a019c2cf80d7072a1d441c7838d006a198c04b80bb00c604c204fc03d0b3e019c0c280d70ebe4bfc06f80be807b035c1ca813502720e3c1c68053006a002c011875d024e027c01e413581ae002c09a413981ae002c011815901ae00d400580230eba))) (q (ReplayFast.packedGroup 6 0x1e00b80fb009a001402580850e6e039c42584ab1b62153c0b280070149003e1668001000a0f1c8f3844e801700342ae800780020014022806d01d1000608e81050eba00440008007001e004c00280030152002c037875d008a01348d4800d0d161ce444440138022048a007c011002e01ac3ae800b017a004400b800101520414005875d0026202c003806f03320bd439c8721000a000c08a8035008a04b42f084a501a61a6498980cb02160534445400180321ca400280030eba012c000800f00ce0c7c00e80cb0236173c359809c803b1d7c005801100de001408287190d0a007407481070092017a00ec0030ebe0014033804b02ee38241f181530a79003e0058011000a1d74082804b120a005c065800f021206643ae910110ca225402680630215003e0088159002d000600880050096000448280cb12e61d7c00580e90022005c3ae880b001a002c03781050e32041c00780c501262bdc0ce902c801f041438c800d00160044037875d1016229c43491cf01d601e4072400180061d74082875f00021a2c3068b4d08d209740838417001e0282000c105001600443af8719005e0004085833f020e297439c801e802f000c3ae800b013d0046022800b007a4774006875d020a005c065860d0e6a170400c8011076e09c200cc00b0027001402580848023004c3ae8011007a002c011801701961834082871923ba003439a88a50b820064197801d020e000400fc75d14ee061c4b7401d801600f48ee800d0eba1c645a68a6f068a00844ec4019800a002c25284d70182013a00bc00300260014005826b00ea00dc69d8455084e081426b84630892043416c82908027002c001803d23ba0034002875d020a1c64025880b00261c7c39480a900321d7c00e8515002e1cdc04288a90066045425588372531005e38580a1028e005a00ec003000a1c2c39480a90e1a002c01e91dd001a134c26880e3076e0a5405f87530e6e005a00cc10500261d74002870d1016002c01e91dd001a032c00e8735004a1342009c75d1016002c01e91dd001a041400281eb003214d4265801f0196004c20b802722d9004e001803d0025009e12c8d3a803f002c001803d001a0014025875d02ee1cdc04284b10e22477438c829500261acc20b80a9017600ca00cc00503d605dc39b84b10e221d74405800b007a477400681050e32012c00f875f0c2a09bc4548295281e1a044218697000e105c077816b0031007e00281eb02ee1cdc3ae880b001600f48ee800d020a032c00f84d9004b0edc8e7401f800a07ac0bb8003007a16dc00f808900d2004c4b48450803f000c0598012803b001429a85150eba002c01e800d020a1c64065873501e2216444a80e9017a024c2d680c51b72067200cc02920f1005e050808a80130454a1b400580aa0134004814b000a00740068009014a1c7400c86630002000c19f803f0e6e0a8c3ed8375010e035418782f11fda006433180010006002419f803f003a021c00b8005001a0c2c39b84a906ea0af405181450109005e016800981ae0074004896b002e044a004c0d106f21c6c00c801d001a0154002802f004e296400180df1476129c00f8025105a058c45580a101ea09740f483b7001204140409068804b007438d802f01be28ec25389e900ae15c43fd88392496000401280ce804f1c6c00e80570ae2037c51d88ab148603d414d4019803a003400280cb0e6a047400591dd003228e406f8a3b023e0474065801d001600644b591dd1472290401780df1476129c4f480570ae2003409f88390ff60004067801f249600960a2808e803f002c0db8148803304740058095023a002c00c84a7095204ac0424019803a006400f402187160c04065940301520bbc058401f823a002c00280cb0e6a007400691dd057a1d7c012401d800200f400f8055003a05643b1401f803a01548db801d0e3a0c2c04b8005003e1ce405b88a70f9e008400e871d0616025c0028739016e1d143f088a70f9e000c065833f004e096411d888f01a640044f6402780061ce418580970e3a229c3e78887112a503c054808d020a02b44f68137008100860018021020a02b419f822b13d9008600e80b70616025c0629282803f062c00ec01d007a0194512401d81a200744558042803b28741c1809714821ce400288a91d6236d412c801d14b2000c2cf909d035a024200ec9e9003a1d7c08e401d869a015408780ff0005006606d80a4802b006c00a8695139a005c0614015803626f400b8198800b0474002801e80231d7c080400981423fa42e58681056a03dc2278bc9007a0042002c0390b3a0024888868b020a00540fa801d096a002428a8031000a1a2c08286830196005401581ff00420114088850d0ae200642e59311032e0364056803903ea009c39f87410206101c4ca8a8504ba503c0b2841704b2471c2a64031807200242ce93028057002401c868d02062b82004c68d0012020c5834009802a1a2c0828683019607d40048027814200aa004c68b020a1a0c065801503fe008405680190072016c0138a8512ee011c41688590011009e01387e90fb61a2c082801503fe008405687410075009e01c805b00ba488c34581050d06032c00a81f503fe008405685cb003a009c4ca8b09025e4c441c18a68804f1a2c08286830196005401c81f500c2007402d805d2446) (q (ReplayFast.packedGroup 3 0x3440018001000a001c0bb8fff008a013c071835a800f00040028007002a012c004814f009d00260c08007800e000e001810e800f001c92f800900160662004c03d001a000400283c70e6e012c3ae87610526053c05c80a9019a0654090871d0266034c443883709b2216428a8009164a468c4cc400b800e497c005804d001e00140008635026e1d24054400b807a003439b88a70e3a0014000801b014e26fa003c00b000d003e1668001000a1f3c3b782891b72016423e9370800f06640008005009603ec003875d0ec22cc452c80b900e612ac38e82031371001e087925f01f6000c00b8007082e34b43e7800f0179) (ReplayFast.packedGroup 0 0x100a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36687 : (runProg 6 (evenMask 217) (s36687,get4 s36687 0) p36687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h66 h69 h77 h82 h94 h96 h97 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s36687 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R Z911 u66 66) 82),Z5265,(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,⟨Z1831,Z6906,Z1831,Z1831⟩,Z2632⟩,⟨⟨(R u7 Z317 7),Z3803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1080,(R (R (R Z5530 u60 60) u100 100) u124 124),Z1080,Z1080⟩,⟨Z2042,Z7191,Z2042,Z2042⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z503,(R (R Z4702 u60 60) u124 124),Z503,Z503⟩,⟨(R u121 Z1274 121),Z5747,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z7482,Z2230,Z2230⟩,(R u57 Z2942 57)⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),(R Z4996 u100 100),(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨Z1553,Z6333,Z1553,Z1553⟩,⟨(R Z2427 u63 63),Z7812,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5333,Z958,Z958⟩,⟨Z1895,Z6960,Z1895,Z1895⟩,Z2656⟩,⟨⟨(R u7 Z340 7),Z3837,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5655 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),Z7247,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z2849 u63 63)⟩,⟨⟨Z541,(R Z4756 u100 100),Z541,Z541⟩,⟨Z1358,(R (R (R Z5788 u60 60) u63 63) u124 124),Z1358,Z1358⟩,⟨Z2251,Z7634,Z2251,Z2251⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z739 71),(R (R Z5034 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6623,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2461,Z7846,Z2461,Z2461⟩,Z3447⟩⟩,⟨⟨⟨Z164,Z3732,Z164,Z164⟩,⟨(R u28 Z990 28),Z5399,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1948,Z7021,Z1948,Z1948⟩,Z2676⟩,⟨⟨Z387,Z3881,Z387,Z387⟩,⟨(R u32 Z1184 32),(R Z5684 u100 100),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2157,(R Z7302 u77 77),Z2157,Z2157⟩,Z2872⟩,⟨⟨(R u28 Z565 28),(R Z4888 u63 63),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5835 u60 60) u124 124),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2295,Z7687,Z2295,Z2295⟩,(R u62 Z3192 62)⟩,⟨⟨Z795,(R (R Z5100 u60 60) u124 124),Z795,Z795⟩,⟨Z1729,Z6809,Z1729,Z1729⟩,(R u57 Z2512 57),Z3519⟩⟩,⟨⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z1049,(R (R (R Z5452 u60 60) u100 100) u124 124),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z7117,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2718 u100 100) u124 124)⟩,⟨⟨Z469,(R Z4478 u100 100),Z469,Z469⟩,⟨Z1221,(R (R Z5715 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2198,Z7440,Z2198,Z2198⟩,(R u128 Z2909 128)⟩,⟨⟨(R Z597 u92 92),(R Z4940 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1484,(R (R Z5869 u60 60) u124 124),Z1484,Z1484⟩,⟨(R u62 Z2356 62),Z7728,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5190 u60 60) u124 124),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6884,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R Z2582 u18 18),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z5290 u60 60) u124 124),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1835,Z6912,Z1835,Z1835⟩,Z2637⟩,⟨⟨(R u71 Z322 71),Z3821,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1102 u18 18),Z5559,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2053,Z7198,Z2053,Z2053⟩,(R u62 Z2781 62)⟩,⟨⟨Z518,(R Z4718 u63 63),Z518,Z518⟩,⟨(R u121 Z1280 121),(R (R Z5759 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z7486,Z2236,Z2236⟩,(R u57 Z2948 57)⟩,⟨⟨Z705,Z5002,Z705,Z705⟩,⟨Z1591,Z6489,Z1591,Z1591⟩,⟨Z2433,Z7817,Z2433,Z2433⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z967,(R Z5354 u100 100),Z967,Z967⟩,⟨Z1905,Z6984,Z1905,Z1905⟩,Z2660⟩,⟨⟨(R u7 Z344 7),Z3853,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5661 u60 60) u100 100) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z7263,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2853⟩,⟨⟨Z546,(R (R Z4811 u60 60) u124 124),Z546,Z546⟩,⟨Z1381,(R Z5806 u63 63),Z1381,Z1381⟩,⟨Z2260,Z7639,Z2260,Z2260⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z751 71),(R (R Z5040 u60 60) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 Z1620 32),Z6675,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R Z2477 u64 64),Z3456⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3738,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1002,Z5405,Z1002,Z1002⟩,⟨Z1957,Z7036,Z1957,Z1957⟩,Z2685⟩,⟨⟨(R u65 Z421 65),Z4014,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1195,(R (R (R Z5691 u60 60) u100 100) u124 124),Z1195,Z1195⟩,⟨Z2162,(R Z7373 u77 77),Z2162,Z2162⟩,Z2876⟩,⟨⟨Z576,(R (R Z4896 u60 60) u124 124),Z576,Z576⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5845 u60 60) u124 124),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2316,Z7703,Z2316,Z2316⟩,(R u128 Z3243 128)⟩,⟨⟨Z806,(R Z5129 u100 100),Z806,Z806⟩,⟨(R (R Z1759 u97 97) u100 100),Z6837,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u121 Z2535 121),Z3525⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3780,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1056,(R (R Z5471 u60 60) u124 124),Z1056,Z1056⟩,⟨(R u71 Z2007 71),Z7123,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2738⟩,⟨⟨Z476,(R (R (R Z4505 u60 60) u100 100) u124 124),Z476,Z476⟩,⟨Z1231,Z5727,Z1231,Z1231⟩,⟨Z2210,Z7459,Z2210,Z2210⟩,(R u128 Z2913 128)⟩,⟨⟨Z620,Z4948,Z620,Z620⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z6029,(R (R (R Z1498 u77 77) u94 94) u125 125),(R (R (R Z1498 u77 77) u94 94) u125 125)⟩,⟨(R u62 Z2364 62),Z7774,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3319⟩,⟨⟨(R u65 Z854 65),(R (R Z5206 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6889,Z1819,Z1819⟩,Z2589,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3654,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5301 u60 60) u124 124),Z940,Z940⟩,⟨Z1839,Z6935,Z1839,Z1839⟩,Z2644⟩,⟨⟨(R u71 Z330 71),Z3825,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5570 u60 60) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2070,Z7233,Z2070,Z2070⟩,(R u62 Z2789 62)⟩,⟨⟨Z523,(R Z4726 u63 63),Z523,Z523⟩,⟨(R u82 Z1322 82),(R (R Z5772 u60 60) u124 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2240,Z7586,Z2240,Z2240⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z714 7),Z5013,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1597,Z6517,Z1597,Z1597⟩,⟨Z2448,Z7827,Z2448,Z2448⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3712,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R Z5371 u60 60) u124 124),Z976,Z976⟩,⟨(R (R Z1922 u69 69) u97 97),Z6990,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2664⟩,⟨⟨(R u71 Z364 71),Z3868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5667 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z7268,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2858⟩,⟨⟨(R u28 Z552 28),(R (R (R Z4847 u60 60) u100 100) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1387,(R (R (R Z5816 u60 60) u63 63) u124 124),Z1387,Z1387⟩,⟨Z2272,Z7669,Z2272,Z2272⟩,(R u121 Z3059 121)⟩,⟨⟨(R u32 Z770 32),(R Z5046 u63 63),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u1 Z1666 1),Z6713,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u128 Z2486 128),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3754,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1009 82),Z5412,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1976 u110 110) u118 118),Z7075,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z2691 u60 60)⟩,⟨⟨(R Z436 u77 77),(R (R Z4114 u60 60) u124 124),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u32 Z1200 32),(R (R (R Z5700 u60 60) u100 100) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7423,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z2885⟩,⟨⟨Z583,(R (R (R Z4903 u60 60) u63 63) u124 124),Z583,Z583⟩,⟨Z1455,(R (R Z5855 u60 60) u124 124),Z1455,Z1455⟩,⟨Z2332,Z7708,Z2332,Z2332⟩,(R u128 Z3247 128)⟩,⟨⟨(R Z810 u96 96),(R (R Z5155 u60 60) u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1765,Z6861,Z1765,Z1765⟩,(R u121 Z2548 121),Z3533⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3786,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1070 u69 69),(R (R Z5497 u60 60) u124 124),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2016 71),Z7140,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2744⟩,⟨⟨Z485,(R (R Z4546 u60 60) u124 124),Z485,Z485⟩,⟨Z1235,Z5732,Z1235,Z1235⟩,⟨Z2214,Z7465,Z2214,Z2214⟩,Z2923⟩,⟨⟨Z653,(R Z4967 u100 100),Z653,Z653⟩,⟨(R u62 Z1509 62),Z6057,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2401,Z7798,Z2401,Z2401⟩,Z3341⟩,⟨⟨(R u82 Z894 82),(R Z5248 u100 100),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1823,Z6894,Z1823,Z1823⟩,(R (R Z2607 u118 118) u122 122),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R (R Z5310 u60 60) u124 124),Z945,Z945⟩,⟨Z1879,Z6942,Z1879,Z1879⟩,Z2649⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5582 u60 60) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),Z7241,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2826⟩,⟨⟨Z531,Z4745,Z531,Z531⟩,⟨(R u28 Z1346 28),(R Z5778 u63 63),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2244,Z7603,Z2244,Z2244⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z722 7),(R (R Z5027 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1604 u96 96),Z6527,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2452,Z7836,Z2452,Z2452⟩,Z3441⟩⟩,⟨⟨⟨Z160,Z3718,Z160,Z160⟩,⟨Z980,(R (R Z5380 u60 60) u124 124),Z980,Z980⟩,⟨Z1928,Z7014,Z1928,Z1928⟩,Z2669⟩,⟨⟨(R u71 Z368 71),Z3876,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5678 u60 60) u100 100) u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u97 97),Z7285,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z2865⟩,⟨⟨(R u28 Z556 28),(R (R Z4881 u60 60) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R Z1391 u92 92),(R Z5822 u63 63),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2291 u124 124),Z7679,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5056 u60 60) u63 63) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1717,Z6762,Z1717,Z1717⟩,Z2498,Z3503⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1023,(R (R (R Z5417 u60 60) u63 63) u124 124),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z7081,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2705⟩,⟨⟨Z453,(R (R Z4306 u60 60) u124 124),Z453,Z453⟩,⟨Z1209,(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),Z1209,Z1209⟩,⟨(R (R Z2188 u110 110) u122 122),Z7435,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R Z2899 u64 64)⟩,⟨⟨(R Z593 u92 92),Z4926,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1469,(R (R (R Z5862 u60 60) u63 63) u124 124),Z1469,Z1469⟩,⟨(R (R (R Z2346 u77 77) u110 110) u125 125),Z7717,(R (R (R Z2346 u77 77) u110 110) u125 125),(R (R (R Z2346 u77 77) u110 110) u125 125)⟩,Z3257⟩,⟨⟨(R u1 Z827 1),(R (R Z5176 u60 60) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1788,Z6874,Z1788,Z1788⟩,Z2561,Z3564⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3795,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1075 u69 69),(R (R (R Z5508 u60 60) u63 63) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2022 71),Z7154,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2764⟩,⟨⟨(R Z491 u66 66),(R (R Z4666 u60 60) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u121 Z1265 121),Z5740,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2223,Z7472,Z2223,Z2223⟩,(R u57 Z2935 57)⟩,⟨⟨Z675,(R Z4991 u100 100),Z675,Z675⟩,⟨(R u62 (R u32 Z1516 32) 62),Z6217,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2412,Z7806,Z2412,Z2412⟩,Z3357⟩,⟨⟨(R u82 Z901 82),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1827,Z6898,Z1827,Z1827⟩,Z2620,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 (R Z913 u66 66) 82),(R (R Z5266 u60 60) u124 124),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,⟨Z1832,Z6909,Z1832,Z1832⟩,Z2633⟩,⟨⟨(R u71 Z319 71),Z3805,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1098 u18 18),(R (R Z5540 u60 60) u124 124),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2044,Z7194,Z2044,Z2044⟩,(R u62 Z2774 62)⟩,⟨⟨Z514,(R (R Z4703 u60 60) u124 124),Z514,Z514⟩,⟨(R u121 Z1276 121),(R (R Z5748 u60 60) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2233,Z7483,Z2233,Z2233⟩,(R u57 Z2943 57)⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z4997 u100 100),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u32 Z1554 32),Z6335,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2428,Z7813,Z2428,Z2428⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5337,Z961,Z961⟩,⟨Z1897,Z6971,Z1897,Z1897⟩,Z2657⟩,⟨⟨(R u7 Z341 7),Z3839,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5656 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),Z7257,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z2850 u63 63)⟩,⟨⟨Z543,(R (R Z4766 u60 60) u124 124),Z543,Z543⟩,⟨Z1359,(R (R Z5794 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2253,Z7635,Z2253,Z2253⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u32 Z1614 32),Z6633,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2463,Z7848,Z2463,Z2463⟩,Z3449⟩⟩,⟨⟨⟨Z165,Z3733,Z165,Z165⟩,⟨(R u82 Z997 82),(R (R Z5401 u60 60) u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1950,Z7029,Z1950,Z1950⟩,Z2678⟩,⟨⟨(R u1 Z389 1),(R Z3927 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1189,(R (R (R Z5685 u60 60) u100 100) u124 124),Z1189,Z1189⟩,⟨Z2159,(R Z7305 u77 77),Z2159,Z2159⟩,Z2873⟩,⟨⟨(R u28 Z566 28),Z4890,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R (R Z5837 u60 60) u63 63) u124 124),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2304,Z7698,Z2304,Z2304⟩,(R u62 Z3193 62)⟩,⟨⟨Z797,Z5108,Z797,Z797⟩,⟨Z1730,Z6816,Z1730,Z1730⟩,(R u57 Z2518 57),Z3521⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,⟨Z1051,(R (R Z5462 u60 60) u124 124),Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z7119,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2719⟩,⟨⟨Z470,(R Z4485 u100 100),Z470,Z470⟩,⟨Z1227,(R Z5716 u63 63),Z1227,Z1227⟩,⟨Z2200,Z7443,Z2200,Z2200⟩,Z2910⟩,⟨⟨(R Z598 u92 92),Z4942,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5871 u60 60) u63 63) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u62 Z2358 62),Z7729,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u128 (R (R Z3315 u96 96) u124 124) 128)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5192 u60 60) u63 63) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6885 u77 77),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R Z2584 u18 18),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z917,(R (R Z5296 u60 60) u124 124),Z917,Z917⟩,⟨Z1836,Z6916,Z1836,Z1836⟩,Z2640⟩,⟨⟨(R u71 Z327 71),Z3822,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u82 Z1103 82),Z5562,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2055,Z7200,Z2055,Z2055⟩,(R u62 Z2783 62)⟩,⟨⟨Z519,(R (R Z4721 u60 60) u124 124),Z519,Z519⟩,⟨Z1288,Z5761,Z1288,Z1288⟩,⟨Z2237,Z7488,Z2237,Z2237⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z707 7),Z5005,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1592,Z6497,Z1592,Z1592⟩,⟨Z2439,Z7823,Z2439,Z2439⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3707,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5359 u100 100),Z969,Z969⟩,⟨Z1911,Z6985,Z1911,Z1911⟩,Z2661⟩,⟨⟨(R u71 Z361 71),Z3854,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5664 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z7265,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z2854⟩,⟨⟨Z547,(R (R Z4824 u60 60) u124 124),Z547,Z547⟩,⟨Z1384,(R (R Z5809 u60 60) u124 124),Z1384,Z1384⟩,⟨Z2264,Z7641,Z2264,Z2264⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z754 u77 77),(R Z5041 u63 63),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6683,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2478 u64 64),Z3458⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3739,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1003,(R (R Z5406 u60 60) u124 124),Z1003,Z1003⟩,⟨(R (R Z1971 u110 110) u118 118),Z7042,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z2687 u60 60)⟩,⟨⟨(R u65 Z422 65),(R (R Z4041 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1196 32),(R Z5695 u100 100),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2164,(R Z7375 u77 77),Z2164,Z2164⟩,Z2877⟩,⟨⟨Z577,Z4898,Z577,Z577⟩,⟨(R (R u28 Z1418 28) u60 60),(R (R Z5848 u60 60) u124 124),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2318,Z7704,Z2318,Z2318⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z807 u96 96),(R (R (R Z5136 u60 60) u100 100) u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6856,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,(R u121 Z2538 121),Z3527⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3782,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1058,(R (R Z5479 u60 60) u124 124),Z1058,Z1058⟩,⟨(R u71 Z2010 71),Z7124,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2740⟩,⟨⟨Z478,(R (R (R Z4506 u60 60) u100 100) u124 124),Z478,Z478⟩,⟨(R Z1232 u96 96),Z5729,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2211,Z7460,Z2211,Z2211⟩,Z2914⟩,⟨⟨Z621,(R (R Z4950 u60 60) u124 124),Z621,Z621⟩,⟨(R (R Z1499 u77 77) u125 125),Z6031,(R (R Z1499 u77 77) u125 125),(R (R Z1499 u77 77) u125 125)⟩,⟨(R u62 Z2365 62),Z7777,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3322⟩,⟨⟨(R u65 Z856 65),(R Z5207 u63 63),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z6890,Z1820,Z1820⟩,(R u82 Z2590 82),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3658,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R (R Z5305 u60 60) u124 124),Z941,Z941⟩,⟨Z1843,Z6938,Z1843,Z1843⟩,Z2645⟩,⟨⟨(R u71 Z331 71),Z3826,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5573,Z1129,Z1129⟩,⟨Z2071,Z7237,Z2071,Z2071⟩,(R u62 Z2790 62)⟩,⟨⟨Z525,(R (R (R Z4730 u60 60) u63 63) u124 124),Z525,Z525⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z5773 u63 63),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2241,Z7597,Z2241,Z2241⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z716 7),Z5014,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1598,Z6519,Z1598,Z1598⟩,⟨Z2449,Z7828,Z2449,Z2449⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z5375,Z977,Z977⟩,⟨(R (R Z1923 u69 69) u97 97),Z6991,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2665⟩,⟨⟨(R u71 Z365 71),Z3873,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R Z5669 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z7271,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2862⟩,⟨⟨Z553,(R (R Z4857 u60 60) u124 124),Z553,Z553⟩,⟨(R Z1388 u92 92),Z5818,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2275,Z7672,Z2275,Z2275⟩,(R u121 Z3060 121)⟩,⟨⟨Z771,(R (R Z5049 u60 60) u124 124),Z771,Z771⟩,⟨(R u1 Z1672 1),Z6749,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2487,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3756,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1012 82),(R (R Z5413 u60 60) u124 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1977,Z7077,Z1977,Z1977⟩,Z2693⟩,⟨⟨Z440,(R (R Z4182 u60 60) u124 124),Z440,Z440⟩,⟨Z1201,(R (R (R Z5703 u60 60) u100 100) u124 124),Z1201,Z1201⟩,⟨(R (R Z2185 u110 110) u122 122),Z7429,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z2888⟩,⟨⟨Z585,(R (R Z4919 u60 60) u124 124),Z585,Z585⟩,⟨Z1458,Z5857,Z1458,Z1458⟩,⟨(R (R Z2342 u110 110) u125 125),Z7710,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3254⟩,⟨⟨Z811,(R (R Z5163 u60 60) u124 124),Z811,Z811⟩,⟨Z1773,Z6864,Z1773,Z1773⟩,(R u121 Z2551 121),Z3534⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3787,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1072 u69 69),(R (R Z5501 u60 60) u124 124),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2018 71),Z7145,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2757⟩,⟨⟨(R Z487 u66 66),(R (R Z4582 u60 60) u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u57 Z1239 57),Z5733,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z7467,Z2217,Z2217⟩,(R u128 Z2924 128)⟩,⟨⟨Z654,Z4971,Z654,Z654⟩,⟨(R u62 Z1510 62),Z6059,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2402,Z7799,Z2402,Z2402⟩,Z3351⟩,⟨⟨(R u82 Z895 82),(R Z5250 u100 100),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1824,Z6895,Z1824,Z1824⟩,Z2613,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z948,(R (R (R Z5312 u60 60) u63 63) u124 124),Z948,Z948⟩,⟨Z1885,Z6943,Z1885,Z1885⟩,Z2651⟩,⟨⟨(R u7 Z336 7),Z3830,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z5584 u60 60) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),Z7243,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z2846 u63 63)⟩,⟨⟨Z535,Z4746,Z535,Z535⟩,⟨(R u28 Z1347 28),(R (R Z5781 u60 60) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z7608,Z2246,Z2246⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z723 7),Z5029,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1605,Z6587,Z1605,Z1605⟩,⟨Z2453,Z7842,Z2453,Z2453⟩,Z3443⟩⟩,⟨⟨⟨Z161,Z3719,Z161,Z161⟩,⟨(R u28 Z987 28),(R (R Z5388 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1931,Z7015,Z1931,Z1931⟩,Z2670⟩,⟨⟨(R u71 Z369 71),Z3877,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R Z5680 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z7286,Z2136,Z2136⟩,Z2866⟩,⟨⟨(R u28 Z560 28),Z4883,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1392 u92 92),(R (R Z5826 u60 60) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7680,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u32 Z778 32),Z5057,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1723,Z6789,Z1723,Z1723⟩,(R Z2502 u110 110),Z3505⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,⟨Z1032,Z5424,Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2713 u100 100) u124 124)⟩,⟨⟨Z459,(R Z4322 u100 100),Z459,Z459⟩,⟨Z1212,Z5709,Z1212,Z1212⟩,⟨Z2189,Z7436,Z2189,Z2189⟩,(R Z2900 u64 64)⟩,⟨⟨Z594,Z4929,Z594,Z594⟩,⟨Z1470,(R (R Z5864 u60 60) u124 124),Z1470,Z1470⟩,⟨(R (R Z2347 u77 77) u125 125),Z7723,(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5181 u60 60) u124 124),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1789,Z6876,Z1789,Z1789⟩,Z2563,Z3566⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3799,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5521 u100 100),Z1076,Z1076⟩,⟨(R u71 Z2023 71),Z7157,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R Z492 u66 66),(R (R Z4685 u60 60) u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u121 Z1268 121),(R (R Z5741 u60 60) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z7473,Z2224,Z2224⟩,(R u57 Z2936 57)⟩,⟨⟨Z676,(R Z4992 u100 100),Z676,Z676⟩,⟨(R u62 Z1518 62),(R Z6279 u77 77),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2423,Z7808,Z2423,Z2423⟩,Z3359⟩,⟨⟨(R u82 Z903 82),Z5260,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1828,Z6899,Z1828,Z1828⟩,Z2623,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R Z914 u66 66) 82),(R (R Z5275 u60 60) u124 124),(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,⟨Z1833,Z6910,Z1833,Z1833⟩,Z2634⟩,⟨⟨(R u71 Z320 71),Z3806,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1100,(R (R Z5549 u60 60) u124 124),Z1100,Z1100⟩,⟨Z2047,Z7195,Z2047,Z2047⟩,(R u62 Z2777 62)⟩,⟨⟨Z515,(R Z4706 u63 63),Z515,Z515⟩,⟨(R u121 Z1277 121),(R (R Z5750 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2234,Z7484,Z2234,Z2234⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R Z4999 u100 100),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R Z1579 u63 63),Z6341,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,Z7814,Z2429,Z2429⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z964,(R (R Z5338 u60 60) u124 124),Z964,Z964⟩,⟨Z1899,Z6981,Z1899,Z1899⟩,Z2658⟩,⟨⟨(R u7 Z342 7),Z3840,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5657 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z7258,Z2083,Z2083⟩,(R Z2851 u63 63)⟩,⟨⟨Z544,(R (R Z4782 u60 60) u124 124),Z544,Z544⟩,⟨Z1378,(R (R Z5800 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2255,Z7636,Z2255,Z2255⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z748 71),Z5037,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z6639,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2472,Z7851,Z2472,Z2472⟩,Z3451⟩⟩,⟨⟨⟨Z166,Z3735,Z166,Z166⟩,⟨(R u82 Z999 82),Z5403,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1951,Z7030,Z1951,Z1951⟩,Z2679⟩,⟨⟨(R u1 Z398 1),Z3978,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1193 32),(R Z5688 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2160,(R Z7332 u77 77),Z2160,Z2160⟩,Z2874⟩,⟨⟨Z573,Z4891,Z573,Z573⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5841 u60 60) u124 124),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2310,Z7700,Z2310,Z2310⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z799,Z5111,Z799,Z799⟩,⟨Z1735,Z6824,Z1735,Z1735⟩,(R u57 Z2521 57),Z3522⟩⟩,⟨⟨⟨Z288,Z3776,Z288,Z288⟩,⟨Z1053,Z5466,Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z7120,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2729⟩,⟨⟨Z472,(R Z4494 u100 100),Z472,Z472⟩,⟨(R Z1229 u96 96),(R (R Z5723 u60 60) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2206,Z7456,Z2206,Z2206⟩,Z2911⟩,⟨⟨Z609,Z4945,Z609,Z609⟩,⟨(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z5872 u60 60) u63 63) u124 124),(R (R (R Z1496 u77 77) u94 94) u125 125),(R (R (R Z1496 u77 77) u94 94) u125 125)⟩,⟨(R u62 Z2360 62),Z7732,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3317⟩,⟨⟨(R u65 Z851 65),Z5194,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6886,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R Z2585 u18 18),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z926,Z5299,Z926,Z926⟩,⟨Z1837,(R Z6925 u77 77),Z1837,Z1837⟩,Z2642⟩,⟨⟨(R u71 Z328 71),Z3823,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5564 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2058,Z7201,Z2058,Z2058⟩,(R u62 Z2786 62)⟩,⟨⟨Z520,(R (R Z4722 u60 60) u124 124),Z520,Z520⟩,⟨(R u28 Z1291 28),(R (R Z5766 u60 60) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2238,Z7571,Z2238,Z2238⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z710 7),Z5009,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1594,Z6513,Z1594,Z1594⟩,⟨Z2441,Z7825,Z2441,Z2441⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3708,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,(R (R (R Z5361 u60 60) u100 100) u124 124),Z970,Z970⟩,⟨(R (R Z1919 u69 69) u97 97),Z6987,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z2662⟩,⟨⟨(R u71 Z362 71),Z3861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R Z5665 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z7266,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2855⟩,⟨⟨(R u28 Z549 28),(R Z4842 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1385,(R (R Z5812 u60 60) u124 124),Z1385,Z1385⟩,⟨(R Z2267 u60 60),Z7662,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u121 Z3057 121)⟩,⟨⟨Z758,Z5042,Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),Z6695,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R Z2480 u64 64),Z3469⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3741,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1006,(R Z5407 u63 63),Z1006,Z1006⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7061 u77 77),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2689⟩,⟨⟨(R u65 Z427 65),(R (R Z4042 u60 60) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1197 32),(R (R (R Z5696 u60 60) u100 100) u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2171,(R Z7392 u77 77),Z2171,Z2171⟩,Z2878⟩,⟨⟨Z579,(R (R Z4899 u60 60) u124 124),Z579,Z579⟩,⟨Z1447,(R (R Z5850 u60 60) u124 124),Z1447,Z1447⟩,⟨Z2319,Z7705,Z2319,Z2319⟩,(R u128 Z3245 128)⟩,⟨⟨(R Z808 u96 96),(R (R Z5146 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z6858,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R u121 Z2542 121),Z3528⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3783,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1064,(R (R Z5486 u60 60) u124 124),Z1064,Z1064⟩,⟨(R u71 Z2012 71),Z7126,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2741⟩,⟨⟨Z479,(R (R (R Z4507 u60 60) u100 100) u124 124),Z479,Z479⟩,⟨(R Z1233 u96 96),(R (R Z5730 u60 60) u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2212,Z7461,Z2212,Z2212⟩,(R u128 Z2921 128)⟩,⟨⟨Z625,(R Z4951 u63 63),Z625,Z625⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6041,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R u62 Z2367 62),Z7778,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3326⟩,⟨⟨(R u82 Z891 82),(R (R Z5220 u60 60) u124 124),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1821,Z6892,Z1821,Z1821⟩,(R u82 Z2596 82),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,Z5307,Z942,Z942⟩,⟨Z1844,Z6939,Z1844,Z1844⟩,Z2646⟩,⟨⟨(R u71 Z332 71),Z3827,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5575 u60 60) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,Z7239,Z2072,Z2072⟩,(R u62 Z2792 62)⟩,⟨⟨Z526,Z4737,Z526,Z526⟩,⟨Z1341,Z5774,Z1341,Z1341⟩,⟨Z2242,Z7598,Z2242,Z2242⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z719 7),(R (R Z5019 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1600 u96 96),Z6521,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2450,Z7829,Z2450,Z2450⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3715,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z978 28),Z5376,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,Z7009,Z1924,Z1924⟩,Z2666⟩,⟨⟨(R u71 Z366 71),Z3874,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5670 u60 60) u100 100) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),Z7277,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z2863⟩,⟨⟨(R u28 Z554 28),(R (R Z4866 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1389 u92 92),Z5819,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2281,Z7673,Z2281,Z2281⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z773,(R (R Z5052 u60 60) u124 124),Z773,Z773⟩,⟨(R u1 Z1674 1),Z6755,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2489,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3757,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1015,(R Z5414 u63 63),Z1015,Z1015⟩,⟨(R u7 Z1981 7),Z7078,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2696⟩,⟨⟨Z447,(R (R Z4246 u60 60) u124 124),Z447,Z447⟩,⟨(R u32 Z1202 32),(R (R Z5704 u63 63) u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2186 u122 122),Z7432,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z2891⟩,⟨⟨Z587,Z4921,Z587,Z587⟩,⟨Z1461,(R (R Z5858 u60 60) u124 124),Z1461,Z1461⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),Z7713,(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,Z3255⟩,⟨⟨(R u1 Z823 1),Z5167,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z6865,Z1779,Z1779⟩,(R Z2556 u97 97),Z3545⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3789,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1073 u69 69),(R (R Z5504 u60 60) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2019 71),Z7151,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2758⟩,⟨⟨(R Z488 u66 66),(R (R Z4614 u60 60) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u57 Z1242 57),(R (R Z5736 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,Z7469,Z2220,Z2220⟩,(R Z2927 u118 118)⟩,⟨⟨Z657,Z4972,Z657,Z657⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6075,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2406,Z7801,Z2406,Z2406⟩,Z3353⟩,⟨⟨(R u82 Z897 82),(R Z5252 u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1825,Z6896,Z1825,Z1825⟩,Z2614,Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3672,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z950,(R (R Z5325 u60 60) u124 124),Z950,Z950⟩,⟨Z1893,Z6944,Z1893,Z1893⟩,Z2652⟩,⟨⟨(R u7 Z338 7),Z3831,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5586 u60 60) u63 63) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),Z7244,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z2847 u63 63)⟩,⟨⟨Z538,(R (R Z4749 u60 60) u124 124),Z538,Z538⟩,⟨(R u28 Z1349 28),(R (R Z5784 u60 60) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2247,Z7610,Z2247,Z2247⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u7 Z725 7),Z5032,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1608 32),Z6611,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2454,Z7844,Z2454,Z2454⟩,Z3445⟩⟩,⟨⟨⟨Z162,Z3722,Z162,Z162⟩,⟨(R u28 Z988 28),(R (R Z5395 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1937,Z7017,Z1937,Z1937⟩,Z2672⟩,⟨⟨(R u71 Z370 71),Z3878,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,(R Z5681 u100 100),Z1177,Z1177⟩,⟨Z2145,(R Z7299 u77 77),Z2145,Z2145⟩,Z2868⟩,⟨⟨(R u28 Z563 28),Z4884,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1393,(R (R Z5830 u60 60) u124 124),Z1393,Z1393⟩,⟨(R (R Z2293 u100 100) u124 124),Z7681,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,(R u62 Z3183 62)⟩,⟨⟨Z780,(R (R Z5071 u60 60) u124 124),Z780,Z780⟩,⟨Z1724,Z6791,Z1724,Z1724⟩,Z2507,Z3506⟩⟩,⟨⟨⟨Z268,Z3761,Z268,Z268⟩,⟨Z1044,(R (R Z5429 u60 60) u124 124),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z7111,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2714 u124 124)⟩,⟨⟨Z460,(R (R Z4362 u60 60) u124 124),Z460,Z460⟩,⟨Z1215,Z5710,Z1215,Z1215⟩,⟨Z2194,Z7437,Z2194,Z2194⟩,(R Z2902 u64 64)⟩,⟨⟨(R Z595 u92 92),Z4934,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1471,(R (R Z5866 u60 60) u124 124),Z1471,Z1471⟩,⟨(R u62 Z2351 62),Z7725,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5185 u60 60) u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1790,Z6879,Z1790,Z1790⟩,Z2572,Z3568⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3800,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1078,(R Z5522 u100 100),Z1078,Z1078⟩,⟨Z2030,Z7166,Z2030,Z2030⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨Z493,(R (R Z4686 u60 60) u124 124),Z493,Z493⟩,⟨(R u121 Z1270 121),Z5744,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z7479,Z2226,Z2226⟩,(R u57 Z2938 57)⟩,⟨⟨Z678,(R Z4994 u100 100),Z678,Z678⟩,⟨(R u62 Z1519 62),Z6305,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2425 u63 63),Z7810,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3372⟩,⟨⟨(R u82 Z905 82),Z5262,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1829,Z6900,Z1829,Z1829⟩,Z2626,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R Z915 u66 66) 82),(R (R Z5283 u60 60) u124 124),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨Z1834,Z6911,Z1834,Z1834⟩,Z2635⟩,⟨⟨(R u71 Z321 71),Z3818,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u18 18),(R (R Z5557 u60 60) u124 124),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2052,Z7197,Z2052,Z2052⟩,(R u62 Z2780 62)⟩,⟨⟨Z517,(R (R Z4714 u60 60) u124 124),Z517,Z517⟩,⟨(R u121 Z1279 121),(R (R (R Z5752 u60 60) u63 63) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z7485,Z2235,Z2235⟩,(R u57 Z2946 57)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5000 u60 60) u100 100) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1590,Z6435,Z1590,Z1590⟩,⟨Z2431,Z7815,Z2431,Z2431⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3694,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z966,(R Z5352 u100 100),Z966,Z966⟩,⟨Z1900,Z6983,Z1900,Z1900⟩,Z2659⟩,⟨⟨(R u7 Z343 7),Z3841,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5660 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z7260,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2852⟩,⟨⟨Z545,(R (R Z4797 u60 60) u124 124),Z545,Z545⟩,⟨Z1379,(R (R Z5805 u60 60) u124 124),Z1379,Z1379⟩,⟨Z2257,Z7638,Z2257,Z2257⟩,(R (R Z3043 u60 60) u63 63)⟩,⟨⟨(R u71 Z749 71),Z5038,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z6673,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,(R Z2475 u64 64),Z3454⟩⟩,⟨⟨⟨Z184,Z3737,Z184,Z184⟩,⟨(R u82 Z1000 82),Z5404,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1954,Z7031,Z1954,Z1954⟩,Z2682⟩,⟨⟨(R u65 Z415 65),(R Z4002 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1194,(R Z5689 u100 100),Z1194,Z1194⟩,⟨Z2161,(R Z7351 u77 77),Z2161,Z2161⟩,Z2875⟩,⟨⟨Z574,(R (R Z4892 u60 60) u124 124),Z574,Z574⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5842 u63 63),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2313,Z7701,Z2313,Z2313⟩,(R u128 Z3242 128)⟩,⟨⟨Z802,(R (R Z5113 u60 60) u124 124),Z802,Z802⟩,⟨Z1755,Z6835,Z1755,Z1755⟩,(R u57 Z2522 57),Z3524⟩⟩,⟨⟨⟨Z293,Z3778,Z293,Z293⟩,⟨Z1054,Z5467,Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z7121,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2735⟩,⟨⟨Z473,(R Z4501 u100 100),Z473,Z473⟩,⟨(R Z1230 u96 96),Z5725,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2207,Z7457,Z2207,Z2207⟩,(R u128 Z2912 128)⟩,⟨⟨Z615,Z4946,Z615,Z615⟩,⟨(R (R (R Z1497 u77 77) u94 94) u125 125),Z6009,(R (R (R Z1497 u77 77) u94 94) u125 125),(R (R (R Z1497 u77 77) u94 94) u125 125)⟩,⟨(R u62 Z2362 62),Z7769,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3318⟩,⟨⟨(R u65 Z853 65),(R Z5196 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u97 97),Z6888,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2586 u18 18),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3653,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z5300,Z938,Z938⟩,⟨Z1838,Z6934,Z1838,Z1838⟩,Z2643⟩,⟨⟨(R u71 Z329 71),Z3824,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u82 Z1108 82),(R Z5565 u63 63),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2059,Z7227,Z2059,Z2059⟩,(R u62 Z2787 62)⟩,⟨⟨Z522,(R (R Z4723 u60 60) u124 124),Z522,Z522⟩,⟨(R Z1313 u18 18),(R Z5767 u63 63),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2239,Z7573,Z2239,Z2239⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z713 7),(R (R Z5010 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1595,Z6515,Z1595,Z1595⟩,⟨Z2443,Z7826,Z2443,Z2443⟩,Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z975 28),Z5370,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6988,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2663⟩,⟨⟨(R u71 Z363 71),Z3866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5666 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),Z7267,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2857⟩,⟨⟨Z551,(R Z4846 u100 100),Z551,Z551⟩,⟨Z1386,(R (R Z5814 u60 60) u124 124),Z1386,Z1386⟩,⟨Z2269,Z7668,Z2269,Z2269⟩,(R u121 Z3058 121)⟩,⟨⟨Z762,(R (R Z5045 u60 60) u124 124),Z762,Z762⟩,⟨(R u1 Z1663 1),Z6699,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2485,Z3470⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3750,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u82 Z1008 82),(R (R Z5410 u60 60) u124 124),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7074,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z2690 u60 60)⟩,⟨⟨(R u65 Z428 65),(R Z4046 u63 63),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R Z5699 u100 100),Z1198,Z1198⟩,⟨Z2177,(R Z7397 u77 77),Z2177,Z2177⟩,Z2884⟩,⟨⟨Z581,(R (R Z4901 u60 60) u124 124),Z581,Z581⟩,⟨Z1450,(R (R (R Z5852 u60 60) u63 63) u124 124),Z1450,Z1450⟩,⟨Z2320,Z7707,Z2320,Z2320⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z809 u96 96),Z5150,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6859,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R u121 Z2544 121),Z3531⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3784,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1067,(R (R Z5492 u60 60) u124 124),Z1067,Z1067⟩,⟨(R u71 Z2013 71),Z7127,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2743⟩,⟨⟨Z482,(R (R Z4510 u63 63) u100 100),Z482,Z482⟩,⟨(R Z1234 u96 96),(R Z5731 u63 63),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2213,Z7464,Z2213,Z2213⟩,(R u128 Z2922 128)⟩,⟨⟨Z652,(R (R Z4964 u60 60) u124 124),Z652,Z652⟩,⟨(R u62 Z1507 62),Z6043,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u62 Z2368 62),Z7789,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3335⟩,⟨⟨(R u82 Z892 82),(R (R Z5233 u60 60) u124 124),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1822,Z6893,Z1822,Z1822⟩,(R u82 Z2602 82),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5308 u60 60) u124 124),Z943,Z943⟩,⟨Z1871,Z6941,Z1871,Z1871⟩,Z2647⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3828,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5579 u60 60) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,Z7240,Z2076,Z2076⟩,Z2825⟩,⟨⟨Z529,(R Z4739 u100 100),Z529,Z529⟩,⟨(R u28 Z1343 28),(R (R Z5777 u60 60) u124 124),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2243,Z7600,Z2243,Z2243⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z720 7),Z5022,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1603 u96 96),Z6525,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2451,Z7832,Z2451,Z2451⟩,Z3430⟩⟩,⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u28 Z979 28),Z5378,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,Z7012,Z1925,Z1925⟩,Z2667⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5673 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z7278,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2864⟩,⟨⟨Z555,(R (R Z4874 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1390 u92 92),(R (R Z5821 u60 60) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),Z7678,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u32 Z774 32),(R (R Z5054 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1712,Z6760,Z1712,Z1712⟩,(R u128 Z2497 128),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3758,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1021 u92 92),(R (R Z5415 u60 60) u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1984 7),Z7080,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2699⟩,⟨⟨Z450,Z4274,Z450,Z450⟩,⟨Z1205,(R (R (R Z5705 u60 60) u100 100) u124 124),Z1205,Z1205⟩,⟨(R (R Z2187 u110 110) u122 122),Z7433,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z2897⟩,⟨⟨Z590,Z4923,Z590,Z590⟩,⟨Z1464,(R (R Z5860 u60 60) u124 124),Z1464,Z1464⟩,⟨(R (R (R Z2345 u77 77) u110 110) u125 125),Z7714,(R (R (R Z2345 u77 77) u110 110) u125 125),(R (R (R Z2345 u77 77) u110 110) u125 125)⟩,Z3256⟩,⟨⟨(R u1 Z825 1),(R (R Z5170 u60 60) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,Z6867,Z1787,Z1787⟩,Z2560,Z3547⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3793,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1074 u69 69),(R (R Z5506 u60 60) u124 124),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2021 71),Z7153,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2761⟩,⟨⟨(R Z490 u66 66),(R (R Z4642 u60 60) u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨(R u57 Z1248 57),Z5739,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z7470,Z2222,Z2222⟩,(R u57 Z2933 57)⟩,⟨⟨Z663,(R (R Z4977 u60 60) u124 124),Z663,Z663⟩,⟨(R u62 (R u32 Z1515 32) 62),Z6083,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2408,Z7802,Z2408,Z2408⟩,Z3355⟩,⟨⟨(R u82 Z899 82),(R Z5255 u100 100),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1826,Z6897,Z1826,Z1826⟩,Z2619,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z952,(R Z5328 u100 100),Z952,Z952⟩,⟨Z1894,Z6945,Z1894,Z1894⟩,Z2655⟩,⟨⟨(R u7 Z339 7),Z3833,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5653 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2080,Z7246,Z2080,Z2080⟩,Z2848⟩,⟨⟨Z540,(R Z4750 u63 63),Z540,Z540⟩,⟨Z1352,(R (R Z5786 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2249,Z7614,Z2249,Z2249⟩,Z3018⟩,⟨⟨(R u71 Z736 71),Z5033,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6615,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2459,Z7845,Z2459,Z2459⟩,Z3446⟩⟩,⟨⟨⟨Z163,Z3729,Z163,Z163⟩,⟨Z989,Z5397,Z989,Z989⟩,⟨Z1945,Z7018,Z1945,Z1945⟩,Z2673⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,⟨Z1182,(R Z5682 u100 100),Z1182,Z1182⟩,⟨Z2151,(R Z7300 u77 77),Z2151,Z2151⟩,Z2869⟩,⟨⟨Z564,(R (R Z4887 u60 60) u124 124),Z564,Z564⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5833 u60 60) u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7684,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,(R u62 Z3191 62)⟩,⟨⟨Z785,(R (R Z5086 u60 60) u124 124),Z785,Z785⟩,⟨Z1726,Z6807,Z1726,Z1726⟩,(R u57 Z2509 57),Z3517⟩⟩,⟨⟨⟨Z269,Z3762,Z269,Z269⟩,⟨Z1046,(R Z5445 u100 100),Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z7113,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2717 u100 100) u124 124)⟩,⟨⟨Z467,(R (R Z4414 u60 60) u124 124),Z467,Z467⟩,⟨Z1220,Z5714,Z1220,Z1220⟩,⟨Z2196,Z7439,Z2196,Z2196⟩,(R Z2904 u64 64)⟩,⟨⟨(R Z596 u92 92),(R (R Z4935 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1472,(R (R (R Z5868 u60 60) u63 63) u124 124),Z1472,Z1472⟩,⟨(R u62 Z2354 62),Z7726,(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z5188 u60 60) u124 124),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1791,Z6883,Z1791,Z1791⟩,Z2581,Z3569⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3801,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z5524 u100 100),Z1079,Z1079⟩,⟨Z2041,(R Z7183 u77 77),Z2041,Z2041⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨Z500,(R (R Z4687 u60 60) u124 124),Z500,Z500⟩,⟨(R u121 Z1271 121),(R (R Z5745 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,Z7481,Z2228,Z2228⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z4995 u100 100),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R u62 Z1520 62),Z6331,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2426 u63 63),Z7811,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3373⟩,⟨⟨(R u82 Z908 82),Z5264,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1830,Z6902,Z1830,Z1830⟩,Z2629,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36687 ok36687)
