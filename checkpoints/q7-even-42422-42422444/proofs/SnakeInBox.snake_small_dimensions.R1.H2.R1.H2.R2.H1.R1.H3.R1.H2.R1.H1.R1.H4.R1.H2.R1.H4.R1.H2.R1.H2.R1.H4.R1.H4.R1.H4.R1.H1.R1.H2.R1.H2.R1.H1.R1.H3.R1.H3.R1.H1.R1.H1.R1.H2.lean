import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26458 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125354526933016) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 630578721601978376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1663051) (lf 129207851638955)) (node (node (lf 112711552835717) (lf 119858042454056) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 7231844329804901122060) (lf 26941055131685) (lf 26941055131685)) (lf 132506252353741) (lf 69826438225983)) (node (node (lf 117110136316053) (lf 125356405981236) (lf 117110136316053) (lf 117110136316053)) (node (lf 3557072917) (lf 7969786158045244817434) (lf 3557072917) (lf 3557072917)) (lf 53332287332377) (lf 3211591)) (node (node (lf 10537312397) (lf 131955086458956) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 7674737351848366751806) (lf 13624713411) (lf 13624713411)) (lf 123709958062240) (lf 3539315))) (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 6494001586253917896712) (lf 2751782949) (lf 2751782949)) (lf 1053955576194228418) (lf 62129856929895)) (node (node (lf 1187857) (lf 918828887084433452) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 909804097925365772) (lf 3288719403) (lf 3288719403)) (lf 14295916691) (lf 3293449)) (node (node (lf 14362787992) (lf 119858981978166) (lf 14362787992) (lf 14362787992)) (node (lf 450601) (lf 882793494874718240) (lf 450601) (lf 450601)) (lf 1558295504352788506) (lf 3293521)) (node (node (lf 6509830169) (lf 119861129461846) (lf 6509830169) (lf 6509830169)) (node (lf 125908377182403) (lf 7969930296323065118788) (lf 125908377182403) (lf 125908377182403)) (lf 15772442787) (lf 15435874315))) (node (node (node (lf 13221666949) (lf 125354795368476) (lf 13221666949) (lf 13221666949)) (node (lf 7046832169) (lf 882780300735184904) (lf 7046832169) (lf 7046832169)) (lf 114362968260748) (lf 1974448)) (node (node (lf 14027071633) (lf 119858310889516) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 6494001592850987663380) (lf 1450033) (lf 1450033)) (lf 118761551708356) (lf 3490077)) (node (node (lf 119307817394325) (lf 9371972912422530613306) (lf 119307817394325) (lf 119307817394325)) (node (lf 855786745484361882) (lf 8191327236412815376420) (lf 855786745484361882) (lf 855786745484361882)) (lf 69825364451359) (lf 3490139)) (node (node (lf 15235063971) (lf 125358956118106) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 999917871512141912) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 61029942616135) (lf 8043555118842196099096))) (node (node (node (lf 83572548509828) (lf 8264979106917989695528) (lf 83572548509828) (lf 83572548509828)) (node (lf 90068884478223274941366282) (lf 7010429357724455305228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 13893198023) (lf 135255098540210)) (node (node (lf 29139004465171) (lf 7822257255745224917044) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080961229026295952) (lf 936830093333495828) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 122609976631495) (lf 3326257)) (node (node (lf 119859250954395) (lf 15301640264) (lf 119859250954395) (lf 119859250954395)) (node (lf 140200551833775) (lf 7969849217236121141290) (lf 140200551833775) (lf 140200551833775)) (lf 1144037465621446862) (lf 3178857)) (node (node (lf 95119098552453) (lf 128658162139236) (lf 95119098552453) (lf 95119098552453)) (lf 44535120453641) (lf 57731273498665) (lf 9371783742546483036184)))) (node (node (node (node (lf 548875) (lf 131951596797976) (lf 548875) (lf 548875)) (node (lf 127005338443943) (lf 6493920521460625080328) (lf 127005338443943) (lf 127005338443943)) (lf 99740291233317385855918090) (lf 129207784521898)) (node (node (lf 918828892453732493) (lf 126455112319016) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318390292645) (lf 6494001588452941152268) (lf 97318390292645) (lf 97318390292645)) (lf 1080987069898670284) (lf 17114775774)) (node (node (lf 7822122132367603810436) (lf 131953475846196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148056213) (lf 7969849208440028119066) (lf 12148056213) (lf 12148056213)) (lf 119311441764505) (lf 3342663)) (node (node (lf 6375612447) (lf 119860995244116) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 891817187206545470) (lf 14161600707) (lf 14161600707)) (lf 1859683) (lf 3219847))) (node (node (node (lf 1409392645) (lf 10469572636) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 747672312316477448) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 69826438324303)) (node (node (lf 5435957257) (lf 1080958476085690412) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 7010456383720266088468) (lf 3154468903) (lf 3154468903)) (lf 14698569923) (lf 3162383)) (node (node (lf 1677893641) (lf 126456051843126) (lf 1677893641) (lf 1677893641)) (node (lf 335897) (lf 972865487422292000) (lf 335897) (lf 335897)) (lf 122060489244874) (lf 3424597)) (node (node (lf 88521156264080) (lf 123159664394326) (lf 88521156264080) (lf 88521156264080)) (node (lf 125908377182341) (lf 909835983359918150) (lf 125908377182341) (lf 125908377182341)) (lf 6778806309) (lf 6862891440528599253016))) (node (node (node (lf 319495) (lf 131951865233436) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 909801898499457032) (lf 92919941079177) (lf 92919941079177)) (lf 5436465227) (lf 974947)) (node (node (lf 1812111379) (lf 8634103141776224976940) (lf 1812111379) (lf 1812111379)) (node (lf 7583703081) (lf 7969786154746709934100) (lf 7583703081) (lf 7583703081)) (lf 1761367) (lf 3211559)) (node (node (lf 1269787) (lf 1026932871938015304) (lf 1269787) (lf 1269787)) (node (lf 1482925) (lf 7305766428382346068006) (lf 1482925) (lf 1482925)) (lf 123710025195735) (lf 3342687)) (node (node (lf 12013887651) (lf 9372026973210245202010) (lf 12013887651) (lf 12013887651)) (lf 127008023109831) (lf 61029808136231) (lf 94568200896536))) (node (node (node (lf 106507) (lf 1026913080728682536) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 7674512144379207122956) (lf 102815948431523) (lf 102815948431523)) (lf 53331750395977) (lf 8523800631)) (node (node (lf 46732801155093) (lf 963869282075738164) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 6051252716781923729434) (lf 3959873587) (lf 3959873587)) (lf 14967038151) (lf 3359035)) (node (node (lf 18143888236565) (lf 16107044936) (lf 18143888236565) (lf 18143888236565)) (node (lf 139650796011694) (lf 972870984980430890) (lf 139650796011694) (lf 139650796011694)) (lf 53332690018337) (lf 3162479)) (node (node (lf 125905424130181) (lf 131956831289446) (lf 125905424130181) (lf 125905424130181)) (lf 48933703852101) (lf 62129454227529) (lf 8043735262827291246616)))) (node (node (node (node (lf 1204357) (lf 8264916049926136627228) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 6125039683181291503624) (lf 127005875364007) (lf 127005875364007)) (lf 129206509478091) (lf 876621)) (node (node (lf 647185) (lf 98967589650476) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 792710507210866700) (lf 95119232770189) (lf 95119232770189)) (lf 1080987069898653840) (lf 140204243140798)) (node (node (lf 7822230220957885309060) (lf 8633913996089433210934) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819292339) (lf 972862188887408666) (lf 12819292339) (lf 12819292339)) (lf 1008925627905638552) (lf 3195211)) (node (node (lf 1318945) (lf 125358553464916) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 8191327250706466537534) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15504023779) (lf 3408255))) (node (node (node (lf 9463472261) (lf 117658213859356) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 7231979435594699227144) (lf 57727112241161) (lf 57727112241161)) (lf 5167996941) (lf 110621361574202983892762670)) (node (node (lf 9731940489) (lf 8855355984270085161004) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 6125039689778361270292) (lf 7449468967) (lf 7449468967)) (lf 46734814781461) (lf 3293455)) (node (node (lf 5972893705) (lf 12482838586) (lf 5972893705) (lf 5972893705)) (node (lf 34638576050203) (lf 765702103586127908) (lf 34638576050203) (lf 34638576050203)) (lf 999919527894007962) (lf 3359063)) (node (node (lf 123156108083344) (lf 128657222615126) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026937276495052932) (lf 8191327255104513048646) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 13134550210374361710628) (lf 85772107743256))) (node (node (node (lf 79791760533807327459983364) (lf 8412490009113151242280) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768366002340) (lf 972852293282758664) (lf 96768366002340) (lf 96768366002340)) (lf 5302214727) (lf 679987)) (node (node (lf 14161191059) (lf 126455380754476) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849705) (lf 855765300040679444) (lf 132503030849705) (lf 132503030849705)) (lf 12618104419557713788998) (lf 3326247)) (node (node (lf 50031738740763) (lf 14227767368) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 7969885243834116915238) (lf 1564735) (lf 1564735)) (lf 140202833862863) (lf 3490145)) (node (node (lf 55528357437477) (lf 9371972933313251541088) (lf 55528357437477) (lf 55528357437477)) (lf 126458200178887) (lf 135255434215622) (lf 8043591147639215128600))) (node (node (node (lf 1155085) (lf 8412634124301227360296) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 666609718046916620) (lf 129205167055019) (lf 129205167055019)) (lf 53331750363153) (lf 17114783975)) (node (node (lf 86321931657363) (lf 8265096207105371308084) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 7010483408616565243930) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3522875)) (node (node (lf 1279039888305635348) (lf 119860458373196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 4228259873) (lf 891809490625151024) (lf 4228259873) (lf 4228259873)) (lf 1585320401457315872) (lf 3309935)) (node (node (lf 8412490009117514285188) (lf 139654083887216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 48933166948361) (lf 13282160193960349040712) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 8043591149838238384156) (lf 1597587) (lf 1597587)) (node (lf 1035927981531660455) (lf 6493992579054663139336) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 129206509461699) (lf 925741)) (node (node (lf 1433745) (lf 8412553061706957799468) (lf 1433745) (lf 1433745)) (node (lf 11879686285) (lf 882782499758440460) (lf 11879686285) (lf 11879686285)) (lf 6107619411) (lf 3318163)) (node (node (lf 14429905043) (lf 112162400469046) (lf 14429905043) (lf 14429905043)) (node (lf 16577388711) (lf 7231979448788838760480) (lf 16577388711) (lf 16577388711)) (lf 1794139) (lf 3342667)) (node (node (lf 2214830105) (lf 131955623329876) (lf 2214830105) (lf 2214830105)) (node (lf 55531042054213) (lf 7674737355146901635140) (lf 55531042054213) (lf 55531042054213)) (lf 15772475619) (lf 3539327))) (node (node (node (lf 10000375941) (lf 8486511165991677591580) (lf 10000375941) (lf 10000375941)) (node (lf 2751766537) (lf 855758702970912776) (lf 2751766537) (lf 2751766537)) (lf 112713566560397) (lf 62129856716849)) (node (node (lf 10805715081) (lf 116559775957036) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 7969714097152671875092) (lf 12819243183) (lf 12819243183)) (lf 1531270608053633044) (lf 3277083)) (node (node (lf 10805780617) (lf 117660227125306) (lf 10805780617) (lf 10805780617)) (node (lf 12819325099) (lf 7969885242734605287460) (lf 12819325099) (lf 12819325099)) (lf 69825498701911) (lf 3490135)) (node (node (lf 2886000675) (lf 8412724223781565628506) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 8191327257303536304202) (lf 56630687899719) (lf 56630687899719)) (lf 125909249589412) (lf 6715389545532692463640))) (node (node (node (lf 92918464454789) (lf 98967321215016) (lf 92918464454789) (lf 92918464454789)) (node (lf 96768365985928) (lf 6051198665889813790732) (lf 96768365985928) (lf 96768365985928)) (lf 7449862223) (lf 2023603)) (node (node (lf 12013756563) (lf 9372026947921477763116) (lf 12013756563) (lf 12013756563)) (node (lf 132503030800529) (lf 891794097059708948) (lf 132503030800529) (lf 132503030800529)) (lf 14967054551) (lf 3309867)) (node (node (lf 120409073885339) (lf 1144034160575987784) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823216705591) (lf 972868785957175334) (lf 69823216705591) (lf 69823216705591)) (lf 140202699579599) (lf 3424613)) (node (node (lf 99517145063587) (lf 9372026976508780085344) (lf 99517145063587) (lf 99517145063587)) (lf 57729259987013) (lf 135255433986214) (lf 7822239225953552613400))) (node (node (node (lf 112709673787525) (lf 116559507521576) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944579064430763) (lf 7305604284502109274124) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 101553901350691461298454544) (lf 16577781943)) (node (node (lf 117110136283283) (lf 119858847760436) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824083) (lf 7969732114849716273178) (lf 12550824083) (lf 12550824083)) (lf 53332287348809) (lf 3408193)) (node (node (lf 10537361557) (lf 125358016593996) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 7305793463174249873470) (lf 4765294659) (lf 4765294659)) (lf 123710025179297) (lf 3391859)) (node (node (lf 88858040197222780681601030) (lf 6124949611188743929864) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 57729796874249) (lf 13282160193960214593576) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 286725) (lf 9371972893730832941080) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 5682263782215928414216) (lf 100616656707747) (lf 100616656707747)) (lf 58829979623499) (lf 15772434634)) (node (node (lf 774704907479523460) (lf 8486511172588747358248) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26941055131661) (lf 7305631306099873546252) (lf 26941055131661) (lf 26941055131661)) (lf 123709085556881) (lf 1720444884563640414)) (node (node (lf 117108525670533) (lf 9371972909123995729972) (lf 117108525670533) (lf 117108525670533)) (node (lf 1387137825643986964) (lf 792718203792261146) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 48933972287513) (lf 3227975)) (node (node (lf 720662262378037388) (lf 139651667968076) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 7969885257028256448574) (lf 14161584323) (lf 14161584323)) (lf 123709957996704) (lf 3252619))) (node (node (node (lf 1409359877) (lf 7822257242551085383708) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 7453232278088559411208) (lf 22542605918217) (lf 22542605918217)) (lf 1053962173398221003) (lf 69826572574827)) (node (node (lf 3288473613) (lf 1026915279751938092) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 7969930265536739541004) (lf 3288719399) (lf 3288719399)) (lf 14698602707) (lf 3326217)) (node (node (lf 14362787986) (lf 123157516910646) (lf 14362787986) (lf 14362787986)) (node (lf 450585) (lf 7969885240535582031904) (lf 450585) (lf 450585)) (lf 122610245066955) (lf 3342673)) (node (node (lf 88521223381137) (lf 9371927891819419615318) (lf 88521223381137) (lf 88521223381137)) (node (lf 125908377247941) (lf 936856481612562500) (lf 125908377247941) (lf 125908377247941)) (lf 8634112179769926238370) (lf 6198808653873847435288))) (node (node (node (lf 13221798021) (lf 9371972895929856196636) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 7674737322161552801800) (lf 57727649128457) (lf 57727649128457)) (lf 112713499443340) (lf 16174940336)) (node (node (lf 14027202705) (lf 8412724198492798189612) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 747678908983590932) (lf 3288703017) (lf 3288703017)) (lf 118761551708308) (lf 3522845)) (node (node (lf 119307280490633) (lf 128655343566906) (lf 119307280490633) (lf 119307280490633)) (node (lf 1532085) (lf 765703203097755686) (lf 1532085) (lf 1532085)) (lf 105785658228184424664121374) (lf 3539291)) (node (node (lf 11476983971) (lf 9371981937213971415130) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 999917871914795096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61029942616103) (lf 8264916047727113371672))) (node (node (node (lf 92368641532036) (lf 102265856147496) (lf 92368641532036) (lf 92368641532036)) (node (lf 90068884532267569981440010) (lf 7231790286609372577804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14966972619) (lf 2023543)) (node (node (lf 46731190509587) (lf 8264979113515059462196) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080961228892078224) (lf 8191327227616722354196) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14967038163) (lf 3391797)) (node (node (lf 981886983818403986) (lf 15435874376) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015844192430) (lf 855777394668585002) (lf 105015844192430) (lf 105015844192430)) (lf 1144036915530088654) (lf 3228009)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 57730333745223) (lf 62129454243913) (lf 10201137176)))) (node (node (node (node (lf 286739) (lf 139648178307096) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 7969660047360073564168) (lf 127005875314855) (lf 127005875314855)) (lf 99740291233317385788735498) (lf 129207784521898)) (node (node (lf 918828892453707908) (lf 128654135607336) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686315) (lf 747674510937079820) (lf 11879686315) (lf 11879686315)) (lf 1008921229322190992) (lf 17114775742)) (node (node (lf 7822230220957885309074) (lf 139650057355316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517749035156) (lf 882790196339834906) (lf 99517749035156) (lf 99517749035156)) (lf 123709622509721) (lf 3408201)) (node (node (lf 4228112411) (lf 123159530176596) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 7969930293024530235454) (lf 15235342531) (lf 15235342531)) (lf 6913040483) (lf 3416479))) (node (node (node (lf 2483134469) (lf 112160655638556) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 765686710423339016) (lf 57727649128487) (lf 57727649128487)) (lf 44535388921925) (lf 110620845065368920025317422)) (node (node (lf 3288604689) (lf 11543314476) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 7231817312605183361044) (lf 4228243499) (lf 4228243499)) (lf 14698569875) (lf 3211535)) (node (node (lf 5972893717) (lf 128655075131446) (lf 5972893717) (lf 5972893717)) (node (lf 1405152774043533336) (lf 6494001601647080685604) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 122060489244826) (lf 3473749)) (node (node (lf 1008894837687255184) (lf 125358687682646) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1026937276964839618) (lf 909835983762571334) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7047258181) (lf 702645109585575960))) (node (node (node (lf 581639) (lf 139648446742556) (lf 581639) (lf 581639)) (node (lf 97318121824393) (lf 7969930263337716285448) (lf 97318121824393) (lf 97318121824393)) (lf 5436465223) (lf 974931)) (node (node (lf 1220755) (lf 8855464070661142249516) (lf 1220755) (lf 1220755)) (node (lf 91882494582086001678942224) (lf 792714905257377812) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 52232775721031) (lf 3227943)) (node (node (lf 32437673631771) (lf 1053954470104891464) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482909) (lf 855775195645329446) (lf 1482909) (lf 1482909)) (lf 140202833862875) (lf 3375457)) (node (node (lf 15235113123) (lf 139652607492186) (lf 15235113123) (lf 15235113123)) (lf 117661570228418) (lf 108203214782563847118798918) (lf 9371720692151699734552))) (node (node (node (lf 221195) (lf 1035920280117641256) (lf 221195) (lf 221195)) (node (lf 129204227498147) (lf 7969660049559096819724) (lf 129204227498147) (lf 129204227498147)) (lf 62127843418185) (lf 7986798679)) (node (node (lf 46731190509573) (lf 12080185396) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282405043) (lf 6125039693076896153626) (lf 12282405043) (lf 12282405043)) (lf 16577716439) (lf 3391803)) (node (node (lf 18143888236557) (lf 17046683720) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196298414) (lf 855780693203468336) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 53332689952801) (lf 3244399)) (node (node (lf 125905692565637) (lf 139653412798566) (lf 125905692565637) (lf 125905692565637)) (lf 57729796874309) (lf 62129454227497) (lf 8265096191712208519192)))) (node (node (node (node (lf 1335429) (lf 8412490002516081475612) (lf 1335429) (lf 1335429)) (node (lf 819750800968704162) (lf 6493974564656153624584) (lf 819750800968704162) (lf 819750800968704162)) (lf 120410282221763) (lf 876589)) (node (node (lf 647199) (lf 6863008545114027376684) (lf 647199) (lf 647199)) (node (lf 11611234445) (lf 7231979437793722482700) (lf 11611234445) (lf 11611234445)) (lf 1728595) (lf 3187075)) (node (node (lf 12282175635) (lf 102266795671606) (lf 12282175635) (lf 12282175635)) (node (lf 12282388647) (lf 6494001599448057430048) (lf 12282388647) (lf 12282388647)) (lf 119311374647448) (lf 3244363)) (node (node (lf 18144022470681) (lf 9371972926716181774420) (lf 18144022470681) (lf 18144022470681)) (node (lf 1613893) (lf 972881980096708670) (lf 1613893) (lf 1613893)) (lf 15772459235) (lf 3441023))) (node (node (node (lf 10000343173) (lf 8486484144393913319452) (lf 10000343173) (lf 10000343173)) (node (lf 3288670245) (lf 7305766411889671651336) (lf 3288670245) (lf 3288670245)) (lf 44535388872717) (lf 1974385)) (node (node (lf 10805715085) (lf 112161729380396) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 7010483405318030360596) (lf 7449600047) (lf 7449600047)) (lf 48933972254741) (lf 3326223)) (node (node (lf 10805780629) (lf 112162668904506) (lf 10805780629) (lf 10805780629)) (node (lf 1414164371814629418) (lf 8191147092427720228900) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1826911) (lf 3408215)) (node (node (lf 1335331) (lf 131955757547606) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 972886378143219782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 125909316706469) (lf 9371648634557661675544))) (node (node (node (lf 79791760605864921497911300) (lf 8633850937998068514856) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 792726454291169416) (lf 74774173515784) (lf 792726454291169416) (lf 792726454291169416)) (lf 7449731147) (lf 1666396739890462770)) (node (node (lf 1269907) (lf 8855491092258906521644) (lf 1269907) (lf 1269907)) (node (lf 97318390276241) (lf 7969876226739257507860) (lf 97318390276241) (lf 97318390276241)) (lf 119311441748167) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 14362001480) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 909818391173873702) (lf 4228341815) (lf 4228341815)) (lf 122610245099727) (lf 3514795)) (node (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 1035945575865442498) (lf 135255434215590) (lf 8264952076524132401176))) (node (node (node (lf 42334217805837) (lf 8855355982071061905448) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167022243) (lf 6125012663782550487052) (lf 129205167022243) (lf 129205167022243)) (lf 101553310987325458780586000) (lf 17114783959)) (node (node (lf 99516071190675) (lf 116560312827956) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550856883) (lf 7231844337501482516506) (lf 12550856883) (lf 12550856883)) (lf 53332287348821) (lf 3244351)) (node (node (lf 1279039888305635340) (lf 123158993305676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 401441) (lf 8191327243009885143088) (lf 401441) (lf 401441)) (lf 1585320401457250336) (lf 3342703)) (node (node (lf 8412526037914533249156) (lf 5460866824533992112136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 57729259970569) (lf 108807456308923179341512744) (lf 8486484142194890063896)))) (node (node (node (node (lf 1597603) (lf 8264952078723155656732) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 8191093033839028895752) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 129207314800843) (lf 827469)) (node (node (lf 1695889) (lf 8855274919476792344620) (lf 1695889) (lf 1695889)) (node (lf 11611185293) (lf 7453376395475658784780) (lf 11611185293) (lf 11611185293)) (lf 14430150867) (lf 3350935)) (node (node (lf 12215058578) (lf 8265096208204882935862) (lf 12215058578) (lf 12215058578)) (node (lf 1107989974220161190) (lf 7969849211738563002400) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 52232909840411) (lf 3178833)) (node (node (lf 53328528777241) (lf 139652204838996) (lf 53328528777241) (lf 53328528777241)) (node (lf 55531042086981) (lf 7969885260326791331908) (lf 55531042086981) (lf 55531042086981)) (lf 15504007363) (lf 1080956277062172679))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (node (lf 7046766629) (lf 7305793433487435923464) (lf 7046766629) (lf 7046766629)) (lf 114912724033677) (lf 7583965233)) (node (node (lf 11879456905) (lf 117659287601196) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 7305649324896429572116) (lf 11745452199) (lf 11745452199)) (lf 1531272257522401300) (lf 3375389)) (node (node (lf 14563942553) (lf 119859250413626) (lf 14563942553) (lf 14563942553)) (node (lf 12819325083) (lf 8191246171619522560036) (lf 12819325083) (lf 12819325083)) (lf 69825498701855) (lf 3359067)) (node (node (lf 11208532131) (lf 8855446081551400173658) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 111058057232458) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15369535652) (lf 6862963498122637312024))) (node (node (node (lf 92919001325701) (lf 6863008542915004121128) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 6124985642184786214924) (lf 1400875) (lf 1400875)) (lf 14027448523) (lf 1859795)) (node (node (lf 14161240211) (lf 139649520484396) (lf 14161240211) (lf 14161240211)) (node (lf 797232803100295312) (lf 7674755343157132083220) (lf 797232803100295312) (lf 797232803100295312)) (lf 135804250415303) (lf 3178801)) (node (node (lf 120409073868947) (lf 1080987063388209224) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251522628260181950494) (lf 91266847932454) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1008928926708973774) (lf 3457381)) (node (node (lf 125905424130211) (lf 139653010145376) (lf 125905424130211) (lf 125905424130211)) (lf 40136939708425) (lf 1108012517094375590) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 8486466136592473571368) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944578930204834) (lf 7969687071156861091852) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 123709085573325) (lf 16577650871)) (node (node (lf 117108525703317) (lf 9371927873127721943092) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 6494019610548032061466) (lf 1482805) (lf 1482805)) (lf 53332287348761) (lf 3522881)) (node (node (lf 10537361549) (lf 126457528238156) (lf 10537361549) (lf 10537361549)) (node (lf 5033730115) (lf 7674728344649111994430) (lf 5033730115) (lf 5033730115)) (lf 123710025113761) (lf 3424627)) (node (node (lf 88859811084653856798556166) (lf 6493884492663606050824) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 57730333745161) (lf 1925227) (lf 8486511163792654336024))))) (node (node (node (node (node (lf 548869) (lf 126454038577176) (lf 548869) (lf 548869)) (node (lf 127004935774371) (lf 5903624711100845686792) (lf 127004935774371) (lf 127004935774371)) (lf 99739700883462732043010058) (lf 15772434602)) (node (node (lf 918820095555379332) (lf 123156577386536) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 24741897609229) (lf 7969714092754625363980) (lf 24741897609229) (lf 24741897609229)) (lf 132505178579089) (lf 1720444884563640382)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170917) (lf 7231979445490303877146) (lf 12148170917) (lf 12148170917)) (lf 53332287234073) (lf 3260743)) (node (node (lf 2214846491) (lf 8855401042256591503444) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 8191246185913173721150) (lf 15235326147) (lf 15235326147)) (lf 1013431976446263456) (lf 3449251))) (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 7969741112153366380552) (lf 57727112241189) (lf 57727112241189)) (lf 1053962173263995074) (lf 69826572574823)) (node (node (lf 2214731785) (lf 1035922479140896812) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 972854492306014220) (lf 4228259887) (lf 4228259887)) (lf 14430134467) (lf 3178765)) (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (node (lf 434217) (lf 891800694532128800) (lf 434217) (lf 434217)) (lf 122610245066907) (lf 3375445)) (node (node (lf 123705863938201) (lf 8412724221582542372950) (lf 123705863938201) (lf 123705863938201)) (node (lf 117111747289221) (lf 8191327254005001420868) (lf 117111747289221) (lf 117111747289221)) (lf 1876069) (lf 6346382606463792283672))) (node (node (node (lf 7231862348606289805445) (lf 126454307012636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046766601) (lf 7969885227341442498568) (lf 7046766601) (lf 7046766601)) (lf 114362968211596) (lf 16174940336)) (node (node (lf 7674638256168252833928) (lf 8855446056262632734764) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62125695672361) (lf 7305676346494193844244) (lf 62125695672361) (lf 62125695672361)) (lf 117112082825364) (lf 3227941)) (node (node (lf 119307817394313) (lf 131953878499386) (lf 119307817394313) (lf 119307817394313)) (node (lf 1532077) (lf 7969786164642314584102) (lf 1532077) (lf 1532077)) (lf 105785658228184424395685918) (lf 3277151)) (node (node (lf 12013854883) (lf 128657491050586) (lf 12013854883) (lf 12013854883)) (lf 127007486173379) (lf 57731273252903) (lf 8412490000317058220056))) (node (node (node (lf 92369178402948) (lf 9371783751342576058408) (lf 92369178402948) (lf 92369178402948)) (node (lf 96218878664867) (lf 7305577262904345001996) (lf 96218878664867) (lf 96218878664867)) (lf 14966972615) (lf 8523800679)) (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 972858890352525332) (lf 3691421747) (lf 3691421747)) (lf 14430134471) (lf 3522869)) (node (node (lf 119859250946194) (lf 1080992560946430024) (lf 119859250946194) (lf 119859250946194)) (node (lf 139650796044470) (lf 7969885246033140170794) (lf 139650796044470) (lf 139650796044470)) (lf 1843297) (lf 3309929)) (node (node (lf 99517145063557) (lf 139653278580836) (lf 99517145063557) (lf 99517145063557)) (lf 48933166964745) (lf 62129454243881) (lf 7822338305145354944536)))) (node (node (node (node (lf 548899) (lf 8264898035527627112476) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 666607518621007880) (lf 100617059360931) (lf 100617059360931)) (lf 113813212455107) (lf 925803)) (node (node (lf 253969) (lf 131952670539816) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 7305676342096147333132) (lf 97318390292621) (lf 97318390292621)) (lf 1080978823360118928) (lf 140204243140798)) (node (node (lf 7822230218758660702340) (lf 8264979114614571089974) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 7969885237237047148570) (lf 1499191) (lf 1499191)) (lf 123709622493337) (lf 3457353)) (node (node (lf 6375596059) (lf 8486529211176512684116) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 8191291221909447508030) (lf 14161633475) (lf 14161633475)) (lf 7181475939) (lf 3359103))) (node (node (node (lf 2483200005) (lf 8043735265026314502172) (lf 2483200005) (lf 2483200005)) (node (lf 2751782921) (lf 7969786148149640167432) (lf 2751782921) (lf 2751782921)) (lf 44535388921869) (lf 110621361578709332567638062)) (node (node (lf 5436088337) (lf 8412634126500250615852) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 7305604288900155785236) (lf 7449468971) (lf 7449468971)) (lf 8043744303020015894674) (lf 3244303)) (node (node (lf 2214797321) (lf 131953610063926) (lf 2214797321) (lf 2214797321)) (node (lf 1531963) (lf 747687705076613156) (lf 1531963) (lf 1531963)) (lf 122060489179290) (lf 3490133)) (node (node (lf 123156108116120) (lf 9371972927815693402198) (lf 123156108116120) (lf 123156108116120)) (node (lf 954875284410613892) (lf 7969930297422576746566) (lf 954875284410613892) (lf 954875284410613892)) (lf 57731139018789) (lf 8412417942723020161048))) (node (node (node (lf 1122313) (lf 7527046293573482151976) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 936823496263729160) (lf 97318121808009) (lf 97318121808009)) (lf 6376005711) (lf 974899)) (node (node (lf 10403094675) (lf 125355869110316) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 7231979442191768993812) (lf 97318524526761) (lf 97318524526761)) (lf 103367511432038939215151174) (lf 3260711)) (node (node (lf 32437539397651) (lf 1080976068271767624) (lf 32437539397651) (lf 32437539397651)) (node (lf 1417373) (lf 7305793449980110340134) (lf 1417373) (lf 1417373)) (lf 123710025162959) (lf 3408225)) (node (node (lf 8338730055520019054755) (lf 8855464099248444571744) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 126457663250626) (lf 127008828350631) (lf 6862999526919656341528))) (node (node (node (lf 352267) (lf 1080956277062434856) (lf 352267) (lf 352267)) (node (lf 129205167038635) (lf 8191020978444014092300) (lf 129205167038635) (lf 129205167038635)) (lf 62128917192781) (lf 7986798647)) (node (node (lf 46732801187861) (lf 112162266251316) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 6272613645666841002010) (lf 12550840499) (lf 12550840499)) (lf 16577650887) (lf 3440955)) (node (node (lf 15944730714125) (lf 116561923440716) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 855780693606121520) (lf 516145) (lf 516145)) (lf 53332287299617) (lf 3260783)) (node (node (lf 125906229436549) (lf 131957099724906) (lf 125906229436549) (lf 125906229436549)) (lf 44535120437257) (lf 57731139051561) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 8855211860285916020764) (lf 1597573) (lf 1597573)) (node (lf 1035923583082487970) (lf 720650714149552136) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 129206375243971) (lf 925797)) (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (node (lf 11879686309) (lf 7969849200743446724620) (lf 11879686309) (lf 11879686309)) (lf 5839167571) (lf 3195139)) (node (node (lf 14429659283) (lf 963870381587365942) (lf 14429659283) (lf 14429659283)) (node (lf 12819292327) (lf 747685506053357600) (lf 12819292327) (lf 12819292327)) (lf 123159866687640) (lf 3260747)) (node (node (lf 2214846493) (lf 126458065109076) (lf 2214846493) (lf 2214846493)) (node (lf 46734412161093) (lf 999903577860980798) (lf 46734412161093) (lf 46734412161093)) (lf 15369789635) (lf 3473791))) (node (node (node (lf 11074084997) (lf 119857237147676) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 7674701293364533772296) (lf 26940786647049) (lf 26940786647049)) (lf 114912724082885) (lf 62129856913489)) (node (node (lf 11879456909) (lf 8412670155297269645356) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 7231844334202947633172) (lf 11879702699) (lf 11879702699)) (lf 1531272257522516036) (lf 3227925)) (node (node (lf 10268876937) (lf 8412670162993851039802) (lf 10268876937) (lf 10268876937)) (node (lf 1414164371814629402) (lf 792723701350400036) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 53332690034775) (lf 3424599)) (node (node (lf 2617548835) (lf 9372026971011221946454) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839556) (lf 972886378545872966) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15369781444) (lf 8264898033328603856920))) (node (node (node (lf 79791760605869319544422404) (lf 8855211866882985787432) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 92919873962120) (lf 5682263784414951669772) (lf 92919873962120) (lf 92919873962120)) (lf 6375989319) (lf 2023651)) (node (node (lf 1466515) (lf 128654404042796) (lf 1466515) (lf 1466515)) (node (lf 132503030833321) (lf 7969885233938512265236) (lf 132503030833321) (lf 132503030833321)) (lf 14564384979) (lf 3244331)) (node (node (lf 85232590957989897410068490) (lf 1035947767908483144) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523341883) (lf 909818391576526886) (lf 8523341883) (lf 8523341883)) (lf 140202699612375) (lf 3539297)) (node (node (lf 88255274378863047984037892) (lf 128657893703776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535120453701) (lf 127008761233574) (lf 98966247473176))) (node (node (node (lf 80999653353768227677749252) (lf 112161460944936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654370) (lf 7010456379322219577356) (lf 837765199746654370) (lf 837765199746654370)) (lf 101553901283135817486237712) (lf 17114783927)) (node (node (lf 117108257235091) (lf 9371900851529957670964) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388643) (lf 7305631313796454940698) (lf 12282388643) (lf 12282388643)) (lf 48934106603593) (lf 3277119)) (node (node (lf 88521223397525) (lf 8634103159368411021388) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926021586976) (lf 972874283515314224) (lf 175926021586976) (lf 175926021586976)) (lf 1585320401054597152) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 5682227753418909384712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 57730333810761) (lf 13282128667113555558440) (lf 119856968712216)))) (node (node (node (node (lf 106663500726404) (lf 98966515908636) (lf 106663500726404) (lf 106663500726404)) (node (lf 1384489) (lf 738665112659066888) (lf 1384489) (lf 1384489)) (lf 129207314768067) (lf 827437)) (node (node (lf 1695919) (lf 102266124582956) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 7969885229540465754124) (lf 792728653582860428) (lf 792728653582860428)) (lf 14698586323) (lf 3178761)) (node (node (lf 14362542226) (lf 116560447045686) (lf 14362542226) (lf 14362542226)) (node (lf 450613) (lf 855771897110446112) (lf 450613) (lf 450613)) (lf 1558297154224275530) (lf 3211601)) (node (node (lf 53328528777233) (lf 8412697199984778100822) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 891820485338775620) (lf 117111747289283) (lf 117111747289283)) (lf 15504007331) (lf 12080021511))) (node (node (node (lf 13221601413) (lf 8486529180390187106332) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 7674728314962298044424) (lf 57727112224777) (lf 57727112224777)) (lf 114362968260804) (lf 62129454063665)) (node (node (lf 14026940553) (lf 8412697176895033917484) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 7969732111551181389844) (lf 12819226795) (lf 12819226795)) (lf 119311307530389) (lf 3391773)) (node (node (lf 14563877001) (lf 8855464078357723643962) (lf 14563877001) (lf 14563877001)) (node (lf 105015911276699) (lf 891802893555384356) (lf 105015911276699) (lf 105015911276699)) (lf 69825364451415) (lf 3391835)) (node (node (lf 11476967587) (lf 123159932829786) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8191327260602071187536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892455) (lf 7822194189957278826520))) (node (node (node (lf 92919001391241) (lf 100066832859176) (lf 92919001391241) (lf 92919001391241)) (node (lf 58827831877675) (lf 6272559594774731063308) (lf 58827831877675) (lf 58827831877675)) (lf 14027448519) (lf 1859763)) (node (node (lf 1220629) (lf 8264961099116549947444) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328744) (lf 7969903248337021779988) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 14564384967) (lf 3211569)) (node (node (lf 102265051635858) (lf 15033172040) (lf 102265051635858) (lf 102265051635858)) (node (lf 140200551866551) (lf 792726999885283370) (lf 140200551866551) (lf 140200551866551)) (lf 1144037465621479638) (lf 3359079)) (node (node (lf 125905692565667) (lf 126459138850916) (lf 125905692565667) (lf 125905692565667)) (lf 48933703852103) (lf 62129454243941) (lf 7822257240352062128152))) (node (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944579064422562) (lf 6125039685380314759180) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 132505178595533) (lf 1144050110474928310)) (node (node (lf 99516071190661) (lf 123157382692916) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187621) (lf 7453250302382673575962) (lf 3557187621) (lf 3557187621)) (lf 48934106505241) (lf 3547567)) (node (node (lf 88521223348365) (lf 8855491109851092566092) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 7969876249829001691198) (lf 5033746499) (lf 5033746499)) (lf 123709622460577) (lf 3473779)) (node (node (lf 88859811120682653817520134) (lf 7305541231908302716936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 99135754527527676485877828) (lf 7449960523) (lf 123155503644696))))) (node (node (node (node (node (lf 286731) (lf 128653061865496) (lf 286731) (lf 286731)) (node (lf 100617059377319) (lf 6124985639985762959368) (lf 100617059377319) (lf 100617059377319)) (lf 99740291179273090748661770) (lf 15772237994)) (node (node (lf 918828891648401540) (lf 125355600674856) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 738667311682322444) (lf 26941055082509) (lf 26941055082509)) (lf 132506252353681) (lf 1720444884563509310)) (node (node (lf 6641530511650192507012) (lf 128654940913716) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170901) (lf 7453340374375221149722) (lf 12148170901) (lf 12148170901)) (lf 123709622509781) (lf 3293511)) (node (node (lf 4228128799) (lf 117661971955796) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 891817186803892286) (lf 13624729795) (lf 13624729795)) (lf 123709555343520) (lf 3187075))) (node (node (node (lf 4630585349) (lf 1008892084880998428) (lf 4630585349) (lf 4630585349)) (node (lf 3288670247) (lf 747672311913824264) (lf 3288670247) (lf 3288670247)) (lf 1053962173398212802) (lf 69826438324327)) (node (node (lf 3288473609) (lf 1053936877918814252) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 6125012668180596998164) (lf 7449485359) (lf 7449485359)) (lf 14430134419) (lf 3244301)) (node (node (lf 2214797333) (lf 9371972910223507357750) (lf 2214797333) (lf 2214797333)) (node (lf 434201) (lf 8191327234213792120864) (lf 434201) (lf 434201)) (lf 122610245001371) (lf 3391829)) (node (node (lf 123705863905425) (lf 8855446079352376918102) (lf 123705863905425) (lf 123705863905425)) (node (lf 125907840311429) (lf 972885278631592004) (lf 125907840311429) (lf 125907840311429)) (lf 6778806341) (lf 6641530511643681980440))) (node (node (node (lf 73735) (lf 128653330300956) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 891787499989942280) (lf 97318121824421) (lf 97318121824421)) (lf 1695823) (lf 16174940336)) (node (node (lf 1204243) (lf 123156845821996) (lf 1204243) (lf 1204243)) (node (lf 7583703085) (lf 7969759133148945661972) (lf 7583703085) (lf 7583703085)) (lf 118761551593620) (lf 3162407)) (node (node (lf 972865490711117960) (lf 139650460008506) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1532061) (lf 792724800862027814) (lf 1532061) (lf 1532061)) (lf 105785658223678075989245982) (lf 3318163)) (node (node (lf 15235080355) (lf 131956025983066) (lf 15235080355) (lf 15235080355)) (lf 127008023044291) (lf 61029808365607) (lf 8855211858086892765208))) (node (node (node (lf 92369178460297) (lf 963862685005971496) (lf 92369178460297) (lf 92369178460297)) (node (lf 129204361732267) (lf 7453151215494289850380) (lf 129204361732267) (lf 129204361732267)) (lf 1712209) (lf 8523800663)) (node (node (lf 46731190542357) (lf 9371783757939645825076) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959857203) (lf 972858890755178516) (lf 3959857203) (lf 3959857203)) (lf 135804653068487) (lf 3277113)) (node (node (lf 1286173) (lf 15704342600) (lf 1286173) (lf 1286173)) (node (lf 139650796044462) (lf 8191327239711350259754) (lf 139650796044462) (lf 139650796044462)) (lf 53332690018385) (lf 3342697)) (node (node (lf 125906229469349) (lf 128658296356966) (lf 125906229469349) (lf 125906229469349)) (lf 57729259986953) (lf 57731273269289) (lf 112160387203096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369446043676) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 5903651732698609958920) (lf 127005875298467) (lf 127005875298467)) (lf 120410416455883) (lf 876645)) (node (node (lf 385041) (lf 139649252048936) (lf 385041) (lf 385041)) (node (lf 11611234469) (lf 765688909446594572) (lf 11611234469) (lf 11611234469)) (lf 1080987069898670224) (lf 17114579134)) (node (node (lf 7822230220957683957892) (lf 8412553067204515938358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 7969903251635556663322) (lf 4228309031) (lf 4228309031)) (lf 123159866687700) (lf 3162443)) (node (node (lf 6375858207) (lf 8855464092651374805076) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 936853183077679166) (lf 15235375299) (lf 15235375299)) (lf 7181492323) (lf 3383707))) (node (node (node (lf 4630814725) (lf 116558702215196) (lf 4630814725) (lf 4630814725)) (node (lf 7046766631) (lf 792708308187611144) (lf 7046766631) (lf 7046766631)) (lf 42336231399437) (lf 110621361578709332299202606)) (node (node (lf 5436219409) (lf 8633995055385167888428) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 7969687075554907602964) (lf 4228243495) (lf 4228243495)) (lf 1744981) (lf 3260687)) (node (node (lf 48930482233353) (lf 139650191573046) (lf 48930482233353) (lf 48930482233353)) (node (lf 34638576115739) (lf 7305676355290286866468) (lf 34638576115739) (lf 34638576115739)) (lf 120410617757850) (lf 3539285)) (node (node (lf 123156108116112) (lf 126458199326806) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026932878448541828) (lf 936857581124190278) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 6778560549) (lf 8486204919017992585240))) (node (node (node (lf 79790579942186610048679940) (lf 8264916056523206393896) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792726454291169416) (lf 8191327221019652587528) (lf 792726454291169416) (lf 792726454291169416)) (lf 7449747535) (lf 811091)) (node (node (lf 12013707411) (lf 9371972904725949218860) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 7969849205141493235732) (lf 132503030849709) (lf 132503030849709)) (lf 12618104422856315822162) (lf 3309863)) (node (node (lf 50031738724379) (lf 13690830920) (lf 50031738724379) (lf 50031738724379)) (node (lf 102266662387868) (lf 7453376409769309945894) (lf 102266662387868) (lf 102266662387868)) (lf 140202833862871) (lf 3440993)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 126458200121538) (lf 135805189808295) (lf 7822230218754297856024))) (node (node (node (lf 614411) (lf 11274879016) (lf 614411) (lf 614411)) (node (lf 129204361715875) (lf 666609717644263436) (lf 129204361715875) (lf 129204361715875)) (lf 62128917192777) (lf 7986667575)) (node (node (lf 83417800140907063963435012) (lf 8043735278220454035508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 6493974574551758274586) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571270) (lf 3506491)) (node (node (lf 18143888187405) (lf 117661435084876) (lf 18143888187405) (lf 18143888187405)) (node (lf 516129) (lf 882802290967740464) (lf 516129) (lf 516129)) (lf 1585320401457315920) (lf 3285391)) (node (node (lf 6641602578041397330052) (lf 139653681234026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 57730333745221) (lf 62129453998121) (lf 9371900836136794882072)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 6125057697579801018376) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 129207314784459) (lf 925773)) (node (node (lf 81605370723245044590002182) (lf 9371765739143089799212) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 855760901994168332) (lf 97318390243469) (lf 97318390243469)) (lf 6107603027) (lf 3252619)) (node (node (lf 14429905049) (lf 12214403126) (lf 14429905049) (lf 14429905049)) (node (lf 16577454263) (lf 792721502327144480) (lf 16577454263) (lf 16577454263)) (lf 123159866671256) (lf 3293515)) (node (node (lf 18143888220177) (lf 128657088397396) (lf 18143888220177) (lf 18143888220177)) (node (lf 55530505183301) (lf 104460987465790) (lf 55530505183301) (lf 55530505183301)) (lf 15369789603) (lf 3506559))) (node (node (node (lf 13221568645) (lf 8412724189696705167388) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 7969849198544423469064) (lf 57727649128485) (lf 57727649128485)) (lf 114912724082829) (lf 62129856913457)) (node (node (lf 14026940557) (lf 8855392013067104190508) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 7305631310497920057364) (lf 11879702695) (lf 11879702695)) (lf 1531272257522515988) (lf 3195163)) (node (node (lf 14563877013) (lf 116560715481146) (lf 14563877013) (lf 14563877013)) (node (lf 1414162721943142426) (lf 7231979450987862016036) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 69825498701915) (lf 3473751)) (node (node (lf 2885984291) (lf 139652339056726) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 108859033976902) (lf 1630279) (lf 1630279)) (lf 15369781412) (lf 92369177608216))) (node (node (node (lf 79791760605869320014209030) (lf 94569274638376) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 96768366002312) (lf 5903624713299868942348) (lf 96768366002312) (lf 96768366002312)) (lf 7449731143) (lf 2023635)) (node (node (lf 1728659) (lf 131952938975276) (lf 1728659) (lf 1728659)) (node (lf 132503030833297) (lf 8191246162823429537812) (lf 132503030833297) (lf 132503030833297)) (lf 122610110881991) (lf 3260715)) (node (node (lf 120407060603027) (lf 14630469704) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 8191327237512327004198) (lf 8523341879) (lf 8523341879)) (lf 140202699612367) (lf 3391845)) (node (node (lf 95119098552483) (lf 131956428636256) (lf 95119098552483) (lf 95119098552483)) (lf 48933166964805) (lf 1108012517094375590) (lf 9371756720948718764056))) (node (node (node (lf 81000834017446539126980612) (lf 8265096200508301541416) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1053937981860438178) (lf 7231817308207136849932) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 101553901350691461298487312) (lf 16577781975)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 7969714100451206758426) (lf 12282388627) (lf 12282388627)) (lf 48934106603545) (lf 3350935)) (node (node (lf 10805813403) (lf 8855464088253328293964) (lf 10805813403) (lf 10805813403)) (node (lf 1597507) (lf 96764406071344) (lf 1597507) (lf 1597507)) (lf 123710025179345) (lf 3359091)) (node (node (lf 1368103) (lf 5903588682303826657288) (lf 1368103) (lf 1368103)) (lf 48933703852041) (lf 13282160193960348811304) (lf 9371927857734559154200)))) (node (node (node (node (lf 1089541) (lf 9371756723147742019612) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 6272640657369000624136) (lf 26940786663461) (lf 26940786663461)) (lf 981897982156300482) (lf 630829)) (node (node (lf 13825851536) (lf 9371783753541599313964) (lf 13825851536) (lf 13825851536)) (node (lf 1433647) (lf 8191246158425383026700) (lf 1433647) (lf 1433647)) (lf 14295916739) (lf 3227913)) (node (node (lf 117659959230610) (lf 117659958689846) (lf 117659959230610) (lf 117659959230610)) (node (lf 3691421737) (lf 855771897513099296) (lf 3691421737) (lf 3691421737)) (lf 1558297154224275482) (lf 3244369)) (node (node (lf 6509830173) (lf 8855419057754612645974) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311491) (lf 891820485741428804) (lf 125907840311491) (lf 125907840311491)) (lf 15772442819) (lf 12080021515))) (node (node (node (lf 11074183301) (lf 8855464061865049227292) (lf 11074183301) (lf 11074183301)) (node (lf 3288670217) (lf 7969876220142187741192) (lf 3288670217) (lf 3288670217)) (lf 936861435992506508) (lf 1974480)) (node (node (lf 11879587985) (lf 8855419034664868462636) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 8191093040436098662420) (lf 12819226791) (lf 12819226791)) (lf 119311307415701) (lf 3440925)) (node (node (lf 88520954912905) (lf 125356808634426) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 8191291207615796346916) (lf 105015911211163) (lf 105015911211163)) (lf 69825364451407) (lf 3440987)) (node (node (lf 12013838499) (lf 8855464095949909688410) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 972891875701358672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 57731273482279) (lf 7895981166252251250712))) (node (node (node (lf 756688309946753156) (lf 9371765736944066543656) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 90067113590792198824411146) (lf 6493920523659648335884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14966989007) (lf 1728691)) (node (node (lf 15944596496403) (lf 100067638165556) (lf 15944596496403) (lf 15944596496403)) (node (lf 1080961229026328720) (lf 7969930269934786052116) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 16577667287) (lf 3244337)) (node (node (lf 119857237680274) (lf 1080989262411497544) (lf 119857237680274) (lf 119857237680274)) (node (lf 140200551866543) (lf 7231979454286396899370) (lf 140200551866543) (lf 140200551866543)) (lf 1144037465621479630) (lf 3457383)) (node (node (lf 125906229436579) (lf 8855491123045232099428) (lf 125906229436579) (lf 125906229436579)) (lf 57729796874311) (lf 57731273498697) (lf 102264782405656))) (node (node (node (lf 112710479093893) (lf 8486484150990983086120) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 7010483400919983849484) (lf 1417261) (lf 1417261)) (lf 132506252353743) (lf 2089087)) (node (node (lf 117108257235077) (lf 8486529193584326639668) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557187605) (lf 7969759136447480545306) (lf 3557187605) (lf 3557187605)) (lf 53332287332425) (lf 3162439)) (node (node (lf 10805813389) (lf 128656551526476) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 882809987549134910) (lf 13356277955) (lf 13356277955)) (lf 123709958062288) (lf 3506547)) (node (node (lf 88859811120685952419553286) (lf 7969624018563054534664) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 99135754527523827993837576) (lf 61030076604459) (lf 8855464059666025971736))))))
set_option maxRecDepth 524288 in
private def p26458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5fe0bf808299531ce43bf40b18162018a650c30d065a0d8a64ec0b70876021a63cc0350d5d31be1c283830cc11b56339854f0d111b1636286d498cf1d442b74c5f8182122a601c03500c11e3e01d817f198d01de08e867b063501a603480768f17012462f46cf80921b3a3c3c03300c11a4e02586928d970124365425f80da097a3c2c44d18cd1e0e0378ca08f0301bc65a477b88b232b23bbc04b18f11dd62258ca88ee70aa4637477187ee300a029c04700a5013e023804e80ab011c02a4051808e014202bc04700ad07e602481f884c301b4130415380d6054a0aac06b02a90efe02583be877b012c1de407580d201d2203c06f080d0eee02583ba8787012c1e143c180960f020fec04903f90806024820083f701240fd41ff809207fa202c06f08091026037840884c701b4131440b80de102a3b4c7850ef51cd63c287348eb31e143ac46bd8f161af23b1c7830ec51b163c186c48d6b1e0c35a47538f0e3272387c7870ed11bf63c3870e8df71bf437d46f18dfa1bc2372c6fd0dc91b0e37e86c28ea31d4c3a847418ea61d0239cc7530e711cb63a9872c8d831d4c360475f8eea1d7a386c7750e191d6e3ba875a8edf1e3c3bb475d8f1e1d7237bc6f70ee51d9e37b87668e931bdc3a447238dee1c8a3a3c7470ee11d963a387648e8b1dbc3a246e78ede1b9a329c7810ca51dfe3bf86528efb1df432947778eee194a659c04919652f8605e8be097fb0e1c5fe4bf3806e2fca666c03101620182665c13318c933262cf801c998f02cc14d808298b700641e646f3894614ba365c2af03160cc462d835b0d961e0c37947198dee1c6202fc03500bd3316066801c97db00d45f64cc3837607c2660c03717b532be0248cae8d5f02e403040978d5e025a65fc0c3197b117404f4cbb81861a9622f809e80ef1a9403b4cb98c7211d265bc6ff0d3932d61be8ca08d9f1b3c04b4cb38552316a4e1c0c3196125664e183b912b11e2638087118f121c42658c2b5013d32be18782008d53011c04b86a90f0e1a74029800318bd0b5e16b809e995b1a042a34cab856e027a653c449008e0df46534ca9808e329e1f083bc8d5b1ab404b471b8e3611d2652c485013d1ab6356869f00a51ace359809699471a041ad4ca18bfe102a64fc69f0e3d1a5e0238696993b1aa404b4c5f98be07ea3bcc78b0ef2194a42dc35510b5326e0238223004a013a633c56b08f11bd631982e08d9f1b3c0ff46958ede1bd2007c00f012e319c34a46d98e8e1b6264cc4d902391c2637b87088d4b1a9404b4c97837a07ba355c6ab012d32560dd81ee84bf0cc412f4c93893214d428f4c9185720d9a647c06d04bd31ce3c886eb8f161baa14bc0b5052e31ca34cc6990e45323615b821298a30adc6284c8b8f221cf63c5873c8d631ac404b4c898e721d4c3cb47278f161c9a643c2070635321624086449907199c29c868699030ba41ac833482fb02cc0be4c7f8272019263ec8c10a7a22ea63dc03300c91a6e058869a98f306e42e482008dd31e0c365469f8f061a7a36ec78f0dd106c6060857d03611b4e36986dd0595315e62b82ca98e700ec0414c6f80da01240dc8c7304c21b24636c7890da51b3e63786ca8d8f012463946a58d521e1c352469b8062020a34cc0970d361aca349c6c70d9e1a4c34c869d0e0e31b2381c6ad012d1a5e04b86a90d5a1a4c34b869d0e0631b6636805298ef1e0c381455f8abe13ba63ac4630ac531ce0dc81fa97ff00cc5ff4bdf806a2f7a36ec7890db931c622d809e98df1e0c3564c6d800a0ef20bec17d18a53156027809718aa1a7235cc76f0d71318e63186c698d71e1c36346b78f121ada37fc7870dfd31a604b86b718cf1e243554c658196046a631c7870d39318634c86ce98bf1b3c04b86990d61317615e827898b706e40fc4c5981a6059262bc0970db631563c386a898a700e40414c518376084a627c2bf189b06ec10a4c4b8a66160a624c03717bd311e233843c988b11942bf4c43838a071c3304c4180f6111261fc14f02e11b8e3c586e2987b105c2204c3b818206ba61cc66b0772133261bc1bf003930d62b884950e9e30ce39484b6986319a43434c2f8ade30b6393878b0e9930ae24d8509185303ec2614c2789f20ee45da477b8ef6194a612c4850c89308e35f87298f0a1ca2610c7410ea61bba39dc78f0e75307e05f82da983b133439287318f1e1cc260dc0170032168a60cc2bd04e9305e1d1843c8923105c21e44898912026c2484c1589ea304e24a84b49823004400c83ac981f06f4147827480bf02ec126805e97d30e1c5f44c0d88c20e1c2134c0b826630260658106980f301c52583df1489301e6018a4d07c6290a602c2cb0d8e1e1c36d41ab813606aa601c3f507ba291a600c3cd0cee0f2a5ffc0b9027e01820dfc1bf038219825fec46107952fee231842697f3235c1a2894497e303045f84bf7817204e40d44bf581a212b25f9c0b917e305140304bef88be123a5f6c0bb049a018a5f5c0bf05bd2fa6230841e97cf079c2dd4bd987022f625f2c45d17c70dfc1e64be188ba123a5efc0bd00c52f7622e83cc97b702f40304bd9886a2f5e22d841e97ab11741e54bd383da077c00e4bd1838609d23abc78b0ead1e363c7878c979f127c250801c979b0ba41a983329797070c15d821a979314d45e3c4990a392f16235846f12e5) (q (ReplayFast.packedGroup 6 0x167c20a860299f302fc67c81a88047008c053804e9c6306ec10d428d851a38be01e80829c5b13dc27d898a9bf717246fd4e2b892e12d2714c7270e9a15d210fc1b5043d389e293815e9c4b0ce46074c8f991e1b646db4e23895a1982710c16f02d229ea70fc50d0351387670e83ed07e62eba70ecb9907f22e7270dc5b51c33196c2624e178a2e1454509c49b09891a661ef8a1288ef1a6423b4bcd84ba2f3270ac3e307de28ea709ce1317360fec5ce4e1387e20fcc5d94e1187b60f9c1f28ba69c1f0f941f083e7177d38360dc878a8d8f0aa43634c9b8446326a705ca4707ae290210fc21f1c05192632485ca94f329e41fb83f9176529e65d683fb175d284e1ec8a3c940b16442db4a039426289a2ecc5910b7117562ec86550ba927de4fb8af502da2a0a4fbc16f02d229e24fac9f5140a27cc0b58a0293eb27d44fb816d141d27d60b7816913e9382618085b09a5b00340018d2c98cf125461c4b23833e2c8a589c68718ce1e5a517c6fb0f31284e10f8a2e942328441158a12959708c41218b1294132b2c50482311581381e0f9834903e132a63358ca91871381624a8c390ade1cc43a54e0385461e2a349c69303f5380632d865f039937fe13e834504ed37f60da8dfb856207ea663ccc70e3d2c5658b8229162937e62cc85d09bef0e0420f4df58cea1a2a292c52502c937ce62182128e2f101c31587470e2d37c628d81549947063c1598ca29bdf0e3c3304ded82660472100c2a9040137ae02083ae9bd3035c27281229a4b103c6924de786520c9c42c4de5875200fc2dc417982f204424bec97d0c3e234a6f1c6ef0e82147a6f0c6710d11377e24d8ddd8cf619826edc417088535c62db85b5008635c26ecc67b09dd375e29b851c9bab14346b54dd3807a022a685cd0b00a53746338868a8eb31d643764dcf86fa003a6e6c77f0e5a12d26e5c4b70e5a1dfa6e4c5071ac1371e201851c9b8b125c25b4d2f86b234ba372c6e50e5d36fe24d8509098534be2998c3095e311446974aa98b22198253fca7f15512ace567816d152929fe6df8ab302da29fa554caa915e1370e29b851e9b832c2458d816b15292aa6554816f14e936fe0b4816b14c12a160b68a849b7b0aec0e182149b770adc0dd824704291926324864f099907260e481cb0cc136e639e874d0ae136de03682a10d61021e043834d01091e26228837d07861e242054db588a60df42e483c29b6717241e04db19afa109a6d7c2af031e1c0a6d6c5670a8936ae19f815c9b5319943424da7817e027a144c2b5051236960de82749b47368c517822d168d368e1208227047e289a6d0c42d0856298a645cc8b0a3d367e06080b314d134ae22583e11a560f02369c5ff0da536761f083c0993f327c23a4d9b857a027a6ccc0430039365e2cd8d958cf219826c9c4570b820ef26c8c09d0136085400980629b1f034c0914d8d89ae11941e843b588c20ed2171c33f057a0d8a16ec2e301320b726c5c48d0b05362624a84f3096d360624a8d809b0f14e46418d858ae2360e3a887969b0313cc64184b71aff1ca43c94d7d894614aa088c0cd02b9042e0888011021535ee35e874c9af30e4c25a4d778cb616d26bac49d09810ed61c383cc87570eac00a83b4810f02dc0434d73807a10e46b8c381075935be32a85b69adb14dc2b84d6b893a130a6b4c49d0989359e2c98d65882e180a6b1c49d074613121c1c65b0b6e16d402183830759358624d84c29abf0bac1854d5d882e14ba6adc3a30b71356624085869aaf1ca43764d558b26180a6a9c4170a5135462cb85b49a9f1d342b74d4d8b2e0072619c49718661cfa6a5c2bd06cd352608184c49a8f165c2ca801c9a8b12742944d43890218fa16bc2cf05ad350636e86ba9a7f09b43024d3d8b2616da69dc2e7066d05ce0cf81729a73117c243809e9a6f01243838c7718c21c0c00381fa9a6b02cc04f4d338ebe1df2698c03d01090d6e198835a8847108c213838108891b1606086c49a5f0df41f38d2d877a34ae65b80529a5303043524d27804e029c12183f300a52a862cc860295372a842e48a9a9a4b154c691c4a30a513486069815c9a3f18d42e0862a9a3b19cc3454d1b8236048c26c814682eb03340ba815c9a330fd42fb4d1782ba058406d85288da70a040db86d29a2b13242a24cc98b423322689c5a30cc134461b186750d11343e1c583890cc1343638483ba9a17318c0fd4d0989361302683c7690e7e1472682c4970a39326e0da8c9b18c607e2681c46507a5340615c836299ff19cc2a7868c99fb1a8c391847899f7164c2da4cf9869a0b6a650c2a9037201b402487030d621ba436c8ca099ef02742454cf58a320552362c57b035d098615c8cba83ab06dc13086c503a933ce05d806099e3032c0914cef8b7a0f32676c11d00320f2a675c03500c533a663783b099cf0dfc1e54ce5861a07fa671c3170622198235ac2a30b8618dc31546a788ca338a077c5930c1101d603a80ef0d6a1a9a671c4e907a1060601c818099c311941e5433385ce0cca66fc4e90795337622e848a99b70dfc26b83ca99b3006c1d74cd7837e07c2602c2a30b8618dc60281fa8e371d4c38d4cd58de2194a669c6090b2616840fa4cd186fe0f4a650c1f91942098a0c0c1810105333e0df81f4998f1a7c0294cb586f20ef2656c6730d111b4e15086d304c1) (ReplayFast.packedGroup 6 0x186430a88c891a7277c30e88d282b30d140ac8ee11de525d60cf857082b33b745548975093a14ac7608159198a12042c1857f0a1a3be40d44975868a3b847568edf12e93ab67568ee115520564788849d07460d1426284451e6300e404180b50c853ab6554849d0a563b840ac8435098a037475684f108ce05244ea8d7b108d3cbe168824e933b14dc4ce4f2d856e1902795c6590d113ca619387f49e4f03ec28a4f258cf216743304ee18c1e3b82791c039016a020a770c3451dc13bb629e853713513b867708edd1dd93c86234856e9e3b03ec70d4ef585e6377a777c3f507de0f8c5cc49a58a7a26926f5c49d1bd53b867778edf1dc20d1477a4ee195523bbc1a281591dc20e8c24e84c51e3a037426084f1082614ac0a48ec102b23c84731819f0d861d5418e85750ae2184c44a846705e6111401c8107003a14242cb88bb0cc214e433a88da9e43184c4634f1f8b2e076c2db4f1d8902160c0be84449ca716442da4e1f8cee19826f5c4c11ad60e046f54cc59c3e108400d80151ca614346624e1f8136116c2c18e1f0afd3c6e4008509135500fe24e8043007e131278cc2f306813c5e24b8f15892a268237dc6fb0b0606441ba4f138c1e210276cc20b1db13c3e192888095532aa476e8f0f1e230d147794f0f95523b747774f0d8166020a785c0e70fad3b767478edd084d3c263b287069e0b195c3464aa995520d147848f05120d3c2677a8e930c263c1e18e88949e0b3a4c736466d85ca19b43b74f0385b2191a77fc58f0c4e39f2554caa9068a3bfa6a6c5bb0b6e0e9c6a64eff932e184c45c4e878ea21ce439686671d0d2aa61a283471552211c770c613102d3a1e24a85391d0d2aa67708d4315513be605f86469deb184c4484aa99dfe0d1477a8f011552231c6ecc61313a92aa60768345063a3be46ec84f109fe397448b82f3155137660cf8613186a24ac4d882f31bb13be60cf80ed1156225427f82f31df22aa461a88ba9e03236c30989ee9dff0d1477ec8911df7184c4834dd99df22aa62518dd90cf62aa41da4ef98a2e3bde08b850e9deb0d147778ef393c2187446a4e8b9d160c0a777c3451ddd3bc624085829ddf183c776c61311993bae240857e9dd30b64773c2d1013d1f4e0cf81990fa53b5e76b89749dcb00ec0454ee38c2220aa770cedf068a3b844ba4def871a37ba770cedf068a3b5e3078ed69dbf3a3c2108edd88b618fa76dc0c305b53b6633c8e4e92eb25d430e861b115d25d6464861f12e93b5e309861111593b561d685b89d733ae44794ed39d6a2072768c31d12453b3e757881c9d9b184430789789d970e3c2d14ec9863a2462763cdd9022e145a762c32510e93b0e22d86449d8312ac0ad852a9d7f116c2104c358a7230d275ec2f31b2d3aee1c3846108412e2e5c58b8307aa2df275cc31d12393ade19288849d6b0c744104eb3863a2482758c8590642237a757c325101d3ab621a845b0982127c24e84269d5719cc3304ea98136109a753c13d049d3a960cf81990ff13a8e07b801c9d43109c22d84449ca700740838e529a930c9c400464b8c961a1a662c4c109860e04662499d8a722672610c3a51a910cde61083369a9f1cf46a74e9f864a223274ec32710153a6e19388069d33129400e4e978cd20d5c3424e9386ba3a4a74ac2d70c893a4e33a86909d2319c42ed4e8f871e0e042da4e8d8cf20c6a745c651096d3a2633286250d051ece07680e90f65375e24b8dd69d0f12d426683d50add0be600e82f914f3129c33044ef89de045428b477194f21dc2742c9cb13d625ac4db83b90a6a2ec2741c04307611c6e057871a9d030c944454e7f8e761d2a73ec3b90b9539ee33587689cf30d5449f4d8981da362273bc399182939d61c98467088938a627980ed033e38a46c44e738e4a1e347334e7189ea259a737c31d124939b618e892a9cd707ac2dc4e69909203b44cc4e678c4a36a2732c3a70889398e0cf81708f4f06843d34d7b833e15d46bd81709cc3070c15d827c9cbf03b40cf8ab89cbb13fc27989529cb71834307883e9cb327b430a89e09c27240458ac60f120d1c5e229871695972b2c58a4daf809236ba6d6c44d1b5934ae0548d2a86b70aac1ad4d1f88ae347a602c22b18091e1e05e8786980f119c603469987ce1a62708ce111c2537c60c68df09b67115c6d94e578572369a12fc2ab04bd1e1605687848f07114c3c1478188a21e023bdc18f0ef51dde1568776992b092464a44058892101272ac14500cd0a3605a828c9c4b0d5c6184087816e021a058c2bd1c4900c601880b097a30aec5e84e53870213120d5c13b035539462e4869299b7119466d415982b238ea727c2f3063534b615b821882ff02cc0bf42178376085a0fecd2d03f9318e0ff8c63009d325601a8c9498a3091c6284cf1824233c40a34e4d816e0222349cd2d0d25392e0da822103f108060dc82009c9315546be4e21807e043a559cab316112a167108a8515ed391e335866713d539062f48e409c1f17a42f189dc980f0f8470e45e590de17944b14a7994f2301a3b8ca79149a1dc45284a799c1e29e2722c0ed1b01390e4b08e418bde221a2eec5dd0bd2258a292c0db0a4938fe01980cb026a042271ec1bd03e138ee24e852a9c73167400e4e3786fe2f52202c37b0856101271ac2af061e1b3a033c0b900cd344668883669c67))) (q (q (ReplayFast.packedGroup 6 0x41662c985b7068e405282bc5bb0b6e16541d6505587523d52829c203039941460308254a09f14cc2c04faf80ba031203fc34d00fd3d8e2cb81dd0b6d329623e8ca493433bb44d089bc9dab165c76a4ec58cf63d8a03fc34b00fe3b141d18faf1aef0e8c6bb504d81f6069428685810306149426141ef83de412e33c8eac80ff0d2c03f4fd38c2626c203fc07f09e23f4c6f381a50b0e1204762407f80fe350c762d00b1ceb187c64bcec511d9312e2338c4a80ff3f7403f8eb71f8e411c8078c970802105c82484970a6e3d7c73a8d4ea0933c3c47c4f5f9ebe375a823d01b1dbd411630f8874a0870bac6cb5041a04e1912761d0211d8540fe1d0849f098919363268686a02b3d9c144901494f319dc53c503d8b263554302902f97a240ba81dc321112940e6309892a89df165c277489386ae0d54449503786aa0cd281acfdf1bb940ce22f8560a063195c2e9502f8baa3ee45fe4fbd82ae3ef2816c2b504f137762518ddc9e8b3ee47a2502b9d1e109a814ce8f0841408604e9020a04f0ad43025025856a09d264bc5930b6e325c02185b49fdb3fb4811c2b905b5408604d82daa03f06f413d50159aaa40547618d54a03b034c08d501b8b2635c46aa50198702007280bc3811d86107a76ac01300363b5280ace8f083d404e1ca895ca0230af413e5001871a107a7d7c4c501f6379a7b3c5930c0935468008fe91ecd32763438c311f5d01fe1a5834d193a3ac46a885b90b2a165c2c98de70226007403f8ede9aa332741a6803b1aa207ba807ce810c26402a806c889064a2412805c857064a22427d8ce471f61402615f82149e8314ac7a0852ea00f0ee45b24feb9fd6236a802c94706a624ba277c6550cb613bc00e5003855a0752800c2eb1bb9157e04e83cd0abd3ffe1ec8a449ff712ac0ab8ffb1ffb3d742974ffb8a56055c00e4f159f423c544c44e858aba3a127fcc9670c22253a7fbc6791fbe1982432c32510dd1c5e2ff871690bf217c1a9886490b70d5c42d4ff591ee3fce192887c9fe30d5449b4fef81ae19827f6c09906cd3fae4f7825d128d32761a68c9d0c7d3fa633d8a78992f164c3048c970b6d3f9e17782f100393f7e17a8fde993b00f464e4fe59156231c27f88b89fc7137c26a86609fc30b9c6e64fdf85ee00727b5c45f09153d466a5831a934314e44d04f499ea23d247b5898a9d6f3adc47e4fdd92160c944474fdb8cf6129c17b86609fb3126429e8c389faf2f3c00e80f709853f5627f89309fa73d347e8cfc71d6e0c9427f886e9d0b3a144ed4fcf863a244a7e6c65f06353f2e7a6831d1e9f3d3c48e4fc392d6266c27f89da9f5f199449446859d2e3f0c3424f4780c2093a086c041075a04341758c6e9bcf3ebc6f38f469f933f2419083230f6d3f263ed832910b93f1e43c832511e53f161ab8fc386aa244a6d1cda3048a09041178a20819f033c06886608347068c04f4fc18bca25a27dfc3551ccd3eee2348fba9f7b12ac2954fbb872a13fc5d04eb19e223ac27dbc4a908413ed61cc896888473edc7da850309ee254a206c441084610345fd4fb98cee174a7dbc9870fda13f44a84fb58fc613d43f84fb3840638027d8c665135d3ebe6f387d49d033a044834e9d9d3a242a7d6c37f079d3eae12b8c0304a13e962ef89e887370e6c7d24e7d8c4239f27d4c32711e5322e3338669123d1a0e333853d0932322c3414fa78136158a7d2c399129d3e8e1af868a9f43125c24c89869f3f120c23d809e9f3b0c9c3fe4f9b8cee198471cc59b1c713e66792801c9f2f0e742624f95893613147c9c043075e006c0f844cf9912133a328c6510a3d3cf628288ea9e673ccc79e4f299e5223e27c8c1d903ca00727c7c90b063a24ba7c6c4a51b2d3e2e30e860f11a93e2676888fc9f0f378432082610c7d39b673689069d933b244764f859d6623e27c1c5590d11323e1508c8e9f0302bc31c82a718ad3dfe33782e50efd3df61db85d09ef7199c24c853d19161a1a3b4c2e50cde1da26c2cd850d0d3de66dc8bc89193232430686130c1e232a517ca2f06e9267e29b8539133d3dde19387f69eeb155c207852c9ee73d7c7ac4f719a1e0f4a7b7c66f099d3db604d85609ed714144a84f6987722eca7b3c4a517a53d962528eaa988f10046234d4f9a9e14727b1c4a50cc13d861ca846909fe30be6178e2a9ebf1cfc3948e2a9ebb118c2104f5b872a30527acc4970a3d3d5e009801b075936562c88d949b87125c6e14f5583d216ea7a8cf511e913d4e2cb81db0b71399603f8e649ea31404281895c9e9f248c27f89169e9b23ac47e84ff11e53d2e47583270fc53c4618e8f109e931ff43f184ff0fd93d1e19287b69e87117c207843c9e83118c2b04e5d9e8639747a04e2d9e8639743f68e2d130d3d0e7a1898a9e8b0f2c2ea4f4392ba13d44d44f41930e13e44a84f3f992614d46a74f3d8faa0c8c46f4f2789823c9c2624f3b89363aaa79cc09b0ab53cde29a89b29e6b165c0e64f33863a0c9c3ed4f11864a2172750cea108853be604e855a9de70e042104ee18a6a353c5e448af915e1844309860d116125f64be86130c1a235a76fcedf0c22184c4594edf91aa187c4bf4edd8cf23b0610585910ba53ab610785d2998b06fc0f74c3589e630d21c7c38f0b6925f64f6861911a922be4be86170c3222ba4efc4cd11a71cd439f48c991a6) (ReplayFast.packedGroup 6 0x2b041158a06829b088c510814d21b628626a7c4971a9d28661118a21029a2862510c223046e08f41128a20a1b708ac50b50d9a04e1902341c14f0d0535fe6bf8e2aa1af0f841ea8a40a1ab0ec41c08440a1a70fac5d64e1d9ae20eaa6e7c19f187d2ab624d8e1e950b2a145564ac18462090c5604b2b8cb219742e84aa78416095a53ec3e71c3905361188243047a2caa0a5c4511b9d003e0a5814d001d28a60b68a7c93ef27dc55345ad94b216b45314a1f943e17fc5144df98ce237e2868c20b05aa094270cc3a31c32356a867c019095243360ae852e9cd70ea473550cb8b2e07746ad50c98aaa32b2863c5db17fa180a65bccb700a934c621d8d30a183121c86050c5905e03a440e50c38236005c10d50c1834e161a26bc4d717f942fe1c68523084d42f6067801ca177127426190b9822214ba85bc1c904ed33660098cd8a16b078c2db50b387461302742ce85003942c62318aa09cfb19c42e94b4787fa1c2c7154a038bc639f2111c22314062872111cb470452088c59a4b47965a08d45a344cf8cce133c3434fcd892a199c641853909e6133a728c50d098d371e6e485070082130260ecc13092a30725ddc4991b8d2eae2cc86049753120421e42af861e0aba539c16f02d229ca27bc9af100a13dc4ca42af855e07fa5aac6571f992d3e22b8e5095e711741e842338466090411d822f165508ce579822104662d1a579cb35044e2cb2558c57f01821602540ca8116a62ea42e48bba95032a045a785c116a92a062e285c3175529de53b816d02d22a0253bca7702de2bca553caa714c917a62f48a5a955b29ac557816b15712a9e55b816b155917a6553816b156117962f2886f110e17a444645e58bca25a42f7c5ed13c517962f785e4951708a454550a5804a4292856c593215942be1378604a15b409c65d50ab839209d2854c33f1a2d2b8657083e115b1429e0e48c18a14b08d402748a38c3218544514ef388b63bca41cc0111071428e1748334a14316cc844483980320eba3d7c83903421eba15dc1c30576084a170c0bb056e0b8284fc0d3023942760198c08a13711841c383d2a133170c6fe86d10ece17ca84bcd37077a4256004800d0f15424e30c86130c55424622c8630a11f152c295508d8196047a845c44908e9422602181f4a10f079c50245d78b360f1c2eb508583ce3c7c5f385b706160e1402080f3003934ce231841e8b9734cc2e550838b32174a840c445091e104422147958ebe1e520b9c2e902e60d4c35d907f8dba0cd283ec0432031348e2aa8d22a0f7278483cc61b12fd41de494831d120932e60578cb88d5b011c35646a5817a1a9283ac2bb013d0eee228837d0775072e13c82750396180a042c0b708b610dc0428015083d41ce199825b0c091c2e393870aa0e3029c029506f8b3234fa836c4010c0541ae0ae852a9927053c649506985ce0cd2833c495099941961ed8ba2a0a303b425d503d85ce1dba81ac1010a1d0d6e0c5835a9bdb032c6f6501587da009c0284c37806a30da7ffc54f0b053ef60cc8bbc9f5f078c5024fab82023c727a1c05d013d3c7628684c298470b043204bbd892e039c25b8c23187d2d5e2a58582949f293c4f6861712fd293e306861113011c5e29b8c3089df18145e885da80ff0d2c1a690151a8601fc80a8f551e3e13bc1d1905b0b6a196c75184c489df2d5c03f90151eaa3c7c38b85b50b2a13bc527801d1f7a3d0c2b04a4f803a046479944efa02a1c5c729807f0b6a1654527859316ae145c7aa8ea100f633342778e5d1e96157e7088a3f1ffe2942277cf1f0b6a16542c9801d149e195432d85bb0a2e157c277811917f638c47d58cbb0879293e1da8bdd08791c5e5ab807f202a3d5478f839f003a1c5c32d85910b6632545278fbd02ae14bc20781190ac1293e32a865b003a145c78e8e5d0aba0f3c7a58e9d13422f045d88a4f07be33045de4c95992a0264168806104b13c762af8119192b086c82882d904a11c5e03f8f1f202a3d545ab839f003a1c5c2558fbd02ae14bc2078f33206a158238bc07f1e3e40547aa8b57073e00747998fdf20be3fa472e834700fe3c7c80a8b570a2e16dc7a58f1d04f63d541cf801d1e663f7c74e84290c663fa42ae83cf20c232547f7831713421c5a527cbc117620f9c5274f1da07a355421a83b520d21dc2742cfdf1fd1325664a8207194a1dc25abd01516ae0e8c78e4b5780fe40547aa8f1f1f5e16d432d859520ce01fc7d785b50b2a394c1a38f1f202a3d5400e90650226045428783cf1d0a1574287836516ad419e00e8fbd02ae14bc08a840f0ac1419608a8e5c8e2f1c5c5b382ab17213ebe03f9015073e0d1c78f8faf1eaa007483281150a1e39748335069849a191a833c1130aba0d947808b5793423f145c8471796ce2ec45e18bc116ae2ee42e2837d0e2d4196255815720c214ba831c2d10c81418621a863e9f5f40542c98faf20b30e8c2da4f55874e3d527d7c07f202a164c2da8d551ae610d42089059013e068c16c8faea0b30b443215015869a01fc78f904720aa416c82c9015003a3f5c7de85770c7d40561a38edf0b2640542db505f8cf2417610585d2a0b716541d085b4a0b33b7c03f904720aa3c7c2c985b50742416482d8d552032106c81a85611f79416e823807f20b2164c2da83a120aa3c7c799801d185635547de841b0ac1)) (q (ReplayFast.packedGroup 6 0xfd42b384790e3e1d8c2fc8d190b4a16f480285ad06fe00dc1d883cf1b92256a170c0b9057e027c22e824b0c7e0b82876c3f321d70f341bf8a62a1d30db452f50e78b8629c2872c227015e29a404780a10d8e07fc0fd8a5d036a29641878a611b36117453889fb14c915a65388639013a0f1c2b4471b8c721c6a871c96713aa13fc4cb50e1862a298286fc3150246437606a8fee862f030c18b50db855a29c285fc1250235422e2978562a0d717ec13e41fd8ada07f2779c0bb013d318e1b78a6088e70f841f28a690aee29aa202c0c314d202fc52b80a10136298c6d0901507da1a7435186fd0e46101423985190aca15ac2ad8a6c812b025418bd08b14d1025618b89f3012202542238117024a3bcc4e1c30d19ce2bcc1e58a630b7a19e468780270626296c1168c6285530a8c1548a5f1386297218bc117027242fc534906b14c20c4418b90db1de73bcc53250db9a1e2f5285fc11708961124532909397fa299a845c44f14e141ae1b78a569b330e1c5ea484f98de36622e2cd9314e116160c28a55027a136484f456d8b8a29ba270c02515e10716009801b038e071483581c3039e026c05c80bd0176297c14e81c314ba0a045358a6914ae15b400d83cb09c216145378237109d41ae44b83cb0136018a561cac314ad40160dd824904293c2e1538a709de7115c5384ebb865a0daa2f8c0a900a5017e27b8a6b17e6298c1bc814514e21b6c31a8a5f00be3aec52c44f789ee298c1bc85f1006a296453886351d7708ec68f44f7806e13c4693844b076e29c436d85c114be3aec1e084c9027231fc08e824b01ae130c2ea84f69d7718d42e087070eca346410e8c7e8be3349c53885c11b2618d438387651a320874117823b0be2296c52c85a51c1b06ec7034db1815e18f423c4dab8db629c2693c3e107ba0f544f98a6b17e6298a68fc5c114c616b41ec8d931e1217ca3c4c5c106fa17fc3c087890e26132c63b8a6b1b260f641f38a6313e604f46604d0b88c642fa663c06d1c1927ee01a80bd14de27ec1f18cb980c2301609e8a6a93f729bc31b8be90b92115c2fb87610dfe31ac4fd4be9845629ba4fdc3bd001a37ea390c0af056208a41f08b4e8dbf10d477946a58156062413c42cb886a298a0fbc08d0b8608ac36386d10dee149c2fd85ff14ce07dc60641b38c6e170c11582a3009206cc003800d000606e452e82bd04ee09f413f833f0596295436f8c770d3e364c0298a6513e61a945368459031a02c2352c2bd08ca1a946cd8a690172113c7c0818514ad149e35a844f08b229a453685270372297415e8d291515149e31b85c304560a8c0fd86d10ece17da13cc6370b8608ac15180b100da01ac0038a5d14aa30140fd833f057a09fc36882790dee17ec31540b185461e2c10f81b914b202c452e40018b8600044fd41f78456024c0fb84670a8a367c52b81850312149a2a2c38708c218dc2e1822b0546366c52e86c70da231ac37b869d0c5617ec75d843514c6349c2a289f283ef18dc2e18093054629a436d8a6508c20e1c3908be914c207dc6cd8a5d0d8e1b4439186f7197218ac21485fb08412fa60c7818b0a4f29b42938a548e430e1c230863717d2109c21485fb08ea1ad43a3872083ef29a416086430c6e0a8c0fb8cc714aa061452b80b904ae2232663c5c30126149c536818914ae034c0bb8dab14ba1b1c36887230dee11e429d862e800300040038d0a986f01bc22486a88ed70db453046e194de1b6e1208639054e02bc36d82cb0b82112c370876b21251b8631c82a7015e1b6c16585c107be1d8c30e85f28db717041ef82a70c7202bc22586df0db61b8463b870f0e46364c1e08d1f0c5e32e423c837706fa14e42fd842914ce3d745364bdb94be18e410e80af07c229bc5ed8c018e0e1a846c9800500a52f6e2e08b2d8eca17da56dcadb0242046c26c801114d60f741f28a6917b627ca56dcac113e62b2e09e8a6b07c629ba561c37314bd2b061f38a6e95532fb41108a5895170dcc52b45698566113c1e583cd099213a426e85bd14da29ac340818f0c5e36b43a2876c8a8b29c45ea8bdd099213a426e85bd14da29ac22c8a8b14c20acc340818f0c5e1db43a285450aca15a452b8d6102723d22545ca71017a11746cd8a5d055a2f542748a6d08b213745358bdd0b7a13946008a6f013e0afc15c8a5b1e8a297c0dc8599045607ec36886f70c5617fc5338db11d76034c21a8c3714c629642d683ef21312a2631a863714d2297c15c8cbe944f113c054823f0c7233f402b4a21813e1a2422f864494330b6432380bd04b1285e50b8a3f07c22e8250bc3d507b6292a493c7e7064e23b2487c92706a6250244fc35706aa243a44bc4db09a61982273c893112e0d4c44f44e189c2139c62147b38f6608623f7cfc520091ece7188258885f1ecc3f7442b88562b6c2178a68885710cc2158a66940302a46638a00942b112c2b683dd08f1284600a83cc941b154434444259eba1094554906a8e3b10ac50085ff0e3a1c442034a098082043a500c42b211527ee15882310d5127e601b8062903f0e041d8423984722cb41228a16847308e411d8a26901b203440f89fb045627e240fc23104862a22406ca91151628023dacacb142228523d9c7b31e16207a3d1c7a30342066440647a38f6a067c3d142239412088c50682291585281e06c815c8447) (ReplayFast.packedGroup 6 0xd540aa40d581a6295405c8a5b01aa0ab400b8dff14ba0c3c15941d18b7a29c40698a5503160d4405c8a5b009201ac06b80d5055a031c00c8011002e19842cc85911bfe29741a081b906620d6c12f826304fe17fc53383e3012e331c35c821d02aa07c428c8a5917f6074453686910d0225021f1c01908b2113c22b8a6d076f29a453284e917a90d6e03582ad018e1b5c63686b90d56055422b84530a3229946068a668567062c1a8804900d6096c19882010682244436686e90d2a1c0c314835a81730acc089831514c202e4105836d06de297c18cccf914ad02e61db8a6505660c5453081190632034c52a80d701720284054809f14d2116c22f8a670a6229c453686910a361a044ac89a28173034c52a82b3062a29841db8a65002e0854538804b031601ac15684570d661c6405c8a6907c6027c6cf80c315850f8e534845708b6117c5338a6d06fa146c2fe840a8173115c10e80b913e60f8434b85c114dd0ede0698a5505660c5453080d501ae0c6433081190032173484d83d314e2299c2328a6d0a621a4428d868113950ace06b80d5002e086c1598a650b9a173c33042b3802e086c53885bd0426034c52a82ad076e13841f189f30d4217140c68a6d08c6117c5338a6905662f6a350c457018e005c0548a6908b6117c5338a6d14de0df428d83e7077a1e243808a5d0d6e1c446f8840b0c030cb483545c587c627cc5388457043a16f403585c487c70edc02f83e31585138600b8a710426027c27089f3017202f453444e1813e028400b821b14e2115c109821d0b7a034c52a806b055a13842e2cac10d2d138604f818514ae367c6d38bda855b0ab453842f99582015a159ca650436084c62885bd043a0f8c52c89f309c229ba156c2b314c20ab465b8cf5053e005c17c821b1bf20da217cc2b314c20c5467a42ad94e20acc530829f0b8a299c230809f196e33d400c8011002e0ab41538a5d14be1804350821b0426173c169827505f2437a350c5c514ce118465b82ad14ba180400c82f70d41171667a8d190b8a438268fc33f14a934662008cb719ea0a7c00b8aa1043532de67a8a71055a297473082b3196d33d663f8a5a996f0ce45304c7f856229c263cc6891847195430145f98b860ac411881fb0da21c8c37b85f8980b16748258bf38b3a006c00b81231bd20f2433b8c431e892fc61b780bf14ad2f8611490709597296c0da8a651bf61b443848acb17c229b42658c0497c309245348c05142b02a452d8a65036a37ec368872300be295c1708a149597115c2e48acb07810146052812f00a1256e1db85d4914b1b4463587090d3a0ef40028054836304ec0d843e384961752124c05f14ae09244ad8a5e8493117c05e824914d615dc611848e8493117c3828a6514de0f8c5f08a5f14de02f45328a710c6e09246248ceb14b208dc0a2424994de299453885c114be02f404f8bf120ea09241048a5d053a296414088a497e329945388a5f14b627ec1284be180be295c4adc26118c51c1638283890032017c52b86a709d2048c6cb836f06222982382c46519bd089614f82a71de6297a056c225045629645f68a5e815302a40568704929b08b4349476380ce27ca3b0c27d084e0cb467a40a78156029c382ca5700be27ca35aca6317ca2992120c24114bd1abe3a2870489af115c22c845314ca29b426b8a668d433fa41e5437186e2297a2a2cce714c507de04f8d9b053e0afc15c8a5d14b6297c03681b921ce07ec0538e030da207dc37b83f90d6a29a42ff854514cd17e61588231088e119422e84610c5e29b45348a6707f202a461b853b08f117de2e083e7196e0f022f9c06313e5149e2e28a6121b62974047829f018632ac65f845b14ca29c453385c10a4e27cc18a82bb18a208742708a588a4f070c29345c5856629c2293c0bb04960adc10a806314de00d401b85d9006e298c01a85ad14b2092c15b823b10d20fac1ec8a69197e299227bca5708eb0c5463143bb889600941fc85f10d461c8c3508765015229c431a85c108ea186c2f94379862a1daa170c63514dd051653183791a3d02e612586e114bd019e545805f80ce051453780b91caa29ac02f8a6509ee29a462481390b5a221c2ec8889036717045384139806a31fa02fc05f0173087453780b9047602be6758a5880bf019c05c8139015e298c02f8a5f04960adc6558cbf08c210fc215887480bf019c02f876a828b017c530824b21d1019e0338139015f00dc357406794de296c53885c30562019c10e8a6305c2051453583ef015e093452f85f70ec231ac38782af03f6439453081b30bf6149a0a2ca7105c2298c5378a5b00ce08740a283bb015e0fac534857d1c2d0eee0a28c7885c3298c5378a5b0b86019c10e86330c6a18dc5348a5f049a29642d68dfd0da21c243b382e114d615f45f08a6507b20de42e242e187de17d2033c13900cd02be52c85ad2131017e05c82e100c60b8415f80b9043a092c52f8a6f015e027c5328a7100be170431b8a691a522fc422d8a6d14d6299c1f184cb07763c242fb42e1806a00dc53182e1043a092c52f8a6f015e29941bc8a710c6e347a170ca6f057e004c10a803714c600d452c80af0b5a08ec2ec8a6507b221a2057c0b9057e027c22e8a6914e218d42308a6708ca29b422382e114be190c12080af0bf229ac5f98a63087e36841f5894c8bf3)))) (q (q (q (ReplayFast.packedGroup 6 0x16f41878200818f023436480970162297c15b8a5b0572298415a8a5d018e29941878776818f025c04e8c5a811b034c52a80970162297c15c8a61056a297419882b714b606e4046809d055a031c00c8c6d0d6e098c0aa85fb0bfe14642138a668163025c0588a5b057e1daa058c09701320044058821d045217ca058c0a7011a025c04e80d314aa01ac1568019016229b422c80d513e606ac5328cef014e331c52e82bd1c6a29820d5c0a70b92087c52c86e113f629a206ac08d0092034c52a806b055a1c0c63b86b118c2035453285c91bf61b3c0068003061a0f0c62a84c9024a048206ac08d01a6295403582ad012e027406a819d19da29bc26e83fb14d5067635486ad0b7a065e01390ea81ab006408a83ca81630064058844f08ae0eda058c0a7011a02c4530808d01a629540358097013a006466f8a650b9238d2058c0a704f229ba046c097013a02640698a55055a023404981850316295c530805f1cae0afc53889f314be296c11480b114ca2d3c39083e514d202e60d88a6a816307dc537409781a6295400c819703a2299404b818d19be29b204bc197013e025c52b8d9f14e2369c52f844f033a028406a8a610172296c0698a5500d6097c058409794e20f8c0698a55030a097c0d58a6714e206740cb809f014202e452d804900d60ab40638019002e025c35886b90e8e08ac663863114ba17ec3b0425f83a229940cb801919dd08ae0698a55030a065c0e88a65003219fc67780b914b601240698a5500d60ab40cb809f01421ac43a380970d72074453281ab14ce29c40ce80d514c2031c00c86cf061a0dac19681550a32109c2fd862b151229ba0e8c1ab14ce29c40ce8197013e028406a8a610172296c02480d314aa01ac06b82ad018e00642e4845704be295c0c280970d6207443678d370f161ae43a38a6d02a60c3400685fb078618c429e867f1d7605520d5ca71033a065c04f80a10172296c02480d314aa01ac15680c7002e114c0d5867f045629942e4825f14ae061404b86b103a2331c35c874714da29746f886010c61097e050805f1b3e349c5a789f28457065c00c83cb035619fc5388453032e027c05080b914b601240698a5500d60ab426484e914da063428d80970e8a151a0d5ca7108a6065c04f80a101aa298405c8a5b0092034c52a806b055a031c1158a6503560464274836b14da0cb40c68c691be106ae1158a6514e2114c200819d032e027c05080d514c202e452d80d314aa035c15680c700320f4c2de81ab211629b2115ca710172296c2e4819d032e027c05080d514c202e452d80d314aa0ab40638451035629b40e8818514ae017c6cf8d270d2627ca0e8c06b0d9e425c1868ada83570124035818d0d9e025c18686b906d60cb46f8419d832e02e452d819d14dd065e05c8a5b045602e452d81970356297422380d514c2034c52a81d114ca11942308a6d14ce29c40c685ff1941074612f8a690172296c0cb81ab14ba29c40dc844701a6295415680111bf617243688cc70e1206340e88a6d06fa118c533425f832e06ac52e84470172296c0698a55055a117422f8a6514e229b42e4818d198d065e05c8a5b01a6295406b80a914d229c422e845f08b62994536853114ce172428d822b032e27cc0528a57036229ac1f2895b12a9065e52a80a914d2116c533845f14da146c22e8a7100be060c2ea805f14ae02ac52f8a5b015229a422e8a650b9220cc43f8197049a1fcc5658a5884572fa452f822d155227ca0d5c4470172296c0698a55055a06ac0c6818514da295c232845f00be29c45328a6913e61724693894c8357111c04d80d514c202e452d804901a6295403582ad00221ac43818c610e8e31dc53881ab08c2116c5328a690b9207440068dfb043a2fa452f822b0bf61bd4315422b802e0ce413e41d1888e026c1de877507ba32e44f941ab81a6295403582ad088e02e452d8049012e1ae4538870318ee026c0638011002e299c0d5827d065a37c4536846508be299453485c906fa329c1de89f315b6044c03041ab94ce29c4223806b055a012435987190e0631dc35887470bf635540d5851b14da119422f8a6514d217241be862b077a11ac20341ab888e0064008840b08120dec21483af14c50676115823114be3bcc4f941538a56109a06ac0d314aa062c05c8a5b055a031c00b8a7101aa0284054809f14d2117422f845b14ca29b453385c90d02146c0e884cb14d6054c3b6871521221e042fd8dff14b9054e0548a6908be29b422d8a670a36024435c874502a6150c0b38565033a06ac52b41d19b6a1abc3bd40d594e2034c52a818b0172296c024806b055a074412f86b1012e1c0c630874518ee035426482b314ca17241e1800d195d0ace26480d314aa062c00c84e909ba29b453586811b5a2f7453440d581a6295403582ad031602e452d804904be1ac43a38c6100320acc53680d50b920f3c53240d58d0202e452d82ad002e42442fd8dff14ba080418680d4856702e452d804901a6295403582ad0316097c3588c610032340c53285c9061e38d47258be9045a296452f8bed13e5097e22c845708a629b45328a6709d2426a0e8ca710172296c02480d3003216f40e886770ce219e406a825f089e115c5348bd514c9097e2fd85bd14e229540c5806b055a1ac404b87470d7218c43408a6d2162062c06385630a32) (ReplayFast.packedGroup 6 0x1d1434e808f00ae04940d8408f809227cc1f983fb14c629ac66d84d71b5e29b202ac05314e201244f9808d1956111c0478a6516560f9c0548a6908b6117c2938a6714da0df40fb87090d4602946288a59004a42fc02a40a5809227cc1be81f70e121a8c03783e7056e19e4105825f015a1a5c02a80a5024a0c62054c04913e60f9c04680a9028a296462881bb0cf2213c53182ad004e1c2435185f0811f111c0468465078a0f24536808f003e00741078bf2811f01244f982b7197e29a41fc8635015217c435187230f0a11e452b85650ace29ac09d851480a701244f9805314b6091c15b8dbb14b2023c0a28a65197e031c534408f809227cc046808f024a430c08e8131062a19ec5358a6109aa02e40cbcc430429051602489f3004a2bc4533845b077629a2029ca71009227cc15880af1962027c52e81d30d8e31ac34e805314ca115c05d4053809227cc876804913e6065c02940af856201244f9809d088e02bc05d8a65197e11942308a6914da299c31a83f9186e17e40c6818f037229545308a5d067e0a240da8a5881770f9c34940af809227cc0468201011e1c1c0928c6119ca046a056c04913e60234013802500cf298c52c8c5103760c4c4274049809229c202fd0df14c101260248a6f00be16f42e185c114b629940568a59200a026403340ad94de017c2e08a650b86296c2de8049015a02640e28214815b29bc024805f0b7a170453285c314b6019e0318d911421017e0338a6914de017c53280491892298c1ec8049189202f45378ceb14b216b411d88690bb221aa033c05f14ca29bc36d8a5f017618d40248bed13f2296411d814480bf01245378067013611742308a6914ce02bc52f805f17da27e4531843f1b4217642d683eb1291017e0338a6f015e297c02f8049015a364452d405f80be295c2328a6d08ba29a42b58049044a160c441422588c2299c22e8a69013601245378bed13f216b421f8da10bb221c2057c06708c2299c037805f14ae1194536818908ba29a42b58a6f0c6a02a4223809b00920b041538643015e1e6c23b89f91b4102be04d804914de08dc057406794de019c120806714de02ec65580ad14b5019e1128a5b00ce297c05d8caa844b017c52b870514da092453083710e0a29b41248a610d02017c52b818908b2089405d8cb114ba1b1c66386cd0da202a43a286f714d218bc84886330bfe123c53385651a2a3662124c45914de017c52b86a514be0ae4779404980be295c0338a5f009202a45348249055e32fa124c06714be017c52b82491de60abe15c8c628493299410e806714be093452c824b14b629bc02480a914d229c42e18dfd0da21c24046845b14ce36d42648acb023901260338a5f0496296c63f8a7114de019c52f82491de6111c1258a5b0092093452c821d00be295c2e18dfd0dd20abc381818914da117c2c2846514d2285453542af94de296c2e1806f0f42299c23085d48493019c52f824b14b60874537805f14ae0a7c15c82b514e2298452e85c3030e331c227845914d2092453642ad88960f5465a42798312295a11eca5f0c7a029c2308a7114ce08f40dd81c314b2297411b86d2847b1184533846514da29c4053808d0436085410e825f0ec60fe411e425f831e438211ec04700de0a9c223871b0d5a368400f837f0039031e0638a6d089a02a46dd8a59004a091c2308a7114ce29bc1fc823d0c6a014c50086a314c61c8c1bf84790ace29ac26e83ce818f1194123846514be031c27483d2818f363453583f701520ddc1bf838714c6299c22480c7043a36f452e8a710c721c72063c37f14c6009c1c38a671b1a29ac1fb80c71401091e655804d817e295c0968dbb14b2009405f8a57018629a402680a1011a08d4696821d009e29bc53886a307f20b8439187851a3629b211ac0bf09ed014601280a100a2014c52b8235017e297a118c2290546029c046869f0dd2015c0588125061a046a115cdb114dd087e1f283f10d6907ce2c985b88123367c561408f814a295c02680a714be02a45348091011e074c65f8cbb040229c45328a6d0e0e17041f38c610eca07cc12285f70bea007c00180250b4a07ec52c8a5b0376091c70341f3811a1324265811d027629aa0e9c9f3014e297c048808d056e0ad45388a5b14ba170c11886c70da21c240e98a6507ce36cc45284c9024a04720e9c9f3014e297c15b8a5b046229c42e182b514ba1b1c635869d0da21d9c36687450d2a1b9c15c8a61014a295c0548a690362049409d8a6b061e02e41fd832b0bea015417d85a503a6007c0138a5903e6087c53141b1811a047408d84c909d20c34536868119461dec365832d0a32059205cc9f3014a295c05c825514b60c3c0538a5f015229a4048821d14e2170c15786cd0da231ac37387090ece1a7410082cd036229ac09883fb00aa0cac2fa88a5003e009c17d85a514ca298c0fa821f980a2f92100c0a1015229a40538a5f14e232fc04f8a6508b607dc1be8a668173029c52f80a914d2028410e82b7048e092c6558cbf14b227cc22d8a7114ca00940528a6707ce295c1be81f70e121a8c02a8131017105960b28a5483ef0f9c6c941d19a6e42541e141ab8aee156a06ac45d14d1031e31c8a70816308a45f0800303f1025e232846114da146c533408d94e2025c0588a5f05720ad415b8a6114ba296c04686c9018e)) (q (ReplayFast.packedGroup 6 0x2c52d82290006132400080a1061a001453684d914d60f940da8056800b0a8c02489f30452000422a80270312295c6cf8d27014a02c40028d0d0da1009e00080a101a9002e52f800b011a0de408d400b94be000c00080a1013201244f9808d022e009c53284dd09ca13b42748a6b188637cc536821b043a0f1c538801d14de116400f863700aa002a013c003022e049452f80010142026402489f3004e1a748528a590376084c10e82f8804f1bfc001811714be13240138a6d1e1601240008099001216f43d9400988aa1bfc00080a1009227cc02383c107860f840048d9f04f21d4a013c0030992000404c8049011a138c2758d1b1886367c693821b089616f41e04003811a048c0138a5f00060de452d4003800629942b6802714be0a8c02489f30452000c532808d0246047404a8001014202ea013c00314ca0234091811d012a04941868001014201244f980c314d20f840138a61062a296c11680570d3a31ac0fe402797e20002001c08d0246047404a81250002026c02489f3000605146738027018a10148494027811a047409281230002028404d804913e6030c4e18a5f17aa2bcc15482a50b3619e402f8a5a8007023408e80010092000c005cd9f028d000e5388a6b0016297c153800280170124046811d000202fc0a34003809227cc1fb8467011a048c08e8095024a0004050809b058218e406281a7047e289c02b85670d3a29b438785610cfe19d41b6862f14c216f41888f70800301244f9808d00a6024c532800114d2002c001846514da29c40c48a57009e009c0a28a6b07ee159c513404f8126299402489f3011a049409881b10239000e013800114d2031c0498a6500a602b452d82a3009227cc114808d02460c34027869d18d607e40ff80030b7a426c6688a6714c6023c538404f804e0004534809314ca01244f98053015a296c114804f0a89009e0008a69018e024c53280ad14b6014c02489f309ba13a45358a6d07ee159c118871f0455002e0008a69018e024c5328053015a296c151804913e608a4053806d14ba002c531802707da013c356869d00de001c6358a6703f211846cd830f14c1002e0368a5d000229a4063809314ca014c0568a5b054601244f980a7008e0dfc005870300de299c2308d9b013e298404b856917f9025e0498a6500de299c2308be2801701b452e800114d2024c532805300160f346cd809f079615a4530400b8dd2024c532846114ce01bc00583cf0b7a061a005c04913e6011c02980a7018e02b452d82a3012629942308a6700de1aac35b8229013a01b452e80b914c202bc33f83691a960c34196833f03f22954005809702a902be2648053015a296c15180a7009227cc02380c7012629942308a6700de1acc37b8749045200045348a710c72315c13f846514da02740368a5d1b5a18b453585fb09a6136c85b406d800229a4063809314ca014c0568a5b054601244f98229014e011c03681b9198e36dc38185bd0db21d1c34f804f14c60dfc1da83cd14ce29c404e85ff0c72098c316835519422982027c02707da17c2000c09314ca117402489f300a602b452d8229014e063c0578d9b14ba05442de8be514c6009c00087130d3e1ba402781b3196500060498a6508ba05442de83cd06ee2bcc0008a6714e2063c0578d9b14ba02343c1851909d229b40c4818d14ae29540bb815e82a300045338a710126299422e818f015e366c52e85ff015a296c0dc80c700a60a8c02489f30452023436386c90da231b438886f704c618ac1968633091a10a4204851902a205920c7c00114ce01bc0c38053015a296c15180a70002299c037804913e6031c0498a6508ba08a40ce85bd15e6087c0d84187818e014c0568a5b054601244f98229014e011c046878b0d9e000c18690bf18a902be530845d031e061c5368a570d4e13a42bd8dd10ac10006056809314ca014c53880af14c2031c52d82a3009227cc11480a717fa13742748a6b14da063c53783fb000106d6024813113e502be0498a65070e117402489f300a602b452d82291b3629745ea83b50b7a02bc3638a6318d6009c34e8be107e206c626e8a6a818f024c532808d0362031c08e41b18126299404680950246031e2748a6d08b229c2049c08d0362024c06384c9023a025409141b3861a023485f41b1815a296c2b6804913e6014c11482a3014e02ee05d8a6e828b04ec08e40c7828a114422a8a67018e29b20a2c053015a296c151804913e608a405380d58ada0742063c0c714d2117c02489f301aa0f6c23982cb0915035602980ad14b60a8c02489f30452029c5a78a70818f014c0568a5b009227cc3908a70815b02b415f8a6101730db402940af97561b7a056c053009227cc0568a65047e02ba056c0ad197a29a2057c04913e62b045378053014e01244f98a710b8218dc5968c00815b014c1608a6f013e02b411e8dab14c902b602489f314de0fe4029863d0486119c160808d015a29941e4864310da082c09140ad9b56014e52f805314dd02a621a848c814b0f842f8408f88ce0fb42158a0106f617c4310869d0dfa101a02ac3f70ace33f42f84053809227cc02985bd00aa296c123808f03662992047c04913e6031c06a4055a1ce014e02489f3048a29c402489f300a6015452d85d5015e32c404f8a5d03a60ae403686c714c21b343748c6b0d2a) (ReplayFast.packedGroup 6 0xf041df43c3877635d21e0c3191b7d0efe1c3801f068a0d3421483bf077635aa1dfd05b068a0d241a6812f06e23d742c990b51bcd0ef63d581a1104d0cce5e58f66803f007c199834906ee15247a64333803e0e1c30883770a92438c1a485490b2642d47e8401f8c2e0f044cc83c10c2e0d144a283c1077a0e1c30b861b0c2210a4251834d06920d1413f8969149e21241ca859301da41441df81fb0e4a088419289f1039e1e3436e8fdb1bba0bd4502835503e6433480c89e9066636a400f900287830e1c30883490782265c2c990b51f8d0f061de83870c220d141e189430b2642d41e043c387860ef41c38611069a0f14423896701da0e540fd81cf0b750f1667d838687870e1c21484a3069a0d241a28c111eae433483e83811a7a10920fdc4bb0dca07ea1e0c32510c50c0e3728302877f128c7248a071d550ef61c386110692241c214901a877713641b843b7913e243a1c3c61b0c2e278c1bb855304610dee73183799a820da21bbc34d068a0dc66908d7c86d737ac097436986aa41a21adc801064e240206cc0d902c50d0624c853d09990ce6645866f125d0cc624c89df17750cae4d089ca863303d407f801c862f13d4743431387be435a188c413219d004600b8010861f196c818430d9f0e37420a5c31502950be609a909c85c3166473e42cb8b3a42ba15fc1c121410ad633b85d6856719fc7d842b18ce63e0a157c49b1b8d0ab605b8d30821b304408642a985ee3fba151c44f1f0100460088ffa85230bd47924287820e042c0208d748153116c054405180a2285c1f283dd07ae28f2028c051050e0fc41f48a42850f2e641fb8a3a80a301445cd42818caa197406342798296374213bc1011b7d09ce2ba826388ce190a12fc5330d1109262b78c470a39091e29c8b1282f714bc0bd844084870e8c82d85b50cb6165c2628c211d4509066c18974847b0e6460e423b8aae1a2211cc20f039908de2868c28846b00f40bf423185ae1902115c3611be901460288bac8453127401f8cd682e303b40b8422587560ec401e84408443242418e892c843f087c4f4862713d9087e311862513cd084e4f589f10c4227ba100c09f0aae14b42948d170cae196c749869105c6182a0ffc417217212ac08480410072376a0fec273039907ee173830283f30afc10d41f785d635420e9c55503a3128c6a941c589e6361a0dcc3551905029e6648608814b029405341b589b204820d9c2d50c8106c62c5866b0ca5067620b90b8804f164c02381f31bb606f401d8291004d063e33587310eba19220c6c79103131bac39e86510669061e68783ca82ef004c00b810882cb02640d4415f808233a20aac0b30111052e15f836280df01bc0a540d181a23a620a8c1010986051632f849f09423e44185413185d6410c7cc412f82221bca06ac0cd02bd031e68783ce817712ac2548bd281733f1449740b18a6e36e428f40af9342276a052c22f047100160028e0f014a278a056c917063a23aa053c239045a088450e40a58b4a383c7d24097803638cc13d4095882e181a049c1430f0d024600b801103e1019601a8064811f0e94262408d85d603f4185406d80320054083406780ce20b407288ee80cf039c074881880bf118c04f400980122a445438281151d015e29a89b480ab26ec4cf89c880a713142894051942e0fb4522404f941a430404f404d893642ca024c5150985011e20b8608804f020c04c80b7092209da012c01d179e3e5a006c43d0886002e05b8082801300245ae82851669002614382831661001e26a84df188500164b085dd12d1000e0dd884e8003000402489f3000a02fc52b812d001a296c63f800d14b60024635800b061a009c10e8cb314ba00040028025000619ec02680bf14ae028402489f3008e07e400387531c9e061468f4027801a296c02489f3045a009a026c001062e0012013c00b004a000c08b83431bcd00960068a5b001231ac005830d196629740008005014201244f9828914b231fc64d400d8016000411a8004801700140018001009227cc0058a5b009a19dc006400b811a046c0008005017e000c024800b00121bfc0008005018629a400184c9009227cc1f0844b0ada0f02006c08d0236002437f8001000a030c53480030992026402489f3009a31442de8a59004a00346f984e514ca0c5c6ce400d800201244f98005009a16f40618a69017e000c264821d1a56002e0a384dd14c900260008005018629a400180a1009227cc046869d0012296c0268677001629ac26e84d514ca310c1f0800d191a42fc10e8056801b000400280bf14ae002423a8a5a8017000c000804913e600140048a5b009a19dc34e80bf14ae030c53480a1011a0fdc0978051202a019a004c69d009227cc1168001000a02fc52b80c314d2000c050804913e6002453584dd14ca0f84096805680130fdc0978056800b000c0028a6509ba29ac02489f300160fdc0048a688017000c0028a6509d229b426e8a6b009227cc52f800b14b608c438f800914d211342b3822a8013297c00080c11515001652f800b14b60a8c02489f30452000c26480050d3a1bfc63580090ada07ec00683be8013001434e8a5f0016296c1518003099201244f983e514d615b426c800914d9001602489f314be002c52d82290002028404680050236049402b83e10121001602489f314be))) (q (q (ReplayFast.packedGroup 6 0x37241a984f10daa0d940b0831d121623e440e879d11e619a4075814f009612cc64085330a8214fc58286f10dd615fc2c08bd9055a1e6437c8191160e29d434283750862028c15380688327266c076884a8317038c074800f09e21b5400f834d06920c7448588f9103a053c64086ef0de21b043cc808508563892074c0e3068a0d241b540e3869200841a2834d003e003c48986d51f1e0d54074853311be2084490814f01c60da2074c4f10b02064407480dd1b92061646f882101da3ae2074c8df1f0a20840a78379187d039e3a187410de21e5c1dd40e38dde1bc43a087990c96147a070c3670572191206fc45d188902ae148801c8043045c010408591f230fc40e406b8c1a241a010c00f09e20d341a48021080e153c74e402186920d34010840500d60d241a6801f001e008427880850a66101a042c085064e1fb43d887f5029e125c6f18368810b1f541e5819911f201c61aa814f187e1aec3c686dd077501be00c8015021d01ae1a4834500cf045c1e9404b829e125c015cde32145003e0078117003e0d341a483451f0a00ac1b8814f1da500ae007850b068a012c00f834d02c22c240158295086d00ae007850b068a012c00f834d02c22c240158aff051610da015c00f0a160d1400f834d02c2012c584802b14f60a6421b402b801e142c1a2804b003e0d340b08b090556096c57c83491d62087413f807100560a7416a82210c2a18340ea404b8daa0d92017c1d703c20072016cc111411003e1a68349001e00861578c091b91003e1f1867f084a102c00f834d06920d1413f810b081215340b084e9005a2abc56a806b009600842c38a8515720214149829b05320ab40c28add158e2af45648ad308a20df415081b7005e02ac0078c8e8043012c1a2834d02c22abc13f81650af606a45fb8d3506ce2b7c05080bf14162acc000844b159200840c582a5085a01a42178adc805b0d141a681610692042c33f80e700ce053c586802d02ca34d40748367156500b6025834506920d340738067029e05840858587150a0214149829b053202dc04f829f15ee2c3c5808aff15f202ac01681b701c2064c06f806e81c3012c07087cf032a038c03740e1809603840ca806e80cf019c3f480ed0fa103a61aa80e781ce03a43e6442f885210cc6fb8ad2885b10b422440e781ca039c47043e388160d34203842f084a102c00f834d06920d142a78161087e161c226844703321fdc0a7844f1a12042c1f18aae889f0ab454280411811111e226840b087e0d1400f834d02c2153c2178425088e2bda226c3450a9e1134217443f803e0d142a7834d085e109420581a9017e10fc226c3270fc111262248068887f153c0b2836702c210fc5848447829e3dda21fcf77029e10de1b68b00885f1094205801f069a0d241a284090a9e058447d87d711ce06645de814f11ea2bdc1578c0b1b911026205840888570644827440b869a0d241e5840b0692141c00f834d068a10ac19384050fda1fd43ef8dc505ce053c39286dd206d102e283801f06920d14212842b085e03b421b86730a9e1a341a883270fea102c3ef44379016251c7de89ca885f0c9c3f6442b91e6239447c8fbd0fa910961a683490795102e6e282e7029e41fc3924409869a101e55881a90b01101620290c501ce039447944058fda1ec407687d487c7039421743d391ca0c9c3ef43c39f3a23f21ddc64d206d0dde1a990a2850f3a7c48441c390121854400401f850e045c00f4051877e278c3078e58803f0d246f38349003e249c1bb8549069a06b41a481c302160d1414383bb09460c440288faf05220f0c1df8f4907a63ebc1a683451a420464542801d03c2434472d89ec87a70a1c028820b06ee154c1c3829b199a094a028c34d068a0c441bb854906920eec2a981c3079a348437981ad1e92042c7a58051150a0f2e1e5881c80a3333421b8d7300a10f2e19387b0878f221c1e2c32512010f0e25185991aba281c6ee43c18c1e3a021dfc615054718344f04287a1920d241a28371050e0d4c05c428786923ccc151831d068a0d241a6801f03860a1c1b884f10946142c48c892f10423e247588eb901da0dec0a4852b1aba14cc49589750c1e1d2c492878d1f5e3272151c34911be0d24485827f068a0d241a6828706e20d4c17484f1077e142c47e879d0f3e20740cf82410a6614ec6be8149206e1bbc37886eb0ea21e6437c85751d2e0dd419082a28483090471243bf86920c8c3ea43719f9e2392074c371104603a43d4437181da03943ee428786920d141df836b077e0c741438349068a0d341b88f88850f0d141a682650692242c1df85650386128c1a68349050e3d3429585331c4a1e5c3a8897510390efe1a488df068a244c1a2834d04ca24bc1a28349069a070c13283bf0aca0d941aa8821123a067c0768f4f1636332c56743bf86e23b4446e43718a920dc21b5c31d11c90a1e1a6834502920d6464086f10f3230c4299837084cb348472441c386d634941a683450622128c1a482871e663ac42848dbf0782075c260812f08720e1c14e81c304ca3d0c127428786920d3414383bb868a0d341dd436b868a0d341a4801f077e0daa143cd6b022e032c143436b924e14241b58dbe877f0efc1d083c31ec60f021e1c3bf07460d2400f8926877f0d141a683c2870f0b34169809e803f0e1c00f8f6320b6) (ReplayFast.packedGroup 6 0x38bc21e41fb836e25e430f88cc836f187430d88b282e33e2c075c8cd0c262782010c349069a20740db834d001e20c4010866b108a21241a4881d0c2a05c2034d0b10ab500861a6800f106201a44178849105213d40fd882b004220ec30a846f108203ac14a8393182a183439388470e9a15bc29a8d6510690a561a688490c2a0a7c420402789ea305438583fc80430d341a28825052a0d34034882f004220d40078831109220a427a8495069220741a2882505ce009c1508e2b1b9a1c9430685890dba41cc42342a1869a20a4034882f069220741cc817182e22102013c34d00d220bc0108835109220a40078831108a1854420802707260a7e2da80eb8b26183442340278772178c27a8e2b183a2d1c397853308ce18ec37d4021869a2124010834d03f620ac0348349103a009c2c4829f108e03ac757429f8322105c023844104ce3e7a013c34d001e20c4034882f105213d40fd882b092a0d2440e8345104a0b9c3b7877d0e4a1d7c14f88471af2009a14fc849140605c442241fb869a0a7c1a68349103a06de0d98eae80d30d341a4881d1d5e0d34034882b036e07ec30d90b510810a7e30b884883f7164c0fd429b84d6168482941b7869a211c0348ee281d716342c788411f5e2112034c0eb06920d341e5850d103a0c94407831d10420a6c42481b7108e01a426084c7093e128418c802f04d63eca0dbc34d036e3c4a14dc2d5190909ce0c385da836f03ac1a68349103a0c941e5880f0a1a078c0c4d0b30cb6356a075c34d069206dc07590cb0312078c6ad8e190b2a0c641e54189869a0d2476740eb869a21041a4881d068a2094173800f106209cc0758835093206c430a884503122122075c34d10820d341a28d21069a06dc24e80ea84e70d3442081b710760d2440e8345104a0b9c00788310de209cc4248189108a20a42c58291106a127414d9069029203ae6ae80ea8537209414ac35106a60d544108df510950a4627c84990a6a32a2139c34d004106de1a6882b036e07ee30d8840836f0d3441581b70b26184442341b7869a0d2440e90b51d5d065630a884883130d341a4881d1d5e0d3441d8345104a003c41882d5061a191c414884b08ce13e43338355048d05c67d78eae81d7183c42340858b420732034c3a300431854420400f801e06cc148400f80d20d3400788491d5e0d34007861510821834423801f8b2642d2007c00f00d206dc00f8069010a3c3c00f808512ae007c1a28085127601a401080ed09fe06240b8808501d506260e781e303f60e644e04171804213fc00f8085033e01a40b889c708de18542ba89c10e9a07cc393839320a105c601084ff010a01a40cf801f05aa34f44e0839920a21c9c3a6827281d7007c4e2860d0366271a042c0eb00d200840cf8345029e0214393874d063a244c33d893109fe15c46b6829b0a66251c1b08d10810b0d14075814f004201a4076808481d701a41938345003e01a40cf802101da05c435f87290d761cec36e831d01d6062405c81951b86045c405419592760dec4e54189868a007c034819f004203b40b886c30d7e1ca435d873b0dba03ac1a887550ce61a342998f5912ea13fc4ab40eba0d224ec042cfd51b890086034834900420c9c0ca87ec80cf199429b868680430a441a6801f00d2019c1a48345053e06241938021029e3e12010c49b033e008406e837b063a24bc3ed89170a1203d4260816301d6332c17c808483130a7c0cf800f069a007c0348067068a19ec08b81ad02c20c9c3fa88050fc6053c0c4849b01ba13141c98d6100d213241808ae9052a078c5778f1b06da162c2ef85b10eb241a20c4c14f1b9e0dec35d880b0dba0624834429f80d20d241a2831d07a6045c489429b833e25d46b685330d1a251a148c3491bce045c758428b8b16098e1cc8dcc83ab066c2808bbc810b2bd450783e515ed01a61a4801f001e0d341a288e5103a23f40cf88f9029e07540348085121106261a8868a810b23e447e808503121be43a683750ae60b04131408586a20d5468e890a80d3207447e819f00d21d34145857280d3239440e88f9029e23f40cf86bd0e7a02147ac80dd11e601a4072428b88de23aa0eac349001e14cc00f88f911fa14dc656890a83172424072c6151201019e007801f069219dc03388fd11f2039429985370d12242a072c349068a019c472818b003e23e40a7800f11fa0d3407281d50faa06243a68f3d12e9075647c814f11fa067c0ea88f31e9a03a20eacdbf022e037446f80851a820dda072c8e50cee0d441aa868b1215019e1a280e51f9e0d14072834900cd039600f80e5064e3acc08b87f481cb062c00780e5036e0b9c1a4814f1b9e0dec35d86dd066a0d440ea8dd11f1d075608b83491ba23a720dbc31d1246045c7ce4195822e3ae2072c34d03160d2406e80ed01ca10141a48117004103960c5800f01ba03b40728195033e0d3400f85bd06920d1413f8dbf035a1fd43ef814f1e660c941808de702c22ba47d7820b051e20045758aed0c1e1dca0cac98b1b7e1ff20c5c349069a062c08b83ca83230a4c14d85b91ae618220c5c349069a20741a68eb481d719cc1bf8f83079903a67ac8e7f12e9038e30d892680d3126c262903f075201a4257802080d33f7c6ef81191a8d00867998dbf1d71003e00f834d06920d1413f800f0042038c074818b01ba)) (q (ReplayFast.packedGroup 6 0x1af675287ad034220da35dc7a71035175e01c8ea089cf2e1c51c83db16fd0b361668250867b197c19e908e876f0edc30e84e684f3378433882790bad166e2cd8f648bb738e47c88d0f0bb51ae617581191f1a3e4235bc65f1f2e0bbc2e7808f1fcd1ad629a833086d326741b445e98bd229cc5148aea8d67069c04f46b189020e8c6428445052e16ea357c4a117a51a3634688a10c22229a346c6130c3e252a19ec54b067a1a3234cca7d0d3228ec1f58a4280932f3c02446ad8d5a259430988a88d5b183430c88a68d57190462886aa866f0ba419b46ab8c7e38dc2ea40d19c7203421e4c3c90ba91aa611586750a1a013a353c6750c5308ac5068629013d1a9606781088d472f3c26046a189421a5a11bc2371e4d1a7e089801c8d3b164c69e8cfb0d023c7c83e86028d2f3c7c0f4801c8ba7164433c905b0ba51a165e786848d2b05042bf46938b2a165c2e745f182262f4a2e9c5d3041e16d42c883a90be107be50285910b6a010c0f7468586323c72340c5931fb519be6de86048b7b427c2de46699e5a0852329c1131a8d19463d78199033e1fea326cf5d02b1192e2dd85b70752351a324c01d1a8e18f61cf85b483ef2f4c2ca81f68c7716ec1cf8d4c8c7332942224637a0b60e8c23085b50b2e0c6231ac509009918c6103862f994a18fa316cca50c8506be04d81ae8c57306c06746299dd20dea043c347010d189e7748c25013d188e60d8fda88bf117c31f42539dd2094a305cf6d052915c61b785708c03006c00a81f086d30da44dc45fd8cba42ac30245f98b4218122fbc1cb0c0d17d630788528be7127433045f1979e3fda2f7c361013d173e08285ce8bdb17ac26184c1073a0c622f5c49f179e0c641d284c68bc308945d445dd9562027a2ecc20b0cf237842ebc5d30baa166c670454581f615122e2c49d0b89033606681628b9f03e400e45cd822615cc09845c5807e333a2dec0cb150916b671c905e8b1b19e42cc905c8b0b0aa408e457b86aa15de29c8d848aeb080c0ec825481d3053c074457383ca0232068c0d11c3d10c62528f9a831b0d6438b8537029e0632056c4310159054628681508a0f141c6844553883a180a296c1011ba9134e26988a312bd0cde12e833689d337842a98dd0866f100c24c814f066e1482034c9610a5a258427489310ae6257421888eb05ce1874307861b1156259c4a7834d012a20a4007895712a601a424c8c9312c61cfc2c58e7a8ae713a44b0856d8c36350c4a7406980d2378228ec5510a3915ae2158113109d15a6427830a886325841a48540854b1a2c3448431054913ae2cc8aa10ce213aa2b3c49b1f3515966af81e503b22f3c26145598202357a2a9cef906c5153e04c81ae8a93026c0d445478ab2027a2a2cc210049150e12a8cf304a1149612a8251006e33ca21dc65b20bd09ce32d865f04e5021e826823701f614340d284c70b0e160401e843b0a4a021a044c0b5011114b630e852c8a831874455426d84da34fc15286550d1114b61a288aa89a7187430a88a885af152c6a942018a96423c7db852c812b105c04a84d30a7e099c16b8c25040114fe20b80951aca072c32a84f68a7719d426b44d3813a026c26942e38d1e1a2432b86550cea14ac17186048a63152c26b84db0d1e195c33a860505c6423a293cd170a59061e175818681d314d4074451d89023a5228dc1bd0c09140632c865d05de1a2c60c860484fb09f427bc2bd0d1502ce2408eeb0b0e1034059817f052a00545fd44ef8b3213ba276cd57214513ae5fe84ee89d32584272c61512d1138e5068d391d2910c615e81cb0862429a152c607054a1812270c64109c218fa130c63f0c8231e430182610caa1a2a270c6751bea098434444318cae10c434444df87523794262433f812a0cfc6ae4047882e011c854852c873725441cd896089b7195426b44d99992198226bc54b0d1113560d78cf089a7106c10042a58b3e34ca14fc2a5053d13362a5858089970e7426044af85f602b2254d0dd023912362c78a0283071ed40b7880c810f021c0c1435786ae071223cc4951b9911de0a78f3e88eb11d423b89dd0bda258a23bc5e70bc2258223ac86f110e177c4444313862629348328bae88e7084c5cb4465968608b45154313980e0c4c52344618746386a22ec15b069d11662cb81bb0b6d115e1ae868a88ab18544cc44538a7a2eea228c45112d217bc44644519c82390c2f5886e889f28141d8444d8c1a259a224c3d921a5111e5d38bb307aa2efa21fc5b51c0d0c0e82880ed060510de43288ea88671984218c52308c6400206ac40901a910be0a78f7a885b2c5c548816b16050b2616182c911ad10ae5e784c4884b3b14742440b923e0c8443e44098cc2101e25584a900390ff64928321110d0f8e4968353128901d64078321104100a60148074871b0e3482143bb925a0c8444642c7911a0b1c42b437f826a0df6065811c818b01740d380c486f7121c32243799a221a3a1bbc809064e24221bac9b3077227a2135c5a104d618121b8cbcb0c090db65e88c5d06350cf619e8a0686d7026404e8d8a86d326944e842c18b3e168418c42ad82b23512155c033217903c60788182854f2334064c61511ad028e01480a3050601d6064816d00e90a964ae84fb0fc5084e10f8212854312043238441016a0a5214fc7f112a614144d442958882) (ReplayFast.packedGroup 6 0x15602a86150c320da42af40d980b20d240f3875280b3016438240a986ca0aaa02cc34b06921f04054830b05da01641a1865d0c06105c06c8d3d09a9016634d803700b2420226ac3b706ca11cc01e84d50a9e2fac12c44d594fe2104252c6150c3a2052239c411008a01e41f4c09f204e096205fc69b0f0e1112054c34912fa0fa405f834306920e2c69e80bf0f820d0c1b28349069602b400287ef08e603cc07e8cc9094a1ecc12c84e70c06030c05444738a2e3d245c943e9817e1f041a1836502021ac408280f90a862f2c3a282ab8fde11ca05fc7c106860d241a582ab07d225f45028599211a02fc252c69b00ba420404b872e817f143c26a8cf1017e09621f4c10121190aae1a183070f820d941a4834b0f861fbc4be8677140a057c2cc8661094a128c06683e9055603f411182cb040a1e04127869b00ba111463884428f033c8c16f80c308890aae0d68f4902ee1a9415580390f061e021f4c5990cee225c27743dd97160fa45bd83dd16f10fa61eb83e917011f1e813824e8f8b016c12747c186921f0476f47c3860e2ab408280f91c711f0669e83cd86921d4a1c5c3b5079a0e2c30147bf8fce186c400478b8f1624ca142cb5f166e0a1454947958f0e161a3c5c91911662f344bf470b9cba143c5be8b610732265c38589368b871e5473345c18b8617045a443d587aa1e2c5bc83eb17010f565c383d5171d1e6e3cd87ad13c51ef60f381f28c13167c04bc0970c111eee2cf86028f73122c62f805d028d112627a8990888f111c77787b917460f745ce4447888e11245d083df17351ee61f483d7175d0e4620e839089ab143c26a47b394722e3c1f08b868f5f2c7c1b98b6c8f5b185430d898088e7001423947ab8a1e39742ae80af17210e5e1cb87a913211c862ef8397152625ec468807310890ade12c82b704a91c465be8b610e420e5c38887a9872a0e644bc4397872e0e644b6446d978a11b23d3c1f32032180a3b5c61d0d7a1fe43b588028f4b1f2c3de87c31b021efa3d0c7db10161ec412087fc8e130664384479f864624b23ceca7f0e111e6e30b861512f11e665b18b6b05062a5a1eac3d516fd1e2e1ef83d916f51e265be8a3707e62e4a3c2c5630b051e0e51b812d16351dd63e48613100d0bb61768fe7012e1dd21e6c3cd076a02742fb47819b821ec23becbab0b3240bc550477b80321db2384c32310410f6e51b83db17050fe6384899083ab186430a87c5113222d445e88c303aa204a1fbc3f707f11dde3e38815113622dc46281d5117d1dd632e86091fcd1dce188801c8edf09d4302476d883a4332025c999125a21244e3804b1289182620a86088ed70da46c247558c3e25ea3a9c7530c32185c30a88ac8ea71d4c465861f12ed1d4e30d861d11610cae30c861d13c502be4d080af06561c6629a89b68abf236430a88ce831b1ee43d287bb0f861f040c687ca87f3186430e87fe87ef186430e883f139a24f44c781d5137d089e5ac822716e908b64fa822d0bd10fd63a98aa287df0fdc1fc83fb07de0fd451e45038abe384470a871887db140c3aa83db07da2e02281cb7b14620f845bc44318f62140c41742238b3210c20c1c18304451d9e0ef859108611d8e4fb89f507b629dc000876302d62aaa218ca79086200723b2c3b51aa91d8e55a83db156d0fde1fc83f707e20fa452643f794820fdc5d145f5829a00242fa47619172140c3e4475d887a0ed418947598f6e141444243f987f21d641f583ed14a11d6652583f3177d11b64b4894f08da25722ffcbb9178617fc5b3475594660f5451a475387ee0f8454e475197fa355214fcc7d11b5015e02b829e8e9707cc80c80ee8e932f144c089991f76275a3a3ce3d0e8b332430243f9974e2e841fc8a3e8e870104352472f80820ec22fac5f510a11c8e3918227045a28b2391ca25047e2d12390c997072a25fa38fc9b11ce2265a38ecba714a2157c1f68af3177d1c6e00c80150211172e2c786210b951a66687801c848b091434c446588ca41f234cc71b045e1a62232c38103be0ec2122c245045a11945ad85ff16a51a6650f8a2286271a64189471b949228ac2ff8a528e333844705471590fa0ee444444fd9366271c29e89f080af015c28284f90fe1015e3fe84fd1351015602b80548e2721d420188808e2324d412e88b48337202c4ed819b10951c3e3f889a9033620c2385c25d11711c26420893f124a012c4e0470788d2260202ac9a713b214f402a4057933e015c02a4705869225f2381c5e308d61c061ca80268dff0ee401346fd9a8e3f7c6ef46fb9c320e8c81f8ea1007610ac8658083013602dc2138c168df33bac63a8ba88def19d4115804e8deb00640ae46f3893a1b3c1c0852e8157365c05546ef9c32356c07a80ff1a8d1abe08086ae8dd31424684417d9ab205f436046e7893219b2372cee90c8917ae86585eb21651b861d190b31ea617aa36dd05b0d091b6628684c30942048a36bd08503ce1b4e32e85b68d5f0e8c35886bf0d5e1312368c63d17a618ea367c49d1ffa38ea366c59115591b2e1d08fe682b32fec0ac46c998363aaa315c62b02111b1e1da8d22856f0adc10d46c38b1e19b235dc7d30d7509a65e782691c011ac66ad86931c31090e12186b08683199c1a0433d8cb20cf2360c4810889004600c80108c7b165431e46bf893e3e5a246c66b0919))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c76b412986860d2401e83b7015a0eac00380fd01e60c1c1b2850f1dae02fe66488970153046c273406186860d243be90871dad00f602a8007020200f405f83490696418402cc64105a20b646528294807b001c080816d1b7e00f441c8122807b040405f403797da1902003c06100aa001c0b6812901520d241a5803d0902016434d803721a9016602a800702da04a401e84810692016403080a9069604ac0b28549046a11041c083b10026079410d8252825712046ac8ef10a26047e2a686e4807b0d0c1a48061000e05b41db80a906ca0d2c0d685171e92047c5678b1b024e1ec40b78169152a2c2401e8a070385018602a81291a860d0c02a800702da02a4094805906ca0d241a581ad05da19040958145052e130c1db84f1044620043d0853300c2354c7c5416d83ce16dc32e830a82570c2c17782b6825302a402c805505da04a41d58f5703ce0ada094c0a900aa016409582ed19b20adc41c8305109e001c0948dc90cf904ae0f39055054104a602a80a905da336441c800702520d2c0d683490152374c02c834306ca0adc11181e520fa07543ba412986861fba054cbe70151046e08d8a3107ce2de208dc3f307b228ca054c11b000e016402a834306ca0d241a580ad02e60edc054812909022ea41da83dc825302b41db836502521a6c0b68721072e2b345be812b100105b634d80ad06ca2e4c5bf8ad1152e1d8421884b3025601cc3f24129815a0edc1b2820881530d0c1a5834900aa0164003811b02e602b40548481088a1a6c3ae40a9815a0edc1b281290d360e5c5fb80a8825302b41db8365025212045d483b507d904a605683b706ca0b7c5668a31079a04a40548a930f6215f42bc816d07da2c141da8d16879b0224726864485bf0e5c05640a995262b3458c8127015105ce0568365035a145c3f78f49159e2df458d81270d7a1ec41cc816902de1fac3ee81730fb1046e05f800780aa016418480070082046c150cf1f1929063638d872e8237001c020805505be001c184805906920adc2928bcb038e18140b840618c3a0632003c30900aa001c0198a1900c1001e1a5800702ee016418482b6800f0c2402a85bb00b204140038507015a19f450c854300c20adc00d8c43079e12f4281400780aa0c2450c81050b7601641a1854300c20adc1b2811b015a1fbc3c480070a29046e2788d0900ad016602a834306920d2c3be8059023e0f341eb811b03ce07941d583b107020a8208dc30b05e2046a1ebc34b0612010438d844e879b0d0c1a4877d17ce05c2104c3970f7e28c40948acc823f1fbc1b28517035a3d243ba87091635016602a8059079a08246e486ab1b920c2c178811e879b016405f850721190bb601b82df99823c0c030405986860d243be805903ce05c202cc05904120d2c1a1836506921df43f781ad06160bc435b815d1ba61e743ba4209860e010407c85672119016605f8307061203e40828543040a01642b3851483ab332430141a98352161a090c3f703aa1dda054c16f0f61024e81382de80b30414351405580b201541a480ad03ce0824356405980aa0d2405681e703e61ab202ac0590686024c0f380a900aa024c18281e503ce01641a183490716070c09042cb85da0b2c1ed412186ca0edc0028120838733a40e183aa82432e1c1ea8b7f09ce02f41eb8c03027a2e4a02ac05501260c246e481d903ca2f3c78e812085db2de451883e516f9024e1a48093041225f2128c3a90d95082669e820900b20d241a183ab04a20c2c304872e8413016402a82510616041408082090a860adc5e585f881270d244be805906920d0c3de800504a20c2c1c5809284a30d241a1865d05de1dbc813837104a1024e1b287ef16fe2e1c1ea84e707ae024c5c9405980b21c12111d01d0f3906d680e81b51c75082608084bf17fe1e5205fc1450989016602a834306ca0d242cc84d3015a016405f81d903ca0c14550822317fa0edc3a9809708220ec41ea84830baa082404f42cb87e20f5c51940bf80aa16641a480bf06160bc430183cd05da104420b811b00b611cc5ec80d9034e0fa206ccd1b0b0502fe2698059068601542cc834906960f3404b872f017e03cc07e801d059608143c0824f0d363e7c22240bf8b3202fc06c820909ab1e0412c40d9817e1f1c06c43cd879a134e0f38d3c80b301540a8859906860d241a580591b92051426284d303b22a8483e88390822105c21a84d51b4a181226ac1650f09134e02c80551b920d0c2cc83490616196430184a597fa13ba02cc34300aa05441a4834b06121f0c0828059059608143a981510b32036425f8aa11aca104421a85630afd0aae4928323100103663c080bf049d01662cc860517a209d481280991e8d01561a4805903ce015446440c1927e0974466405581b2016418281e503ce0c241a4834b06860aac02a80c119d2070e1d88655012d030626983b707160d941ea800b2102376c06180c1017a05843b184a50f5e20f44218625107d01561a1834900b2076406c82ab03ca079c184834b076e2f3c2618365000a2b440e1850900aa0da620b8d532066182a02ac55d00aa2e520e1c1ad0386049c58e42ab860a07940f381d906860d941a482230b32180c20b855d0556397428783b700aa2e42155c55d17fa0d0c0f380ad03ca07641848365069210ac21a83b700aa2e345c283df1729) (q (ReplayFast.packedGroup 6 0xfd43578435020205c41fa811b03b20bbc31f401582d20fd421a848102a21b5c00a854b067a2d5c142830b034e07943c78164802b120400a82850aa21b9200ac151090206ac1128ba90d821a6c11a8019002a3c3406c423597f6109c04e8378844b1b5c0a88481044a00641c084410d3608d406c4225876208940f28bfb1e560c2a0b4c43505420aac30e8168896714fc0b842a187ea079c7aa82a0886b0d2421a4195938226ac0ca8535139d0e16212801d012e3b2c1c2800c8923186444e881711563f944608491118d0fe61f285b8832b06541fc443580aa079c69e897c82eb03cc07e81750a9605046a385830b7210d42934491829e11bc6bd44739e2e12e21f1c849136625141f18999125a271c239896888fb225444e8817115622e445d88c106a611ce60a814f09d90fa61f4861902d1113e4238943138a265c7de8806886713dc1b844318b42088a01ec3ab00d212247a485170079107600383b71abd10662318ee8882b261c4ca83b912a10f7600383090595038600380e10f0e0f720d4c1a90afd0e6e30d8982872f0e5c1cd43ef9cf2279219bc203040e1dba030c397066e018478b84b90e4a1b7430d878a86e30d8c34541118a960444295865709ad065649f8353124905ae0028a99032a2c2c0b58b21028204fc1b883ee87f719d45068ee9013e121c06240c18182278219bc97913c224fc42089251382233419b89aa87230e4400e43f7935e265427989d283570d2428081ab061506560ca884087eb0fd41a48ede87eb0d2426981fa87e7129c36441b18bbe274a030c91d1312261c4ca8991126e01847d082e90de206c21b8caf30a0507e60fc868a82d305a444a419984c20a940cc837087e327b44c0892d1366235c42489c7066e25121f6c657211d0fa63cf880880970f8c02543e78c3e18644c0428d8832180a067c6d50a2d024e02086610d4a033c04b8203022e092c0e684ad01260a340618c3c84a3094479d43e598de388a1eec5750039038633d82eb003a080c070831a87b702d41bd43d996ae109a097cddd1d9604ba1ebc50300d10f566a18514879b120424886f8876f07940ec82eb084a167c08c8f90876b044c04b4391880e0e421cec67b0c620b2a1b8c6550c090da608280f91992377a165c34b05950cae3228f230386111204bccc9012e0072142c6950b05094e66482850cae42e420e841b003a080c71f8252864733242a9801c85af0b5c15286450caa40943024311800e0c1e15882d19dd219020d5c0070c7e07640d582d105de0a9416b86550f76066430242ef890211f417686050caa156c34442ed98320b7e2ad868e85a314fc168841d0f750b46298863f1f2203cc17185570f7106ae31f82d105be0a9416b86550f76181420c81ab18321a3a16fc4810a1d0b5e1528bd718450b46298850e85970bac18d8d5f0686324412542b78622168c6ee42b58cea0d8464342a7857a1812142c40904063d440e6424d9992088c330801b17e9092e71f824e8447332400e8def0c0506a67d381a88343357c0808105012e088a0b7c1a102dd088e2e782030a85086e1ce8def0019082633a856a840b166486341d5880e0da20bac33d099a135c185865702ea423a0e5cbd117550666320863f204a006c5eb41738ce6432415240478a96136c16b80471e0905be0cc881082d30c8c3e441579bd642ea0a2c199034220ea0a1cecd20f104a64b3894f0806255a06fc593039a1d2a054c157199101864cb88b9126e2f3448e405586560a9a01ec749072e2e8201bc3f513fd001e00386d700aa001c030803d06860d941a4834b015a0edc09480a90d36016c02e81650756051402a800700c20d2c1a4803d01521a6c02d805d02ca04a406f867d006e190402d834906860b440a1830b0cbe17f20b2c481088a207c14a4143860e03cc0a18bff0b023324219860281530154030812901be0d0c1a4803d076e02b41b2812b0152350c1d5412b95e618fa06fc12906860d2c1a48055000e00f403083b7015a0d94285811f0756037c34d805d025605161cb80eb0e422dfa095c38b07aa11fc32082d1196231c430340df875602b405483ef0c82037c2438ee6823f142c240811f1dd504a61a18349017f1df40b84061869202fc0b6817106860d2c1a48055007a02fc0b683b7015a018400383650efa0e2c08d81d903ca0c140e183d50016110c20a801d006e0b2c08a850e82370c2c32e82ef05e2025c301801d0822016c7748371049d02fe0038135017d03468438170817f0c2406880bf1e3e0ada05fc0d106860d2401e87ef000e03f4079830706ca02b40b8838b03860b2c05f850e81a30d0c1a5803d06121fbc00380fd01e60c1c030836504aa08143b980d10f5501861a4806102da3b5c0308055000e046c01b830b05e204a402e805b06860d240b6803d015a0edc1d583650256046c09e80068253001c08d805b06860d2402a806102da00f405683b707560d943be864101d60934816824b06161c2c15a8fe682370d0c01e806102da02b41d583650fde0e5c5188b7f07f6046c3c484dd0a1d01861a5803d000e01541a1836506920c2407980fd0116415c1d580ad00c2050c02e8129076e3b5c095c38b07ba122c04e845b0396029a094c0ad07560d943be8641205a1fbc1cb8711050a3f92030c061069200f41a18365075602b41db81290596) (ReplayFast.packedGroup 6 0x3f40e1804b0062002c3ae404b8032005407e80f30202001c01e81c3015a0b740668745057608cc4438879073205aa01ec019002a012c1848175007a01d424082851e62103203ac03d0e09012e76f803d80320c2469e40198616006401e4047833a03ac19080418c3a225201ec0070122048a00cc0190616005400381df03da0104023804b0a1e3974690803d080e14ac03a819b01a101d6018817f028d00f672e8007007a102c03a81450642244c49180e91241012e18580190082011c76f8593015635940ca404780820c2c0ef8007002a1abc81f8ee5079e012c80f804702d2054a025c5930c0a436413a404180320054003811b0d5e07540208d67006700cc1908619112901060b0804a80330c2c00a8007003202443008055008202ec09384d6817712040b680b3046a14342f040418616006402a80070c0201042a585310342149a020c01900aa05b40b84019861601046a180070032152c05d85310a5614a437a81a08033006476f403d83be001c01e888b111221f442e885710c621e42c7866b05d22f3478b8cd4807b164c01e4047831a203a00cc1df05ae00640914041800e0c2c10b801505ba076402381e50c7a368c34d813919d6026404d848307b201020f2c047000e1b640f2854b0176136c6b8852883cb0fc40b0c61902a5011e00386d90b2635540238d5505ba1b6410b81e519f6368c1c9843902720f8c23e82c502c201d42f4822f0859079636c901a83b3001c0eac1511119011e0238d708397181c3018655086506ae061848a83371b1431f41958b263d9c6aa81950836066a0d0cec308410676445861310ad066e04c848b208106566d28ed504e90636445885710c621d4437871504ba01cc546417d8c8218fc81080c320460b7a0b6cd43033105a63098165864224aa0a9d03b10ad012e4e3804b1e6e275a0a8c61910ad051648e832110f104be0488746824f05741f6411b87ce22cc30b88d681c3186430b884c81af191414b8289088a010c3a240ab83be164c7b380ab051a0bb2068ca8500e901260ef81ed0091032e81f860081570b5c01ec2ef0c0a41046d240159f92001e1a1834b000e032c055801505d619dc1058119022e421c1a486b901a20b2c105824b056a0ac4186809f031a2fac06187811ffe00f2068c1050acd032e00a80ab000e1ae46af400781c20d24003801500aa374483183628157005405580cb01a2001c175867904160c6c1b3809d01ae09cc2e640d7823a427c2558f408197005406580d7000e0bac33c820b1d1a0d9c2e6809d04e5035e065801502360d24175820b1d1a421c08980d702a205c206bc0cb023615cc17581011abe076410440d181a203840d040cb8156005409380070aba02bc175867904160c6c08e8c5900320d2c06580d709520d9c6a58599013a054c28a85651c5a17fc2274127802a19c4093811b815613a400a40d1802a0d2427540ab802a046c175867904160514068812f0ae6044c29d82cb03b2101c05540d1828a005408d867905d6082c0978573022603442ed82ca81a3046c1a480150cf20bac105831b028a04bc08980d102a316646718e91071212b20a2c151025f046c00a8679024f421c1a485850b3205c208dc01504f2001a07ccbab1ba2099c1b140e1a10e005206cc1cb05c1024e23786fe802b0d0c00a40419f3e110200ac34b002900ce46b861313d900561fa8015000e0d24175809301c200cc07c804103b2079406c4041800e19ec17583f51abe0b2c101812f033a18ac38d804081f3001c1fa8f5502da045c08c81088067005400380e1012600cc1fa83b707390386070834902e203e404983f51eaa1b5c0b440f981c20d240b240e181c20c24070809307ea00cc00a800706920bac69e80f901e603f4129809700360cac23384810e5e3974287855d015e2e9408d85af168103e604980331a7a005407080dd06920fd40ff80f9035a144472e855d015e2c9c0cd836f028a0acc3b587a481f3144c0c6817c81c3024c1fa8033002a001c17583491abe05b40ec81e503860e2c1da8513079a07540d68513084615740578ae317622c9c328870f024e0ee43f14093806600540498195020a03e41fa8277000e19ec1a482eb043603820cac093002a001c33d82eb1abe284c0ec81190ad1024e0ca83f5012606861a48170832b0054003834907ea065400a80071abe07640f283f506920ed400a80071abe07640f28bcf09860fd41ea8033869200cc4be40418082175a0cec117000d024e0f386b0806700540038093022e107406f803303ca05a2019c015000e0d241fa8093083a19ec08b80df07ba081c0b48041006613520b4c0cb0211037e175836881270d2402a801502d206841fa800705d60d240f387bd0b261d441cf83a706fa0cdc04980f301be195c04b826f0356067472e850f01ba15740578bb109220dd44b441ab9f3e37b409b858683430fd40038349032b03e40828cc9012e07640d04169802a001c6af834903ce015200ac349002a0bac15a83f50c5e10d206cc6230709005621a831102d20fd400a853f01b105960b68170802b05a400a80d98dae05c200ac0d9002a39740b4816501fa0fd421a85010dae065419584670c3a227440b88bb118211dc463416581b205a421a816d035605c206cc16907ea1abc25980d8823724fc42089c1135611dc4e740d982d2))) (q (q (ReplayFast.packedGroup 6 0x2433a82eb007a357c027823b1ee200c409a8052814710c417186030a461982027c0150cea002401e8d5f09ae40d201ec009001600c4027803d002a1bdc00a867505d628347b880070c020244286813d095a01a474181bf01d20c4c17782a4809f0054005822b001219d40038d5f026e013c01c405387ae005433a82eb001200c46af810102bd013e37b8014806300540048053022600c400a82eb0cea07b40ef80a2806300c400a800b0cea001c1158039816a1a22018c053061200540058675001208ac027801500120bac33a800b141a014c089815d03da077c111813b0062152c77882008063002400a867505d6014c0568113006200e2063c395183900e60898038815b005400486a90015014e0058015001208ac00380ad00a6116410a4053802a357c0798101011a19d4175805300ea0db46a381cd0811014e00a867505d6014a056c0150012357c00581370ded002e1a480150cea02b406580c70015032e00a82eb00160c3c6ca40c785c22322005c00b002a045c004400b802a002c33a80ad82961a2a005c009001604d4003834901d5014e6a383f8801700540038d5f0692002c02985e50c0202b429d80c7008603ba063c3b101dd02b60038009002a0d246af80530c02179400582eb0cea0c6c1b08da5022612b40b080e9006a010c08880ef00d20c4c7cf875280a7005400482eb1abe19d408981df03da014c051cd470811014e00a82eb0cea00240898d5f001600c401ccd5f03da077c0038d47087d00c62d983e48017005400482eb000e0d2416e8d5f0cea044c0ae800b006200d401d80431b46131c09d80c700d21d8c407403180160d2446480151abe002c0038349025d002e00380150012357c1a480cb0be100261a18009061a0d2400a800b001200c401c805317a22eac46440538cea0bac2c886cd0d4a1d0c0f685b880730d2400590c900a6054c018800702fe330c01d809117a200e40b181ad000e0b7417d84511e92145c05140538daa002a01cc0090016054c1a4803880630d24004830d0016002401890c900a6001c067809102c6407c16e80651b4602b2029c00b001200c400a82eb03da1d9a01cc0150cea0bac00386cd09360584082817480630d24004830d02a6014c00580150012046408480391c7e05dc0038031019e09ec16e84510be9033e2cc8fb880a70054005800905d6377c2ce859b0b9e054a018c00b002a0bac00486cd0b2219d40b681528013005400380090062313c6fa4031802a00c40048675000e054c0bb81688063001c004800b002a19d41758ddf038e05a2004c01500160024158822b013e1904061863e80130d240b7830900161b5413280310242001c0b7801500a6002400586d504ca00c433a849b01b2033c16e82330eb201a2067c5e5019a0b7411380ac806300240b78031000e03340bb827b019d00c600a816f0062002a029c16f061200540b7800b05d6002402980df0e3605dc2d18fe281bf0024005801505d6014c1f9800702de099424d80cd02ca033e63d81450159014e0b7800b019e002c00a803185d61a4c6ef4009800e00540b7800b0062037c00490c9024100260bb85e505ba33fc60c8c7b028a046408480390012014a018c00b002a19d4018816a82df0d240b7815302fe05c400a800b000e02441158173194a035a0b7c15302de005400582eb02fe060c36a81211bba074c0e082b683071d4c0bfc153002a002c0bec11903ed05be1a4800b093600541758ddf000e054c0e0816f03e205d60478f9482df002c24d801505d6377c2d984c482db1d0c2dc416b8b261d0c0f941658cea07248088c990d21002e1be800a82c3001c66b40a396ea2b945b48b1116522a94051828302dd002e00580150cea196c254400b8692002c0a980070122047205acf3905b62882029c8510c2a2152005c01505d619d433080071b2a165c00590091be9002e0b2801505d619d433080530692164c6ca800702a616cc0f68161018e140c43786ad0456002c16d80b501861114346400b835a191c3da800b03060ef20b2c053002a0bac33a86611b2a05920b4d0090d1505962c980150cea0bac1a481530b66058406385030d5a08ac506809f090e18fa0b0c00700c9014e00a82eb0cea19840a985b300a5054e6af8014829b1edc43e84fb110900561a18014828b0b740a6413992f2270420189e0824f104404f412381e603f400e4111a136181a077c069079e143c0778bdf088d03be0348e5d0a1e1c72075c2dd1b460752074c1bf1a2503861908928802b0d2c00a40d19d9a41ea00ac0d1002a19cc1b88d1d0572190206cc1c904f903461a480070776001c0b040bb880203ba018c59304a233ea00ac349002a0c34018897c815b0b7442b888b10c6203c163888104ba053c57d403181b200561a48015006205c200ac501002902ae30f8918808f053c4404033845a1ec2018c015060a1b4a00ccd630df500560038019002a00c429f8046806307ec00ac015003200c40038033009601d629f81948067001c08d8d6700660672030c0e110aa187c4394019803200c401e404b833a0594309903a807b001c0be401980aa005400c83e901fa03cc08d87050c1209345e98d6e802b00640808014806300640888019061200c400c8015020200f406e80ad1a8606640304031807a23240038019007a00540808753015a) (ReplayFast.packedGroup 6 0xd34418905112ea1cac396853313421d6c6a98493014d02b62ef858b092a391c60981270e561cb4056890a82af39744e98963135e27ac18b8c130f2e1c9c3a6815680b72a9c089805b0b59064616a818d133608ac316861b12d906364c589871cba14e4333834d105e067c6c283451fe105de0118e5d0b4a05dc0c886750bb201a40c685df000e187444888bb038e0ee433586890e6614cc83341919f1616340c8861d118d06460c685410c3a22ec09388da831b18744684177804605d630e88b882df05bc0b6c74d0f2204220abc9af07ee04244f540a18142008c30a8fb5133104fe24a866b1b99049e27f8665077214e460e41098a7215c464140b18e561cb4056c75b014f16c417e877e8143185401185a50142001402a800f13d2275c4b4899909fe143c4d98ba707723eb45d940a18b4a0154028800f00e3082c0bf40318cea05b2017c3471921008e011850d00e2021c354802f0bda35640098203022e070c16a81d70062093c09f8f1c805f008c03880870d5214342d28117036e0d1416a8157014200bc10380ac814311fc322402f85aa169405380a11e3a128401740a7810e14342d2834502ae0b5412781d703c2029c08440ad8ac61772050c087000e0be2038c02303b21eb40c680450a1a17b410181d7069a001c12a803105f23c72017c50d1e3a131c24f802f0f8a0eba012c3810c05008e0118071014205dc01180a1016201c4083811701ea03fc0128127068a02b2093c2d5068a001c3b981d704060be412740a1804602c403880a1020f38cc0934071804600943d680b102120b5407f812700e2045c0c84071822e03741a28107015e186c4b9882b130625c4499819f00e105ae23689d70e0e25a2093c0f501fe0c640178fdf053502c601181b3004616943d686bf00a201147ef808f0d3d02b630789d513de259c42389b1138a250c0cf84f90932053c058403183ae080c134803081431694028408f83ae0a6a011c025004601e633a800708ae0d3a011c5a502e2008c07f81b7004a045c0ba80af0582073403c8e33063101e617980070b4a02b40b584010c3a205c46388ab117623040cf84f91ef1008e2d2817103b206dc08b8175015e073403c802309262f3c1018b5506a2187446388db1156079c45d4023836e07640e680790d7e079408b8175098a008c0898cc880470f3c057855d000e169404780230a364222011c6330852049410e8b3b157e049c050805d05b2121450d8b33167e008c1f0844b193d023e003861d0b52224446388ab1176230446882fd052101e61d2808f0cb6049c24280790889049e3028271024e180a0e6c025039905d60db81751f1607c61608d6482eb07640db81e50b4a032432a813d9aca05c2064c49d011e1afc7ef8d6b022e001c2e285f30192080c0ba85a281930c6c09e80c91e5e0cec1b341e789f2133a0f2c5a50cf2082c841817083b3169402a41cd800e0d3a0dec96f077225ea0d8c90b11fa23dc0dc88e4819312747a04025869a16940fd80250cea3e2c02a822b068e18b434484190bed009601280fb0b4a07ec35f8c2b0c3a22ec0038f8b1122231c46d88ab037a14e41e788d10b160ee4064855d11822b5c17f8290819335a415f8d64804b03ec2d281fb0d7e30ac30e88bb000e06f401288ab1122231c1e788d11182162c14883b905fa0bfc55d40a983622572012c5a5068e00940644031840600c4700402581f635a41d286bf1fbe044c0128203037a35ac05486551aca07348168ea6815303ec6b483a5093a35ac35f8c2b015219842d1820306360d9c09e8f2e83a719d4115823b013e3ba402e824f062a1a2a0e3c7570e4e12d425d864f1c1102ce1a184810696001c2ac850d0a5a024406b80b28387143435484811ab23bac0d3829508c6158c0998dd48383129455041bd8876417c089859d0a89066e6ac819b1dd506be09a80c5890601f416980c4808b0784022418d8a1a03ac33a86890aa2063415a81af03c23f7a0d7c2070599011602d804483330e3455041958c36325a0c8c6750456044c510826b0d120c8c79c418d9f3e027c1c3807d0189060e2878053187606bc1e8844682ff19e4102417785aa0206115862c808b020407f83a5008905d60898e330039029e2868bcf051e3c7426080f5202e029a0b7c7270dc61d5c2d88e8b05fe12c43bc416d86ba393a08ec0170239059632b865b02c902a620b849d0c0602a47a0416b83ea06f46694169979e13620b2c4330c09058e20b90ba82c3053c6e14153970e17245a5414b8b1640f20a3c68f1a0219120a2c481082e110414c8642812b02546b2865b0caa0cfc3454143801e0d3a09ac6750d1237d42a885ee824319d41058204822319d411584e30d1103e683780f8821316940a14107893a1dea082cc2b046d03be264833881d7127c26540d58cbe0352074c5930321037e333824681b30e841d48fdf0022351c2f940cf86ba37d2065cd751ad20c6428a40b582b61bca027c117009d02b610181fc81470ea41d086fc80a73bdc0a3404f9b920abc08c8106807b083c11c80319a962d52015c481050900561ac814f0055002e16482c680130d2c1a18009002a045c005830d069200c40b88053002a0024005803d0062001c02780910cea0bac11580a30c820c2401a8c1f028d014e00a803d0062001c02786750a7608a4287404f802a)) (q (ReplayFast.packedGroup 6 0x164c05283a31ab614547a981e90d02028205bc0b7043a1864805403f893a00fa05bc0b70c32231a01fc03f198902de05b81508213104c00640cd8c1a265a05bc46f019a18cc30c811b12fa02fc05b8109022e22ea084c5931aaa35942008ee1118103363198054816f13c47f280a581d6062435090b28137026c60e40438a72010a04dc735011b0e4c39e874f0491018e1408fad0b69010e18b8c67006b1e5c39a874f0211008e173814a801706a408b80b70692002c05b8f8b0cf20d0c0e0400b816e0d242d28171001605bc01180350b4a018c01d80430d8207ea031c5a5025d00d6011800b00c6169416e81af1b4600d409740638b4a06ec3348054801706a405b80090046169404683490016050c0238099013605ec03180a48137083433440478c823b6c31f400b835202dc6af80f3069202342ac8343069605bc00480230b4a070c32b81c70392011c3b690cd0836105c09183b304de37b409b809f0b02161c23a8397018634e40058b6e808f03340e6801b04de011c04d85f70c82408420f409b8136158c01540478bca002c16e82331606203c0238862839b025c8128275013a37b42b1864106d5072605b81a9011a357c0798744838f02dc0d4808d1abe03cc66480230cdd070e6af80f3011a0d0c175800903860c6c6a587448387332433741438bca002c16e8142835302dc1a481a882df02dc1a4816e837f0ca43f3414d829a215a0dccfed0c8105be0d48117016e0d2c00485a5068606e433c816e8373187440b88c711b622ec44e8355033e0acc29c8d8509f222aa0dbc8c711b622ec07188b883630ca440341a9804606a40d7c61d10ad06a630e814d86521f22058c7a3110a223c058814d10fa15ec4314195911a0ca4404419184220d9a0a1c21316ed02de01181950286350c05b4143816e06440d48191069a06441a2814281cf0d5429b8161029e039a0a1c0231d6e050c7ee81af001e06420d7c8e506aa20740cf88f70362199c29c81c50f223614479873d0c1e186c2788c93120e23b40b188f8828702dc0c88143035306a41588230835319d40d4823b046106a633a868908be156a0a1c191069a06441a280230782008c7578fdd03223adc0a181a9001e3fca0d4c32510c621e41aa8e448287008c7ee8eb70c36325c0a180231d5e3fcc19285390cce218c0d4819f06aa1e446c2873d09e2324c0b188808323064405441a98372218a0c8c0230c3a0c9442b417b8c1e222a0bac84701da265a0b7c1c102e102de05b80230c2a3a7a0abc8b901da205a071cd8106de30d2058c6650cce21ea056c14f20d1029e1598686811f0bd4047409b8136104423d829481433bd404b408585ea080c0df81c90109008e01181b7014202c43538007004605bc01180071d3a05d40bf818d014e016c0568f290a7a19ac7a58423077208f2056c0230142001c053805b016205d40bf8f4b0bbe186c0568145124d029e0038023035e038c050802302ea029c33a86290161029e003816f000e3a740c6817f07a6055c794853d0932029c7a5861b124e12040bd83cb0352053c278851f11a63f620bdc007069a187405f4157800e1274053861b124e120420b814502f60d3a071c007004618741a280be8143038c05080070046029c115819081c7028433a80070046038c0ba817f1c5a063402d8f4b0732055a050c02302ea038c0db800702fe016c1e1818d1c5a02847a540e38046038c0dbc007035f187400780be83230ac430d8627124d038e003802302ea04740718103831a05fc7a583b90a2a015c1e1810301d606b41e583cf1645063647b83270fe105fe40283271209040e0758fd7074a040c263417784160f246f0822b1dd2151c32180bd154d05d601180070b1a05be307811f9d36241a05fc7c9064e2242058c0070046029e30a837680b73ea43f6402380b6033c02d8345014e008c003811702ea02b430e88ab0bbe2342056c0a90c3a22ac45d88d1073212547238e770b1602c2053c05b068a0792040c61b11d9016e04080a7015a0b5402d867504560dec510405b814e003c04080ad0ada008c040805b015a02fc0038d43023d052e27a813e823f0e641cd861b056625bc4bd88ed1266125427a858b1fc102fe30d8d4312d902b605380ad010206bc3d640ad89ca029c02d80ad000e003c1cc80bf092a391c60a86150e4a24244a2814b13d102fe30a89b2815b008c22a405b814e02b416a805a816f185448440ad8b4a0144105811702fd029e04081d9014e19d41158a0d07f63ba404f80b70c89029e00380a70153187444840a7804602040ec80a702ea1694054811f03f502a62a080a90c3a22ea054c4951c8e187473b88d1113a052c39240a78b4a02fa050c3990159020608b8023000e169472e80a701020e6403488eb12ba254c4b586670b5616bc2d3816e8103169401180a1014e0e5c0ba82d5015202044cd40a9804606340ba40a78046028472e85a502ee0b540c8805b014e01a411586750152055c316861b12dd055e1dc866b04be3072054c22b0c3618b44bd40a7804602840bb81911cba0b5402d800702ae029c47e895d015226a40e384951c8e0ee439984d0814f0284011817703223974053895312d6304c39287270f1a1d3408440a7804602840bb81911cba0b5402d81570b16001c2ef860f0c3602b44b788f7136e26c40e382b30e9a) (ReplayFast.packedGroup 6 0x55c25b897d0e4a359c14f818e8003249c05f83cb021610140004031a1362bcc018408d81120094046905504863c7c82d868502050236012808901161434052811a81170ddc30c80be80eb002c03a4089804a01546a181fa810b144c202842302160212000c07300021a6c0448ee504b102161098ae680f32a0c09689fc80bb1cc4268403f912218644844025807e009421b403f804a257401f80790d3a009404588aa807f00944758085004a002c45589611e9600fc02e808b8c26259a01fc00b12c2254c03f896b1052022c0b6861f0e4e253c01f8d8912a1022e0bd8e5c810b0094455861912d101e6012800b12c101d61a88ed907dd017633a868b1ece1a246aa835d214e118c291855a80a73c7c7aa8648807f18dc28a80a480633eb421e4025804a3adc012800b139e00c44638f1f01963762018c0250062045c1e14031804a002c4e780390062231c00589cf0c26187c4ea8d6712e500e633c8ec103dd00c601289a9016e275c4e983b91d6e1574057800b139e01fc03183c30062143c72e8bb080633c7c41d88c720aa05bc045897300e62a7a012c031004a00fc448800b1202087430f88ed006b359c03c4031804a087405b8031006a00fc48488f9061a24146f38039022e23da01cc4f90a6a126461c87330e6a1cf43a78bc70ade3c84200846711da026c60b8fc6806b002c1e24031804a0874018803900fe00fc01a805d1e9a242c47c8537103a224410e855d0a1e184c161819f1d022dcc5938593204e307a01ac05d121623e447b84f9006a174c482403f864a009201cc00b078a0092016c0ed005900c605b8025043a0a1a016cc3302c100960058039004a2404448861f11da359c77d4025807200b40128031016e2234005888710ae00fc1a3861300ea3a0201fc61f10ea184c04a8e80806302dc446830d045619d411d849d007e065c01890ab00a6017608b8de680a7215c43180b7111a002c4438f6711160974186888910fa0f4427c83b9165e2d941808515158a03ec1a74025810a009402984a30aaa05dc3638ec680a70214012822b0cea08ec2ec8e5d0a1e032478f80cb01b20d1c04681a3035e40a41c1852f013e05e402e805281b30214115802501923c7c33a823b0bb2016c1a782f3013e044c02e8a191c42213c0c140cb8cea1a2c7b3835d1831032633a823b0bb2397400589ab13ba26441dc866b045619d434485330c4e1ea460e4025a19219d408290550192009482d8f1f0d9e032c00e80d908b9041633a800b0b8a074c6a44085816e041405b808512fa26cc287899909fe002c4f1812113d21d441dc8d6702d612245d64085816e0214082c11706ed021605b800b13c6032408d4025893a19d42c980850be6137c3a882f71fbe00941c8402d807200b442b800b110e187c30988751ace222a03cc6131d0100b601c8079021200b4082807f022e016e7a4851700b504160978078805b01e476e8079025e01fc09b813d005a3b7c78f8f550c7a101c00e815b1e8100b6031807f0a1e39746b38cfb072600b43aa810507722b540c981270c3e25b209ec0631e3e143c72e813d04f63f4c0a88fd31cba050c233863e82a33fac80389ea828714e406f8ff10c2638144f3413d9ace406a09bc157036d04be08d8d6712f9042601c80790212415482d8f1f023f046400e4109807201e4064817b0205041630f896e820702fc30f89268193127405283a30a2a3d4c6b48105019603fc08440798016279403c89911a9204bc07182ff092a199c18b877f0b1204f40fd4079801602dc4f18d4903f605c46b2858d03e219540644039816e00e442c8891121201e408184f9060e23da081c00b12020c3447c8103060e23cc48288f70a1e018c29a811e8207002c480830d120a19d478f88f920aa416c5e78fdf0cc20c1c2c988f7120e14d433583b9066223b40b7810280f323e4005890100f23d34282817b0fa901e6005890100fe20740cf890b1ada1d34393807911e6184c715890701430e4c67d40798016240478f905520b62f3c00e8fdf0232242c005890111ee00d46ca8904807301e405080b7111a379c08b822b0cea00e203cc0a109c201e208fc66b0772381460e83eb176502360bf80bf04560634031834707720f4c13a8f6716ca097408f405b80b606b41e5810b1cbd01e605b8079138e0ddc04684f109fe2664370811a811b02344cc8117136614d47b0898101363b744f4409b8a6a125c3358c390772026c399408d91ae187c4c0815112f901e600589c11a92050c0058d4900f2264408b84970bb226ac4ee85350cd6319c1dc8f610e661cd460e808d12f101e60058d4900f20d1c615893f0bb226ac17389dd0a6a126461c82910e6616242c7873d13c241b45e340a1816e002c050888d10ae221c440888f00fe203c6f381370a6e25d430f874d10ea1c9c0dd887901da37120ddc3a30c6a394c43e8035111104de27c811710f90286050813702f6411c0d7cf1f1eaa06a631e869e831319946c2417b9e3e415482d869e82df18f418c846082a3164c82c41378016270409b814389f204ba09bc00b13ca05c42c689dd025e00d67ec8739006904be08b89aa814302dc0058377017e352405084f10a0a3d24052861f0fcd02860058d491e3e01fc74e8f290a6e02fc30f8613124e047c0508f550c7a145c202810b003a04642ae8ae28143)))) (q (q (q (ReplayFast.packedGroup 6 0x30746258026808710dc1dc866b1f8e13d4778853318ce1cdc3af8eff1d0203a405f86c0806f022c009801f09ea403433583b9006e325c1ca8027183a119c299813b0afd00de0458013034e007c7ee84f5201a19ac00583c7090200dc775853318ce1cdc3af8eff1d02164c820805f1aa900de09d808a8053007c04580711f8e403421b8ff50772002c1e38001050e178c00b8f630726023c05b8c96802f16ec2da81eb0ca5004e000834d0002003c00f8037003a3fd475b80ad00e23f1c0098679061a394c2c88fdd072614e43338f7d1839004e01b801d00e2143c00f80ad086e3fd46f381251d6e000413f900d0772010c33a822b068a01d400980170036165c0ee82f500b63d5c08783cf07f232945d68b3915aa05747ba847106022c3403e8029153901d600f80371fea10dc0568071201a19ac1dc8fc71bce000403a849507260212021cfc71d6e010c7ee4071806e0004038801703ba192a038c001006e007c6f3905b00e2379c089864a80fb0bd40ee807d0526027c1068f34803b007c00e8c970c2e0a1a00ec0370116000431e8113003902b621b8eb709f23fd203ac5b50b2a01d2050c099013a123c22389f90ee1026e2378e04811f0e7c1d3869e811b13041d083188117007c6f340898b2a047a03cc83b105e212c7e6883080eb16ec038c1eb0d3d00767b1801d03d618ea02dc59703ba16e2022c65b1cd62f3a01bc00b078e007e000800f003d00966b68c2d1b89007e00081b3006e000403c80451f5e078c02d89b3121227a44b4866b004a266424a84f5003e27b42c7807113e2033c4a2903d0e4a12dc1a68e6880e327a44f6858f136626644b4821f0b760ee41c98fad0112052a02dc071149e01c403d805b00e2022c01b80450002078c7d7807900b601c403a808d0002078c2dc865d0caa023c30689ee811f031415a8a0d013d0236022800103c63ebc03c805b00e201d41c9860d13de241c4cb867518260d14010853b0d161c944a189c506a21b74056407580f616ec159839300ea022e306871e81130bf459e4075889a01d41dc80cd092a0216609805d80ba1c92012c025149e023c2c98e6b0db501e603c89b300f20004022801f00f718344d8407980b6143c72e8001008a3ebc03c848902d601ec4c0899913ae27a44b48fbb07723eb45d6407b949e143c0b58e5d09123ebc3a88bad00f6185c0de407b8c2e253a03cc07900b6143c72e8001008a3ebc0f189991212275c4f48969092a19ac1dc808513da163c04385b9050201ec59c408787720e4c7d6814b05fa2ce2042cfaf13d225a44cc85931aca026c4e3407980b600040228faf03c6007c03a850f1cba01e42dc85890502113433583b9019a183459c8495120e01ee18082fd1b9501e61c9844d0bc601e430689d480f30ee4066846f004d01d630689e680e3000400f804480b7000401b804503c61bbc00f8a4e80af185c4d94045808a1e6a028c5351c09011601b8001008a031402d805700e2014202bc00b12c226ac2248135001627944f189dd1356258400083450016264449f849500ad016e0008037008a14342f6808f00a1015e1dc86671f7e1e4c39a84d0808b00041a6800b12c2273c4d589e308de0114287805700ea016c09083be80eb11bc27c867f00ea037a02bc4f9000a015c5df83b915e62eca022c00b006e000402282a280b7274442189ad1206264c2378e2880af263441e8e2911fd01160478045020e1afc34f403780b600041a68057006e00040f1807900f619d41a28689023a15441c3808504fa0a7403e822b013d021633a8593095101ee7d780851f5e05fc1bb8e9d0c4a164c6b28345079606341e986831e5101e600081e300e70e8c2dd405780020d3402b805b924e185c1bb4057806e145402b80a5021606b41e1840500b61aec55c403780160d6a01ac3b9018d009628680a4800300048058e750002009401a8073006e1b54043808900f6403a039c0350112000403f8078807303ec1d18e50806f00046f34035814200d401c8088806b00046f3811700020094044900b006e01e4039900b1cea402c7788645204200d42b14037800200948058079006e01ce2408e74806f00940008de700f2069c7fa8ecf2016022c0aa8c9700e61914810902319562d5409d8bf7026610dc1e88037098613d47e3408b834e0a543229021204632c4089813b069e15fc7138f1880f3402c30c8286809f215c40788891116013c3898a9b0bd1013e407807310e900be3db880f111221d443783b900e601e2000c02f004a1b54044808b005e009403f804f1a86045c000408b805e045c045402f811200bc04680251a86411a017c0891dba00fc017808b011a009404480af023625f403dc1a50a760d1c33a81350b26182403d84831cca31047ef83e50cc2036c07840bf87263072057c02f0143033c1a7402f811602340128089015e26cc4b489e91332391c1dc84f5017e069408d897d005e13f40508c1c805f00c46b38213164a0dcc1b78b71005e2e2205fc9b3133213d424a89e91cd212dc08d897d0e4a359c39884fd18cd02be057861911a102be0578619117502be30c80ae816f11ac01340af915622e427a83b9017e046c46d86251156178c1dc88b909ea02bc0d280311ace02da05fc8db11820a7c1a08c891d1102de46d862507722354592848d06de170a057c8b9092a) (ReplayFast.packedGroup 6 0x24497834312260d2c41087ef112a07b430f8919012e0074490814f1ef6045448f407980020d240558894803f000446f861d003d01de0928028805f00744904029805e00a2006cea101063aa4006407380020882038c831077220a2033c00112360c7419088f1000e21da013c0070052008c0f185bb1f5e42d42c480731a7a0d340d9800700e213c40078fad072609fc02f804300ee013c1c9805b077219ac2f184f1092a307425a80270a661cac233870d0ebe160c1ff848d0282019c570407797f2266448489b305ce04fa038c00f216a16240f180730b763ebc003807100ee017c02185e3009e13d44cc4077801e078c69e80731f5e16ec85a858900e23eb4003800f0e3e017c021804f077213d44cc8621176d01c60078fad000e01c4007805f0086178c4cc8909010e26ca011c1e30b763ebc0078fad072642d42c480730366001c13f850f1cba01c402f80430bc6013c5fc899900462422038c00f000e2ecc038804280eb13d4633407180be0ee4027406782ea241a032ce691211017e000907700be001c44440639afe1c5a030c25b0176148202fc00101c1017600083fc805f001c017405b80023ae2027c00111ee0c7448f40498a321572021c04311d6000425740438002245c003832110dd0106021804111d1010e000831d12290106000800710ce0c8448a403d80023ac201dc63f000200f469e803b03b6077c758403b807a164c67d8d3d08b637dc70e803b1c76034c83e403d9d7e1b7c1c7403ba15a190201bc0090cea3ac2019c00100123ac2017c0011f9100ae3c6806680530004799401d803a359c492401d808200744968029012a24bc410802b1246105c5508929068a003c05c891f033e14e40c481c509e2058c48e4029868e00a41a6853e805300744968167004200a444a402b803a24b40a2802f112a0d1c29f8028803b0074015402f882e12040a2844107b60a52015c615124900a630e807f1249007e1a48894803b359c49586330c1a24b200bc85b10bd002e04c8cf680073ce45f740018006045c0008003001605f400080030016005c33d85bb023218ec051810c802f0bac18581df03da0224212400b8006045c0154003803e19e4001859100020bac5028e5303be0aa4427400380160004003801f003a000c07980fd1c7219e47568001003e19e40058007003a000c08082eb02be005a001c001000e007c014800905d60d0c1a480030cf206e418d401780160004003801f0052007407980fd026238e408080090696037402e867905d6048c20480d503320e345d482eb00160d0c1a4836d002d000e0008007003e00a41a482eb0616024433c8343038208447068003007618e476b40298002002400f800105d600a46ca802f0b220bac0ef8343007900be000801f0cf200a4017803305d6048c63783090b7500ce1be802f803e19e4014800105d60c2c2c881df1fde00da014c0010692002c0008007005600bc44382dd003e00a407980fd1c7219e4175820f0d321742017c001001200041758343003e19e4017831b06ce027433c81870ba900be00082eb000e0d241858343003e38345e8803b0322001c1a483430016233416e845107de1e62015c00b0002001c00e401f80020d2c00f402986fe368a00fc02900020c240148001003e00ac017837d01fa415a017c55906f900ae000801f00520df407986d08053007c00082eb0616077c0f6802900560d240178d430db6411a017c0290056007c00082eb0616077c0f686db069200bc80d88ae805f007c00082eb00560c2c0ef81ed035100ae0148001069200ac017819b0002001c0a690450c3e06fa017c349000e053430c81948057144c014800105d6007c18581ed03be0d24003842b207e16cc1d18fad0056427c175800706160d0c3348ee500ca05340218e3b0af200bc1948032808719a47728043203e068431f857d009e09140d8402f805e21f2021d0d9181e1812015c06505ba01846d1866f115d00a6000801f005200ac175830b03da044c6a38bd30b6a07b41a48465073e355476f40378ad216d2015c2eb061640fc2f840298002007c0158e2d0a220bac0d6830b03be0d0c0048349000e0194014866901621c8c14b8fed00ee16f403c884b06aa2092014c06505ba018c05880290e463f040508c4c80570bac024830a803f00041a4800b00b62644000800913ca26ac01b804301ba017400f834307de00ac27a89608057125406e84b70e4a07ec3c6802b0a66029a02ec00b13ca26ac4c880e3139d010e0058001000e233401b800905d60d0c18580430122187c0b889790902035a02dc0370002002400f8007068615640808349008602cc7c98e508087002c4668887108227944d583ef139e0b0c641819f145d00de000834900a900a65ba823f14a1007e003800b003b221c1948800802f210449f89c1027203040a78afc802739cc25c400180020d3400981170115004e00580130116007c1e380170b2210dc0008ff5003a0c345028e531fba07740f58d430db6325c60883ad1f8e38741c18f5b1d7a2a8439290cd1d021cec2299048802f022c08b801f0116403421b800100160f1c7fa83b90cd601c47e384f5092a00a42f380171d9e21641c9805d20a100a60148013000204440148013003e10dc7fa80711f8e13d4806866b0772002c1e380011fba00dc0218c97072a)) (q (ReplayFast.packedGroup 6 0x14cc01180750085008e399873d1a0a02e2002c003000a350c001806f0ce619c401a86550c06426c33a86051796008c78a805f01b201a41cb83ab07722d3460a8b9f0b8e1c9433680410c362462002c79b00aa19cc06c867100be01a40028023000600c402883b900120d3401080ed15b201b43978b9d073202b2028c4f51ed101064928083135500d633a867100be00d4054800300de19cc78a80d90082014401080ed1cde01a4037839908e6183c392866d1255014601a8170808300247094035806a000c01d8037801201ca01ac619006a183433a80091256241c46a8027063e222a01ac0d1000700d400180370a32027c338805f01be19d433986630caa247448f802f092a163c306892d003e244c1738dcd072616d43078924806f00dc33a80351232010430b892c808319d448c861b124a195485a80db1dbd00d618e809e804719cc004804e8007027c338805f01be19d433986631e2a000c011898712de010406686111362036c02b4023800619c402f80df0cea198c011891d1246248448c8535006a245a011c00300a2008c30d8970804719c402f80510b161694033809f05ca008a028c0670006037c0288989132225b4338805f0ce6198c4a8841501a61ad42008d55132d014603380030ce2017c03d89c1008625c423483b90e02178c4e380db00a101ee04f80670a6a0b9400186731e2a19c402f80df0cc601ec049858f12fe259c04780c6812714d414881291a0d01ee033867100be026c0214067813e000c3398f150ce2017c06f866300ce25cc03d858b0b1e273c4ea80db0a1e1d444ae848902d602fa03dc2e520263732001c673013e19c402f80df0cea198c001807b01ba024c4e7860f13a9037678a8987019a0102049c67100be000c03d80a9012619d4492860f125502a62c5858f13c1024e04f82e500f619cc78a867100be3dfc39680930522262473b89c0812701a403dc00300860146339850f1e2a027c01b867100be037c33a86630caa014404985b70b6a418c09580d7072638c425a87250e5a1cc403d80a9123e1b0c4d840a9877230e45d98b510a6a16fc7bf892080f726a449189bd01ba2752028cf150bc601444d4892313aa0ee417285ca80a301ec237860d132e01444e2409393da275c49689b3138e163c1728290800719c402f86730006024c06d89b3138e25a44eb809b8caa41b40694093812619cc78a809f0ce2017c06f86750cc61954302850f00d2180c5e58401213603341dc80a916a22ed4491809b139d033648f89ab05ca0a2a054c3b901a6309c5a889c11242026e2e3839905ca3732049c09f0ce2017c33a867300ce261c48e898913220b942c58023852201a2001c673013e19c402f80df0cea008c0338987123a262417280031322162c14889508007019c4c389890a6a18cc2878951082a1d442378bb100062eb2011c6730012013c01180df0ce2017c066809b0c322302011c615006e024c01189ce812719c402f8615015227040218cfb0bc6024a054c67100be037c04dc5350136010a04fc009013e01cc07280370caa42d405440938726024a054c09f001200fa04fc00901c202a404f89008153002405480e1801223cc01b80df0caa42d44808b150ce2017c0048655216a24042c5867311ee125433a88df0cc634fc47282e904c601a2017c02f1255037e3398e5c81bb163c373404b807a011e1a480070096164c86c80468097000402540c98a1e1bbc28a40b58b82054a04fc00901b63bf2045c0b5013e190415c868a80231904045803b002202d40d5863e816b117c344408b81160e8c06d80010562284c02680c9205610f422184850301022e1d1803b011610f422184851aee13147938c52811700241d1801101b600ec048834f1e4e342c344401181b6195482c80110ce219d402f8673007600247fc8099009e022406980a28023195482d85b70b6a416406d8009011602d400840db8066355431f864108b63ba206cc00900b5035e003805a814b029401d86370a29018636e873b029e018469d40d585f6013a046c045011a130a00ec321064a0072068c0d10076293a048ce8f0121034e29a8bc9093219ac1dc84f913bd033e30a8072819b002404c40cb815a2402064c509036903160f1803c80d7203c0cf8884807301ac0394019991603bc4db400d8bd600e40758019074603fc6ba800c802300441a740c1801201fa05fc3b9175902ee00088208173000475940918122193205bc01f0a7d02ce000840a816300047c740af80023b42056c0011cdd029e0008f10814700047c240a180023f2a04cc0011f11016603982fb000e01644464097812e238c0008098812f001c4308001012d026618e890c812f0c84486409586aa27c2037c53b09ae195c84786d51b1d01b6036850d00dd024600f8158811f259c1dc89b081171a5c01e40899f0a3b242018e6c81070b940a540178002005a01dc083000e0bec00e803b06920c840ce40839a86020a043c0270079020e0418085836600f2041c03b1dbd01f6308807980023b2201dcd43007501de2c98349216a00f202cc321003900ee01d8d54803f007c03b8345068e016203bc40f05a1007e1a1803c803b01dc00087db11be007c4928349112a40e400e81df1a7900760008349003a07cc03e83a700f101f60f9807d061603cc80c8d5480fb164c17887a6803b) (ReplayFast.packedGroup 6 0xba405d40238cca125c29b8e2b1b9a3dcc392832f005500862008f5f00fd00466a18010801700446a1800f0006017430e800b1172236c7f2889d118e00d401288bb092a304c29c872500021cc47b7889480170004010800f068a24dc04b80891226000c02e8035128e1fbc031860f0126002c04082408023000c0398054801f004c01b400b868a24e44a38937012e067c019803e8007003c00080470006015c049861300d1000e00880250086000c1b287ef008e02e4011803b00921df42c9876500be012c2db85b501ae073c6aa8333016a0e4c00584011b521e4439e8dd7015d01260498f010c260122023c043008e009a024c8b9113a231c07388168087004c02c400f801e0042011c02300730d2c0134023869a0bec045808e8023008c04986130072010c0088085018d004600180c100020d2444a88b91176231c46d801106ad010e01180930c26004c03988d68073008c0498613002600ec03788d68047004c03b80391366015c02180ad0a7a164c30184010046004c03b8039133226cc02b8043015a14f433387410f2e1a1c39f8729092a012403084b68093004c04a8945068e0d0c0324043801201dc04780398b26000c01d8e5d0a1e012c00385b500a618f406b839300ea026401c8043010d00e601d800300fe013401c8070808702740248c2f00862f02043c09d00922ec2039c01300df0d2403940138c66004c1a6834b011d004e30c801300d218cc01380070195004e009803f8692009a009c03f00260bec05e40138c2a01741a282fb0c1a024c0378057092e000405880a7003e1fbc7d78cfb01da017c1c98012807f0bec30a805d010e00fa054c15d0081024602e80030012033a01bc003006d023647280011f9d00fe0018009017d00961a380a900020234012831d00760332012c00101862254055807d01520bec000808d018606144108923033e000c497803d019a24740298f4f094e0094017803f0bf6024402040cd912a187402e40c3863a02a2046c08d018602a2046c08d0151032e00e81d481530d0c013407d801e02a403e800500b901f603e8509005101f66b080290dd20e8407a807d0d2e040401e407d9a7a024c0008c65020201f400086ef18c9030e17d8072817f01cc05ec61700f1006e00d80788177000444a40b7803a223c00380b0815b236c30c89f0815309dc01440718ac201c2051c08309850276776871913b501360268d5480870f7c021408989fe010a020c52f008101fe20b8040809b106c020403f82b6010201cc4ab00810036286800c804f00e4039861500ba185c476803f004e028a01cc003121600e403f80851122187430f805d11da00ec04c809d009a0904044404d808602642788f4d09f2013447b4039812602a401c407f903a01fc1a6803e80ff01fc02e861d0042224203fc00300fe2072054c613010a224204ec5330a6e14e402081d111ed022e001807e8113000446f406f85f6016a019c0ed1869007e18e80ba8037001c43a4011833e205a005c84b1f860c0a002c61d018d000e00180010009000e31f80010016000c7d1830d043238c450c808a8007002c0568093068a01bc00180110151002e037801b013a3e8c1af86730d1e156c00f800a8037006c3208261018631c200dc0330112030c00d408981263294037830d00be00246388f6b19ba2a043448003055a01042018078806701bc652830d001202f46388f6b19ba1a24749805f00062a0415680888037095c01940058196024c06d80bf000a02dc0fd4005817e032c049800502e60a9432a86050c06033400d8bd71a66051a066c06f04ea306477c868e800b032c04980330396104437280bf0196024c0e5840102ca010406d805d00de00242338bd9069e00143398d1d06e21a2415385330cba168406684c5184203dc0b440cd8c3a231c45c8fe51a9d0016065809302ca01bc793800506e23be434440cb817e002430980c780d2224205fc1b3006502e617382e5122502b61868bcb0c0a19542d081f88147007442c406f8076017404f80ad00de32141a2851d059e0de2037c03b00ba02b408880f900be162c1a680090daa028c037804111da25bc136882b1232126449982e50ed2053c1a986ed066902b66a1803b03f502a6307805c814700ec30d805c813f183c049409b8c3601e2049c0011256007418e888b000e241a047c073007e023630c80688107127402040818a6601ee0e8804080eb0f3c5fe8aa080e314a4020406d869a017430e806980023c1a033cc732145018627a804280bb017400380ca80af359c02040518a1a0232020c0a3000e007444040358732010a018c3490109008e6828bc7130900160018009000a008c4768031120200ec30b80728063001400480810047001401a8003001219540118009031600ec004803d0012009c01f40238c0632142088ee9007900160028035008207cc1c9800300de008c01d86731e2a19c402f80d900a20d341a2803101da12e439280571266185c4a2405780c202e2028c023000a000c01d811a8083000c002803b004600cc0f1811a806320c4424882b00e21c0c41440238052000c002803500de35540118bd919f5008e33980d5000a00d46aa84010caa1814001867100be03640378031057a008c3474031806a00146aa841100061acc01a80051aaa1004001806f0ce2017c06c85830047))) (q (q (ReplayFast.packedGroup 3 0x400c8029003a001c1a181010166223c4318017002a020c0518fab09e201ac2bb8884802b000c03e887d085e203a009c00301060104008c07f013d003e24c890b11ca207446f853d0029000e0098003001600c402c400b803a002c30f801a8017007442b8007018d000e012802700460084005832d001e00043f780110006017430780930132016c050834d006a007c828802d1c8a1c94017804f0f1a34bc03d402586920082011c00f016d0086008800b001e000c02e860f0126187445c88db1fca231c01a80211542017c2c586650046009423c8dcd1176124c03d80410a660524000832d112622540338c9c804b) (ReplayFast.packedGroup 2 0x1a000c001007201b4000c091000e0174000808d068a0012000c00300fa0244003804f0162000419687ef0022003c217801e80230004048832d0fde001c058805d0026000c04180291e3a03d40548091000e0174008809a8027000c03e804f0132320c3c886eb0c36009c03c90690292004a003c00300fa)) (q (ReplayFast.packedGroup 1 0x141a48005006202fc0028001000601f48658349008a42cc06280c8800b001c00480048017003401440078002000c005807d011e029401e40058696) (ReplayFast.packedGroup 0 0x18001000a0024003802904d60142004c001000e000c00580d1000f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26458 : (runProg 6 (evenMask 217) (s26458,get4 s26458 0) p26458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h69 h75 h79 h94 h96 h100 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s26458 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4892 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,(R Z6729 u116 116),Z943,Z943⟩,Z1871,Z2764⟩,⟨⟨Z292,(R (R Z5170 u60 60) u124 124),Z292,Z292⟩,⟨Z1077,Z6938,Z1077,Z1077⟩,Z2070,Z3231⟩,⟨⟨Z482,(R (R Z5406 u60 60) u124 124),Z482,Z482⟩,⟨(R u28 Z1302 28),Z7349,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2255,Z3644⟩,⟨⟨(R u94 Z695 94),(R (R Z5750 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1692 65),Z7777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2503 u110 110) u128 128),Z3841⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4964 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z972 28),Z6807,(R u28 Z972 28),(R u28 Z972 28)⟩,(R Z1920 u69 69),Z2826⟩,⟨⟨Z334,(R Z5247 u100 100),Z334,Z334⟩,⟨(R u7 Z1132 7),(R Z7026 u119 119),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2119 121),Z3357⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R Z5486 u60 60) u124 124),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7466 u116 116),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2320 u46 46) u61 61),Z3694⟩,⟨⟨(R u32 Z777 32),(R (R Z5794 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1746,Z7808,Z1746,Z1746⟩,(R u121 Z2551 121),(R (R Z4703 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5045 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z988 28),(R Z6861 u116 116),(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R Z1974 u110 110) u118 118),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u71 Z369 71),(R (R Z5290 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,Z7096,Z1182,Z1182⟩,(R (R Z2183 u110 110) u122 122),Z3456⟩,⟨⟨Z585,Z5576,Z585,Z585⟩,⟨(R Z1499 u125 125),Z7561,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2417,Z3739⟩,⟨⟨(R u65 Z847 65),(R (R Z5826 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z7849 u116 116),Z1790,Z1790⟩,Z2619,Z4776⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5108,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1046,Z6892,Z1046,Z1046⟩,(R u71 Z2016 71),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z446,Z5330,Z446,Z446⟩,⟨(R Z1233 u96 96),(R Z7165 u116 116),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2226,Z3551⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R Z5696 u60 60) u100 100) u124 124),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1597,Z7656,Z1597,Z1597⟩,(R Z2452 u79 79),Z3793⟩,⟨⟨Z902,(R (R Z5858 u60 60) u124 124),Z902,Z902⟩,Z1825,Z2670,Z4825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4901 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z950,Z6737,Z950,Z950⟩,Z1895,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R Z297 u69 69),(R (R Z5185 u60 60) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1103,Z6960,Z1103,Z1103⟩,(R Z2077 u100 100),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨Z488,(R (R Z5415 u60 60) u124 124),Z488,Z488⟩,⟨(R u94 Z1331 94),Z7366,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2272,Z3651⟩,⟨⟨(R u7 Z714 7),(R (R Z5766 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z7781 u119 119),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2507,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5000 u60 60) u100 100) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z6817 u119 119),Z976,Z976⟩,Z1924,Z2839⟩,⟨⟨(R u7 Z341 7),(R Z5255 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z7059,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2126 121),Z3382⟩,⟨⟨(R u28 Z560 28),(R (R Z5501 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z7484 u116 116),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R (R Z2342 u110 110) u125 125),Z3710⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z5800 u60 60) u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1758,(R Z7821 u116 116),Z1758,Z1758⟩,(R u54 Z2567 54),Z4737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5054 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z999,(R Z6872 u116 116),Z999,Z999⟩,(R u7 Z1981 7),(R u57 Z2939 57)⟩,⟨⟨(R u1 Z392 1),Z5299,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1200 32),Z7124,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2189,Z3500⟩,⟨⟨Z599,(R Z5657 u100 100),Z599,Z599⟩,⟨(R u126 (R u94 Z1544 94) 126),Z7598,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,Z2428,Z3757⟩,⟨⟨(R u65 Z854 65),Z5836,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1808,Z2632,(R (R Z4782 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5132 u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,Z6896,Z1054,Z1054⟩,Z2041,(R u57 Z3031 57)⟩,⟨⟨Z456,(R Z5354 u100 100),Z456,Z456⟩,⟨(R u57 Z1248 57),Z7293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u75 Z2233 75),Z3589⟩,⟨⟨Z653,(R (R (R Z5705 u60 60) u100 100) u124 124),Z653,Z653⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7683 u116 116),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2461,Z3818⟩,⟨⟨Z906,(R (R Z5866 u60 60) u124 124),Z906,Z906⟩,Z1829,Z2678,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4930,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z6780,Z961,Z961⟩,Z1900,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u7 Z306 7),(R (R Z5206 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z6990 u116 116),Z1108,Z1108⟩,(R Z2082 u100 100),(R (R Z3263 u119 119) u125 125)⟩,⟨⟨Z492,Z5427,Z492,Z492⟩,⟨(R u75 Z1379 75),(R Z7393 u116 116),(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R Z2291 u124 124),Z3663⟩,⟨⟨Z758,(R (R Z5777 u60 60) u124 124),Z758,Z758⟩,⟨Z1706,Z7791,Z1706,Z1706⟩,(R u121 Z2535 121),Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5027 u60 60) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z6848,Z980,Z980⟩,(R u54 Z1934 54),Z2851⟩,⟨⟨(R u71 Z361 71),Z5265,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z7069,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2145,Z3388⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5530 u60 60) u100 100) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1461,(R Z7510 u116 116),Z1461,Z1461⟩,(R Z2347 u125 125),Z3716⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5812 u60 60) u124 124),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1762 u100 100),Z7827,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2584 u58 58),(R (R Z4749 u60 60) u124 124)⟩⟩,⟨⟨⟨Z163,Z5067,Z163,Z163⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z6879 u116 116),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u7 Z1990 7),(R u57 Z2947 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z5305 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1215,(R Z7143 u116 116),Z1215,Z1215⟩,(R Z2213 u11 11),Z3506⟩,⟨⟨Z615,(R (R (R Z5670 u60 60) u100 100) u124 124),Z615,Z615⟩,⟨Z1553,Z7614,Z1553,Z1553⟩,Z2435,Z3762⟩,⟨⟨Z877,Z5842,Z877,Z877⟩,(R (R Z1816 u67 67) u100 100),(R (R Z2660 u116 116) u119 119),Z4791⟩⟩,⟨⟨⟨Z247,Z5142,Z247,Z247⟩,⟨Z1064,(R Z6900 u119 119),Z1064,Z1064⟩,Z2048,(R u121 Z3055 121)⟩,⟨⟨Z467,Z5375,Z467,Z467⟩,⟨(R u121 Z1271 121),Z7298,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2242,Z3596⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5730 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u32 Z1614 32),(R Z7717 u119 119),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R (R Z2477 u46 46) u64 64),Z3824⟩,⟨⟨Z913,(R (R Z5872 u60 60) u124 124),Z913,Z913⟩,Z1833,(R Z2687 u60 60),(R (R Z4874 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4944,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u67 67),Z6795,(R Z968 u67 67),(R Z968 u67 67)⟩,Z1909,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨(R u71 Z321 71),Z5229,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u94 Z1116 94),(R Z7014 u116 116),(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R u57 Z2095 57),Z3326⟩,⟨⟨(R u75 Z535 75),(R (R Z5462 u60 60) u124 124),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u75 Z1387 75),Z7453,(R u75 Z1387 75),(R u75 Z1387 75)⟩,Z2295,Z3670⟩,⟨⟨(R u32 Z770 32),(R (R Z5786 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1726,Z7798,Z1726,Z1726⟩,(R u121 Z2544 121),Z3886⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5037,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z984 28),(R Z6854 u116 116),(R u28 Z984 28),(R u28 Z984 28)⟩,Z1957,Z2888⟩,⟨⟨(R u71 Z365 71),(R (R Z5275 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z7078,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2161 u46 46) u58 58),Z3446⟩,⟨⟨(R u75 Z577 75),(R (R Z5557 u60 60) u124 124),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u94 Z1475 94),Z7548,(R u94 Z1475 94),(R u94 Z1475 94)⟩,Z2407,Z3722⟩,⟨⟨(R u1 Z823 1),Z5817,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,Z7837,Z1773,Z1773⟩,(R (R Z2611 u118 118) u122 122),Z4769⟩⟩,⟨⟨⟨Z179,(R (R Z5086 u60 60) u124 124),Z179,Z179⟩,⟨(R (R Z1022 u92 92) u116 116),Z6887,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,(R u7 Z1997 7),(R u121 Z2957 121)⟩,⟨⟨(R u65 Z430 65),Z5311,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1227,(R Z7156 u116 116),Z1227,Z1227⟩,(R u75 Z2222 75),Z3524⟩,⟨⟨Z635,(R Z5686 u100 100),Z635,Z635⟩,⟨Z1566,(R Z7628 u116 116),Z1566,Z1566⟩,Z2444,Z3778⟩,⟨⟨Z892,Z5851,Z892,Z892⟩,Z1821,(R (R Z2664 u116 116) u119 119),Z4803⟩⟩,⟨⟨⟨Z286,(R (R Z5155 u60 60) u124 124),Z286,Z286⟩,⟨(R Z1073 u69 69),Z6925,(R Z1073 u69 69),(R Z1073 u69 69)⟩,Z2055,(R u121 Z3059 121)⟩,⟨⟨Z476,(R (R Z5395 u60 60) u124 124),Z476,Z476⟩,⟨(R u121 Z1280 121),Z7316,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2247,Z3615⟩,⟨⟨(R u94 Z684 94),(R (R Z5741 u60 60) u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1663 1),Z7769,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2487,Z3835⟩,⟨⟨Z938,Z6718,Z938,Z938⟩,Z1837,(R Z2692 u60 60),Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4893,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z945,Z6732,Z945,Z945⟩,Z1879,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨(R Z294 u69 69),Z5173,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1079,Z6939,Z1079,Z1079⟩,Z2071,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z484,Z5407,Z484,Z484⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z7351 u116 116),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2257,Z3645⟩,⟨⟨(R Z700 u110 110),(R (R Z5752 u60 60) u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z7778,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2504 u110 110) u128 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4969,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z6812,Z973,Z973⟩,(R Z1921 u69 69),Z2827⟩,⟨⟨(R u7 Z337 7),(R Z5252 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z7027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u121 Z2121 121),Z3359⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R Z5492 u60 60) u124 124),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7470,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2332,Z3696⟩,⟨⟨Z795,Z5795,Z795,Z795⟩,⟨Z1755,(R Z7810 u116 116),Z1755,Z1755⟩,Z2556,Z4733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z989,Z6864,Z989,Z989⟩,(R (R Z1975 u110 110) u118 118),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩,⟨⟨(R u71 Z370 71),Z5292,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u32 Z1193 32),(R Z7105 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R (R Z2185 u110 110) u122 122),Z3458⟩,⟨⟨Z587,(R (R Z5582 u60 60) u124 124),Z587,Z587⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7576 u116 116),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,Z2425,Z3741⟩,⟨⟨(R u65 Z849 65),Z5831,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z7850 u119 119),Z1791,Z1791⟩,Z2620,Z4777⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),(R (R Z5113 u60 60) u124 124),(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1049,Z6893,Z1049,Z1049⟩,(R u71 Z2018 71),Z3018⟩,⟨⟨Z447,Z5333,Z447,Z447⟩,⟨(R Z1234 u96 96),Z7167,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u75 Z2228 75),Z3564⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5700 u60 60) u100 100) u124 124),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7658 u116 116),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R Z2453 u79 79),Z3795⟩,⟨⟨Z903,(R (R Z5860 u60 60) u124 124),Z903,Z903⟩,Z1826,Z2672,(R (R (R Z4847 u60 60) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4903 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z952,Z6744,Z952,Z952⟩,Z1897,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨(R Z298 u69 69),(R (R Z5188 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u94 Z1104 94),(R Z6969 u116 116),(R u94 Z1104 94),(R u94 Z1104 94)⟩,(R Z2078 u100 100),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨Z489,(R (R Z5417 u60 60) u124 124),Z489,Z489⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z7375 u116 116),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2275,Z3653⟩,⟨⟨(R u7 Z719 7),(R (R Z5772 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),Z7787,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2509 57),Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5010 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R Z6827 u116 116),Z977,Z977⟩,Z1925,Z2848⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z7060,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2128 121),Z3384⟩,⟨⟨(R u28 Z562 28),(R (R Z5504 u60 60) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R u28 Z1418 28) u60 60),Z7490,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,(R (R Z2344 u110 110) u125 125),Z3712⟩,⟨⟨(R Z806 u79 79),(R (R Z5805 u60 60) u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1759 u100 100),(R Z7822 u119 119),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u54 Z2572 54),(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5056 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z6874,Z1002,Z1002⟩,(R u7 Z1984 7),(R u57 Z2940 57)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z5300,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1205,(R Z7126 u116 116),Z1205,Z1205⟩,Z2194,Z3501⟩,⟨⟨Z602,(R Z5659 u100 100),Z602,Z602⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7603 u116 116),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,Z2430,Z3758⟩,⟨⟨(R u65 Z856 65),(R (R Z5837 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1813 u67 67) u100 100),Z2634,Z4783⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5133 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1056,Z6897,Z1056,Z1056⟩,Z2042,(R u57 Z3032 57)⟩,⟨⟨Z458,(R (R (R Z5361 u60 60) u100 100) u124 124),Z458,Z458⟩,⟨(R u121 Z1265 121),Z7294,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u75 Z2234 75),Z3591⟩,⟨⟨Z654,(R (R (R Z5707 u60 60) u100 100) u124 124),Z654,Z654⟩,⟨(R Z1605 u79 79),(R Z7703 u116 116),(R Z1605 u79 79),(R Z1605 u79 79)⟩,Z2463,Z3821⟩,⟨⟨Z909,(R (R Z5868 u60 60) u124 124),Z909,Z909⟩,Z1830,Z2679,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4931,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u67 67),Z6782,(R Z964 u67 67),(R Z964 u67 67)⟩,Z1902,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u7 Z315 7),Z5208,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1110 94),Z7001,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2083,Z3318⟩,⟨⟨(R u75 Z522 75),(R (R Z5429 u60 60) u124 124),(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1381 75),Z7412,(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R (R Z2292 u100 100) u124 124),Z3665⟩,⟨⟨Z759,Z5778,Z759,Z759⟩,⟨Z1712,(R Z7792 u116 116),Z1712,Z1712⟩,(R u121 Z2538 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5031,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z981 28),Z6849,(R u28 Z981 28),(R u28 Z981 28)⟩,Z1937,Z2878⟩,⟨⟨(R u71 Z362 71),(R (R Z5266 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z7073,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2151,Z3390⟩,⟨⟨(R u75 Z573 75),(R (R Z5540 u60 60) u124 124),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7519,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2401,Z3718⟩,⟨⟨Z811,(R (R Z5814 u60 60) u124 124),Z811,Z811⟩,⟨Z1763,(R Z7828 u116 116),Z1763,Z1763⟩,Z2596,Z4750⟩⟩,⟨⟨⟨Z164,Z5069,Z164,Z164⟩,⟨(R Z1019 u116 116),(R (R Z6883 u116 116) u119 119),(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u7 Z1993 7),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z5307,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1220,Z7148,Z1220,Z1220⟩,Z2217,Z3519⟩,⟨⟨Z621,(R (R (R Z5678 u60 60) u100 100) u124 124),Z621,Z621⟩,⟨(R u32 Z1554 32),(R Z7621 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2438,Z3763⟩,⟨⟨Z884,(R (R Z5845 u60 60) u124 124),Z884,Z884⟩,(R Z1817 u67 67),(R (R Z2661 u116 116) u119 119),Z4792⟩⟩,⟨⟨⟨Z267,Z5145,Z267,Z267⟩,⟨Z1067,Z6919,Z1067,Z1067⟩,Z2052,(R u121 Z3056 121)⟩,⟨⟨Z469,(R (R Z5380 u60 60) u124 124),Z469,Z469⟩,⟨(R u121 Z1274 121),Z7299,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2243,Z3609⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5736 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7727,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R (R Z2478 u46 46) u64 64),Z3825⟩,⟨⟨Z914,Z6713,Z914,Z914⟩,Z1834,Z2689,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4945,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u67 67),Z6803,(R Z969 u67 67),(R Z969 u67 67)⟩,Z1911,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨(R u71 Z322 71),Z5232,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1119 94),Z7016,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R u121 Z2112 121),Z3328⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),Z5466,(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R Z1389 u92 92),Z7457,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2310,Z3689⟩,⟨⟨Z771,(R (R Z5788 u60 60) u124 124),Z771,Z771⟩,⟨Z1729,Z7799,Z1729,Z1729⟩,(R u121 Z2547 121),Z4177⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5040 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z985 28),Z6856,(R u28 Z985 28),(R u28 Z985 28)⟩,Z1963,(R u54 Z2894 54)⟩,⟨⟨(R u71 Z366 71),(R (R Z5283 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),Z7088,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2162 u46 46) u58 58),Z3451⟩,⟨⟨(R u75 Z579 75),(R (R Z5564 u60 60) u124 124),(R u75 Z579 75),(R u75 Z579 75)⟩,⟨(R u94 Z1476 94),Z7549,(R u94 Z1476 94),(R u94 Z1476 94)⟩,Z2411,Z3733⟩,⟨⟨(R u65 Z840 65),Z5820,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z7842 u116 116) u119 119),Z1787,Z1787⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z4770⟩⟩,⟨⟨⟨Z181,Z5088,Z181,Z181⟩,⟨Z1023,Z6888,Z1023,Z1023⟩,(R u71 Z2007 71),(R u121 Z2961 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5312 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u96 96),Z7158,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2223,Z3545⟩,⟨⟨Z644,(R Z5690 u100 100),Z644,Z644⟩,⟨Z1579,(R (R Z7632 u116 116) u119 119),Z1579,Z1579⟩,(R Z2449 u79 79),Z3780⟩,⟨⟨Z894,(R (R Z5852 u60 60) u124 124),Z894,Z894⟩,Z1822,(R Z2665 u119 119),(R (R Z4811 u60 60) u124 124)⟩⟩,⟨⟨⟨Z288,Z5160,Z288,Z288⟩,⟨(R Z1074 u69 69),Z6928,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2058,(R u121 Z3060 121)⟩,⟨⟨Z479,Z5396,Z479,Z479⟩,⟨Z1288,Z7332,Z1288,Z1288⟩,Z2249,Z3619⟩,⟨⟨(R u94 Z686 94),(R (R Z5745 u60 60) u124 124),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u1 Z1666 1),Z7771,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2489,Z3837⟩,⟨⟨Z940,Z6720,Z940,Z940⟩,Z1838,Z2719,Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4896 u60 60) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z947,Z6733,Z947,Z947⟩,Z1893,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨(R Z295 u69 69),(R (R Z5176 u60 60) u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1082,Z6942,Z1082,Z1082⟩,Z2072,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z486,(R (R Z5410 u60 60) u124 124),Z486,Z486⟩,⟨(R u94 Z1319 94),Z7362,(R u94 Z1319 94),(R u94 Z1319 94)⟩,Z2260,Z3647⟩,⟨⟨(R u7 Z707 7),Z5758,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z7779,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2505 u128 128),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4977 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,Z6814,Z974,Z974⟩,(R Z1922 u69 69),Z2830⟩,⟨⟨(R u7 Z339 7),(R Z5253 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z7032 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2123 121),Z3372⟩,⟨⟨Z546,(R (R Z5497 u60 60) u124 124),Z546,Z546⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7473 u119 119),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2334,Z3707⟩,⟨⟨Z797,Z5796,Z797,Z797⟩,⟨Z1756,Z7812,Z1756,Z1756⟩,Z2560,Z4734⟩⟩,⟨⟨⟨Z87,(R (R Z5049 u60 60) u124 124),Z87,Z87⟩,⟨(R u28 Z990 28),Z6865,(R u28 Z990 28),(R u28 Z990 28)⟩,(R (R Z1976 u110 110) u118 118),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨Z386,Z5295,Z386,Z386⟩,⟨Z1195,Z7111,Z1195,Z1195⟩,(R (R Z2187 u110 110) u122 122),Z3491⟩,⟨⟨Z590,(R (R Z5584 u60 60) u124 124),Z590,Z590⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7584,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,Z2426,Z3754⟩,⟨⟨(R u65 Z851 65),(R (R Z5833 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1803,Z2623,Z4778⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5114,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨Z1050,Z6894,Z1050,Z1050⟩,(R u71 Z2021 71),(R u57 Z3029 57)⟩,⟨⟨Z452,(R (R Z5338 u60 60) u124 124),Z452,Z452⟩,⟨(R u57 Z1239 57),(R Z7168 u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u75 Z2230 75),Z3570⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5702 u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7669,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,Z2454,Z3799⟩,⟨⟨Z904,(R (R Z5862 u60 60) u124 124),Z904,Z904⟩,Z1827,Z2673,Z4849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4914,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R Z6746 u116 116),Z954,Z954⟩,Z1898,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R u7 Z304 7),(R (R Z5190 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z6975,Z1105,Z1105⟩,(R Z2079 u100 100),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z490,Z5424,Z490,Z490⟩,⟨Z1341,Z7379,Z1341,Z1341⟩,Z2281,Z3656⟩,⟨⟨(R u7 Z720 7),Z5774,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z7788,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2512 57),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5013,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z978 28),Z6835,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1928,Z2849⟩,⟨⟨(R u7 Z343 7),Z5262,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z7061,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2131,Z3385⟩,⟨⟨(R u28 Z563 28),(R (R Z5506 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1447,(R Z7499 u116 116),Z1447,Z1447⟩,(R (R Z2345 u110 110) u125 125),Z3713⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5806,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R Z1760 u100 100),Z7823,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2576,Z4745⟩⟩,⟨⟨⟨Z141,Z5062,Z141,Z141⟩,⟨Z1008,(R Z6876 u116 116),Z1008,Z1008⟩,(R u7 Z1986 7),(R u57 Z2941 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z5301 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,Z7137,Z1209,Z1209⟩,Z2210,Z3503⟩,⟨⟨Z605,(R Z5660 u100 100),Z605,Z605⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7605,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,Z2432,Z3759⟩,⟨⟨Z859,Z5840,Z859,Z859⟩,(R (R Z1814 u67 67) u100 100),Z2655,Z4785⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5135 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1058,Z6898,Z1058,Z1058⟩,Z2044,(R u57 Z3033 57)⟩,⟨⟨Z459,(R (R Z5371 u60 60) u124 124),Z459,Z459⟩,⟨(R u121 Z1268 121),Z7295,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u75 Z2235 75),Z3593⟩,⟨⟨Z657,(R (R Z5715 u60 60) u124 124),Z657,Z657⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7704 u119 119),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2472,Z3822⟩,⟨⟨Z910,(R (R Z5869 u60 60) u124 124),Z910,Z910⟩,Z1831,Z2682,(R (R Z4866 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4934,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u67 67),(R Z6791 u116 116),(R Z966 u67 67),(R Z966 u67 67)⟩,Z1903,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R u7 Z316 7),(R (R Z5220 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u94 Z1113 94),Z7005,(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R u57 Z2086 57),Z3319⟩,⟨⟨(R u75 Z523 75),(R Z5445 u100 100),(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1384 75),(R Z7421 u116 116),(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R (R Z2293 u100 100) u124 124),Z3666⟩,⟨⟨(R u32 Z761 32),(R (R Z5781 u60 60) u124 124),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1723,(R Z7794 u116 116),Z1723,Z1723⟩,(R u121 Z2541 121),Z3884⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5034 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,Z6851,Z982,Z982⟩,Z1951,Z2884⟩,⟨⟨(R u71 Z363 71),Z5271,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z7074,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2157 u46 46) u58 58),Z3415⟩,⟨⟨(R u75 Z574 75),Z5545,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7520 u116 116),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2402,Z3719⟩,⟨⟨(R u1 Z814 1),Z5815,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u100 100),(R Z7829 u119 119),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z4761⟩⟩,⟨⟨⟨Z165,Z5070,Z165,Z165⟩,⟨(R (R Z1020 u92 92) u116 116),Z6885,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,(R u7 Z1995 7),(R u121 Z2955 121)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5308 u60 60) u124 124),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1221,Z7154,Z1221,Z1221⟩,(R u75 Z2219 75),Z3521⟩,⟨⟨Z625,(R Z5682 u100 100),Z625,Z625⟩,⟨(R u32 Z1557 32),(R Z7622 u119 119),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2439,Z3764⟩,⟨⟨Z887,(R (R Z5848 u60 60) u124 124),Z887,Z887⟩,Z1819,(R (R Z2662 u116 116) u119 119),(R (R Z4797 u60 60) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z5146 u60 60) u124 124),Z268,Z268⟩,⟨(R Z1070 u69 69),Z6923,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2053,(R u121 Z3057 121)⟩,⟨⟨Z470,Z5381,Z470,Z470⟩,⟨(R u121 Z1276 121),Z7300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2244,Z3610⟩,⟨⟨Z679,Z5739,Z679,Z679⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7728 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R (R Z2480 u46 46) u64 64),Z3830⟩,⟨⟨Z915,Z6715,Z915,Z915⟩,Z1835,(R Z2690 u60 60),(R (R Z4881 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4950 u60 60) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z970,(R Z6804 u116 116),Z970,Z970⟩,Z1914,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z5233 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),Z7018,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u121 Z2115 121),Z3351⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R Z5471 u60 60) u124 124),(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7459 u116 116),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R (R Z2316 u46 46) u61 61),Z3690⟩,⟨⟨Z773,Z5790,Z773,Z773⟩,⟨Z1743,(R Z7801 u116 116),Z1743,Z1743⟩,(R u121 Z2548 121),(R (R Z4305 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z6858,Z986,Z986⟩,(R (R Z1971 u110 110) u118 118),Z2897⟩,⟨⟨(R u71 Z367 71),Z5286,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),Z7091,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2166,Z3452⟩,⟨⟨(R u75 Z581 75),Z5574,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨Z1485,(R Z7551 u119 119),Z1485,Z1485⟩,Z2413,Z3735⟩,⟨⟨(R u65 Z843 65),(R (R Z5821 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z7843,Z1788,Z1788⟩,Z2613,Z4774⟩⟩,⟨⟨⟨Z184,(R (R Z5100 u60 60) u124 124),Z184,Z184⟩,⟨Z1032,Z6889,Z1032,Z1032⟩,(R u71 Z2010 71),(R u121 Z2962 121)⟩,⟨⟨Z440,Z5320,Z440,Z440⟩,⟨(R Z1230 u96 96),Z7159,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u75 Z2224 75),Z3546⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5691 u60 60) u100 100) u124 124),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1592,(R Z7641 u116 116),Z1592,Z1592⟩,(R Z2450 u79 79),Z3784⟩,⟨⟨Z897,(R (R Z5855 u60 60) u124 124),Z897,Z897⟩,Z1823,Z2667,Z4816⟩⟩,⟨⟨⟨Z289,(R (R Z5163 u60 60) u124 124),Z289,Z289⟩,⟨(R Z1075 u69 69),Z6933,(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2059,(R Z3069 u124 124)⟩,⟨⟨Z480,(R (R Z5401 u60 60) u124 124),Z480,Z480⟩,⟨(R u28 Z1290 28),Z7337,(R u28 Z1290 28),(R u28 Z1290 28)⟩,Z2251,Z3620⟩,⟨⟨Z689,Z5747,Z689,Z689⟩,⟨(R u1 Z1672 1),Z7772,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2498,Z3839⟩,⟨⟨Z941,Z6724,Z941,Z941⟩,Z1839,(R u54 Z2722 54),(R (R Z4887 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4899 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z948,Z6735,Z948,Z948⟩,Z1894,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨(R Z296 u69 69),(R (R Z5181 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1088,(R Z6957 u116 116),Z1088,Z1088⟩,Z2076,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z487,(R (R Z5413 u60 60) u124 124),Z487,Z487⟩,⟨(R u94 Z1320 94),Z7364,(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2269,Z3649⟩,⟨⟨(R u7 Z713 7),(R (R Z5759 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z7780 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2506 u110 110) u128 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4995 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z975 28),(R Z6816 u116 116),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z1923 u69 69),Z2836⟩,⟨⟨(R u7 Z340 7),(R Z5254 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z7055,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2125 121),Z3375⟩,⟨⟨(R u28 Z558 28),Z5498,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7483,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2336,Z3708⟩,⟨⟨Z802,Z5799,Z802,Z802⟩,⟨Z1757,(R Z7813 u116 116),Z1757,Z1757⟩,(R u54 Z2566 54),Z4735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5052 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z997,(R Z6867 u116 116),Z997,Z997⟩,Z1977,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z387,(R (R Z5296 u60 60) u124 124),Z387,Z387⟩,⟨(R u32 Z1197 32),Z7114,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2188 u110 110) u122 122),Z3498⟩,⟨⟨(R Z598 u92 92),(R (R Z5586 u60 60) u124 124),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z7586 u116 116),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,Z2427,Z3756⟩,⟨⟨(R u65 Z853 65),(R (R Z5835 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1805,Z2626,Z4781⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),(R Z5129 u100 100),(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1053,Z6895,Z1053,Z1053⟩,Z2030,(R u57 Z3030 57)⟩,⟨⟨Z453,Z5339,Z453,Z453⟩,⟨(R u57 Z1242 57),(R Z7169 u119 119),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2232,Z3585⟩,⟨⟨Z652,(R (R (R Z5703 u60 60) u100 100) u124 124),Z652,Z652⟩,⟨(R (R Z1603 u79 79) u96 96),Z7682,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2459,Z3800⟩,⟨⟨Z905,(R (R Z5864 u60 60) u124 124),Z905,Z905⟩,Z1828,Z2676,(R (R Z4857 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4919 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,Z6764,Z958,Z958⟩,Z1899,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u7 Z305 7),(R (R Z5192 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u94 Z1107 94),(R Z6980 u116 116),(R u94 Z1107 94),(R u94 Z1107 94)⟩,(R Z2081 u100 100),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨Z491,Z5425,Z491,Z491⟩,⟨(R u28 Z1346 28),Z7384,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R (R Z2289 u100 100) u124 124),Z3661⟩,⟨⟨(R u7 Z725 7),Z5776,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),(R Z7789 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2518 57),Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5019 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z979 28),(R Z6837 u116 116),(R u28 Z979 28),(R u28 Z979 28)⟩,Z1931,Z2850⟩,⟨⟨(R u7 Z344 7),Z5264,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z7064,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2136,Z3386⟩,⟨⟨Z564,(R (R Z5508 u60 60) u124 124),Z564,Z564⟩,⟨Z1459,Z7505,Z1459,Z1459⟩,(R (R Z2346 u110 110) u125 125),Z3715⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z5809 u60 60) u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R Z1761 u100 100),(R Z7825 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u54 Z2579 54),Z4746⟩⟩,⟨⟨⟨Z162,Z5066,Z162,Z162⟩,⟨(R Z1017 u92 92),Z6878,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u7 Z1987 7),(R u57 Z2945 57)⟩,⟨⟨(R u65 Z421 65),Z5302,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z7141,Z1212,Z1212⟩,(R Z2212 u11 11),Z3505⟩,⟨⟨Z609,(R (R (R Z5661 u60 60) u100 100) u124 124),Z609,Z609⟩,⟨(R (R u94 Z1547 94) u96 96),Z7612,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,Z2433,Z3760⟩,⟨⟨Z864,(R (R Z5841 u60 60) u124 124),Z864,Z864⟩,(R (R Z1815 u67 67) u100 100),Z2659,Z4789⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5136 u60 60) u100 100) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1062,(R Z6899 u116 116),Z1062,Z1062⟩,Z2047,(R u57 Z3034 57)⟩,⟨⟨Z461,Z5374,Z461,Z461⟩,⟨(R u121 Z1270 121),Z7296,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2236,Z3595⟩,⟨⟨Z663,(R (R Z5723 u60 60) u124 124),Z663,Z663⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z7710 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R (R Z2475 u46 46) u64 64),Z3823⟩,⟨⟨Z911,(R (R Z5871 u60 60) u124 124),Z911,Z911⟩,Z1832,Z2685,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4935 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u67 67),Z6793,(R Z967 u67 67),(R Z967 u67 67)⟩,Z1905,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨(R u7 Z317 7),Z5221,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,(R Z7007 u116 116),Z1114,Z1114⟩,(R u57 Z2089 57),Z3322⟩,⟨⟨(R u75 Z529 75),(R (R (R Z5452 u60 60) u100 100) u124 124),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u75 Z1386 75),(R Z7442 u116 116),(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R (R Z2294 u100 100) u124 124),Z3668⟩,⟨⟨Z769,(R (R Z5784 u60 60) u124 124),Z769,Z769⟩,⟨Z1724,(R (R Z7796 u116 116) u119 119),Z1724,Z1724⟩,(R u121 Z2542 121),Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z983,Z6852,Z983,Z983⟩,Z1954,Z2885⟩,⟨⟨(R u71 Z364 71),Z5274,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z7075,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2159 u46 46) u58 58),Z3443⟩,⟨⟨(R u75 Z576 75),(R (R Z5549 u60 60) u124 124),(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7531,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2404,Z3721⟩,⟨⟨(R u1 Z817 1),(R (R Z5816 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R (R Z7832 u116 116) u119 119),Z1765,Z1765⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4766 u60 60) u124 124)⟩⟩,⟨⟨⟨Z166,(R (R Z5071 u60 60) u124 124),Z166,Z166⟩,⟨(R (R Z1021 u92 92) u116 116),Z6886,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R u7 Z1996 7),(R u121 Z2956 121)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5310 u60 60) u124 124),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1224,Z7155,Z1224,Z1224⟩,Z2220,Z3522⟩,⟨⟨Z632,(R (R (R Z5685 u60 60) u100 100) u124 124),Z632,Z632⟩,⟨(R u32 Z1560 32),Z7627,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2441,Z3776⟩,⟨⟨Z891,(R (R Z5850 u60 60) u124 124),Z891,Z891⟩,Z1820,(R Z2663 u116 116),Z4798⟩⟩,⟨⟨⟨Z270,Z5150,Z270,Z270⟩,⟨(R Z1072 u69 69),Z6924,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2054,(R u121 Z3058 121)⟩,⟨⟨Z473,(R (R Z5388 u60 60) u124 124),Z473,Z473⟩,⟨(R u121 Z1277 121),Z7303,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2246,Z3613⟩,⟨⟨(R u94 Z681 94),Z5740,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1659,(R (R Z7732 u116 116) u119 119),Z1659,Z1659⟩,Z2485,Z3833⟩,⟨⟨Z917,Z6716,Z917,Z917⟩,Z1836,(R Z2691 u60 60),Z4882⟩⟩⟩,⟨⟨⟨⟨Z35,Z4951,Z35,Z35⟩,⟨Z971,Z6806,Z971,Z971⟩,(R Z1919 u69 69),(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z5234,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨Z1129,Z7019,Z1129,Z1129⟩,(R u121 Z2117 121),Z3353⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z5479 u60 60) u124 124),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u28 Z1396 28),(R Z7460 u119 119),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R (R Z2318 u46 46) u61 61),Z3691⟩,⟨⟨(R u32 Z774 32),Z5793,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1744,(R Z7802 u119 119),Z1744,Z1744⟩,(R u121 Z2550 121),(R (R Z4307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5044,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z987 28),Z6859,(R u28 Z987 28),(R u28 Z987 28)⟩,(R Z1973 u118 118),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u71 Z368 71),Z5289,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z7092,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2177,Z3454⟩,⟨⟨Z583,(R (R Z5575 u60 60) u124 124),Z583,Z583⟩,⟨Z1487,Z7558,Z1487,Z1487⟩,Z2415,Z3737⟩,⟨⟨(R u65 Z845 65),Z5825,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z7844 u116 116),Z1789,Z1789⟩,Z2617,Z4775⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5101,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1044,Z6890,Z1044,Z1044⟩,(R u71 Z2012 71),(R u121 Z2963 121)⟩,⟨⟨Z441,(R (R Z5325 u60 60) u124 124),Z441,Z441⟩,⟨(R Z1232 u96 96),Z7163,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u75 Z2225 75),Z3547⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5695 u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1594,Z7652,Z1594,Z1594⟩,(R Z2451 u79 79),Z3789⟩,⟨⟨Z899,Z5857,Z899,Z899⟩,Z1824,Z2669,(R (R Z4824 u60 60) u124 124)⟩⟩,⟨⟨⟨Z291,Z5167,Z291,Z291⟩,⟨Z1076,Z6937,Z1076,Z1076⟩,Z2064,Z3211⟩,⟨⟨Z481,Z5403,Z481,Z481⟩,⟨(R u28 Z1291 28),Z7339,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2253,Z3642⟩,⟨⟨(R u94 Z692 94),(R (R Z5748 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1689 65),(R Z7774 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2501 u110 110) u128 128),Z3840⟩,⟨⟨Z942,Z6727,Z942,Z942⟩,Z1842,Z2735,Z4891⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26458 ok26458)
