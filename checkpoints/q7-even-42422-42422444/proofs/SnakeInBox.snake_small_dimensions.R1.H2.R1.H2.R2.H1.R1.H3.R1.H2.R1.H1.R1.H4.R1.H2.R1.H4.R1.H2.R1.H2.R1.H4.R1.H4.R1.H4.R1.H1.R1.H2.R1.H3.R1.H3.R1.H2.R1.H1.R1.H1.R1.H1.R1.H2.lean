import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s18376 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116991671687872552) (lf 90117) (lf 90117)) (node (lf 26941055131661) (lf 1103473178103300116) (lf 26941055131661) (lf 26941055131661)) (lf 122060556353738) (lf 3375481)) (node (node (lf 385041) (lf 8855392013067104190508) (lf 385041) (lf 385041)) (node (lf 8120623157) (lf 76972793839628) (lf 8120623157) (lf 8120623157)) (lf 131407143526567) (lf 1080962875676033076)) (node (node (lf 84023517546404981246148614) (lf 9150593966940080570422) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14295867589) (lf 972859989864153110) (lf 14295867589) (lf 14295867589)) (lf 2007269) (lf 1117024658043895920)) (node (node (lf 6375596055) (lf 8855464092651374805076) (lf 6375596055) (lf 6375596055)) (node (lf 1728659) (lf 909823886718713904) (lf 1728659) (lf 1728659)) (lf 3162391) (lf 1026904285038542872))) (node (node (node (lf 1597603) (lf 1035940071326973992) (lf 1597603) (lf 1597603)) (node (lf 3288719399) (lf 5534689829625983565832) (lf 3288719399) (lf 3288719399)) (lf 69825498701911) (lf 117656804573195)) (node (node (lf 3288473609) (lf 819754095341912116) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629418) (lf 720657311219318804) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 61030076604459) (lf 1116994970222805003)) (node (node (lf 2214797335) (lf 8412679170193105797178) (lf 2214797335) (lf 2214797335)) (node (lf 14564237449) (lf 8191327230915257237530) (lf 14564237449) (lf 14564237449)) (lf 17181909236) (lf 1026904284635398168)) (node (node (lf 11208532131) (lf 1144031961552863318) (lf 11208532131) (lf 11208532131)) (node (lf 52232775720983) (lf 8781650082664010203198) (lf 52232775720983) (lf 52232775720983)) (lf 3309873) (lf 9150359765465805717532))) (node (node (node (lf 1105927) (lf 1117010363385823272) (lf 1105927) (lf 1105927)) (node (lf 3288703017) (lf 747672311913824264) (lf 3288703017) (lf 3288703017)) (lf 53332287299617) (lf 819740903148535836)) (node (node (lf 14161191059) (lf 954862084163272756) (lf 14161191059) (lf 14161191059)) (node (lf 8523341883) (lf 693636811356061718) (lf 8523341883) (lf 8523341883)) (lf 69826438324327) (lf 1008923973335646294)) (node (node (lf 119307280490633) (lf 9150539935839179931724) (lf 119307280490633) (lf 119307280490633)) (node (lf 5436448837) (lf 972865486348402720) (lf 5436448837) (lf 5436448837)) (lf 141304358887615) (lf 8412526029114077249560)) (node (node (lf 1026919682161262724) (lf 1080989262411546724) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 66526963769431) (lf 972888577166475338) (lf 66526963769431) (lf 66526963769431)) (lf 3260743) (lf 8412724189696705167388))) (node (node (node (lf 352267) (lf 1117024657037197352) (lf 352267) (lf 352267)) (node (lf 134153036538004) (lf 8191048000041778364428) (lf 134153036538004) (lf 134153036538004)) (lf 15369789635) (lf 123154362794024)) (node (node (lf 99516339658901) (lf 9150611980239078457396) (lf 99516339658901) (lf 99516339658901)) (node (lf 5033730115) (lf 7969786155846221561878) (lf 5033730115) (lf 5033730115)) (lf 62129856716849) (lf 125351439925259)) (node (node (lf 18143888187405) (lf 1117004865827848268) (lf 18143888187405) (lf 18143888187405)) (node (lf 16040714443) (lf 972867686445547556) (lf 16040714443) (lf 16040714443)) (lf 3318163) (lf 8855355973274968883224)) (node (node (lf 3288670245) (lf 1103464381204840456) (lf 3288670245) (lf 3288670245)) (lf 15101272277) (lf 3342687) (lf 810742494416699432)))) (node (node (node (node (lf 548875) (lf 963870381587218472) (lf 548875) (lf 548875)) (node (lf 103915728511147) (lf 134700107169812) (lf 103915728511147) (lf 103915728511147)) (lf 122059885199514) (lf 3187075)) (node (node (lf 1433745) (lf 8855446056262632734764) (lf 1433745) (lf 1433745)) (node (lf 8120623145) (lf 8781623033578455236620) (lf 8120623145) (lf 8120623145)) (lf 15973802150) (lf 1144013269854748683)) (node (node (lf 118209782161559) (lf 8855473083357955145782) (lf 118209782161559) (lf 118209782161559)) (node (lf 14295801989) (lf 6125039693076896153626) (lf 14295801989) (lf 14295801989)) (lf 8121147495) (lf 7526974227183351070744)) (node (node (lf 2214830105) (lf 1080980466318524500) (lf 2214830105) (lf 2214830105)) (node (lf 12544182333624451366932) (lf 1071953475719970864) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3293463) (lf 9150620972045170425880))) (node (node (node (lf 2483101701) (lf 963886874261880872) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 5903633718300100444168) (lf 7449468967) (lf 7449468967)) (lf 123710025162959) (lf 9060565003)) (node (node (lf 9731940489) (lf 837768493851426868) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559963) (lf 792714905257377812) (lf 105016045559963) (lf 105016045559963)) (lf 876621) (lf 1008922873824018516)) (node (node (lf 18143619751945) (lf 1008908578226700346) (lf 18143619751945) (lf 18143619751945)) (node (lf 14497120392) (lf 7453277327278972731424) (lf 14497120392) (lf 14497120392)) (lf 2105589) (lf 1116976278524985368)) (node (node (lf 15235080355) (lf 1026943867457142880) (lf 15235080355) (lf 15235080355)) (node (lf 103367511432038939215151126) (lf 999906875724660804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3359035) (lf 8264961085922410414108))) (node (node (node (lf 581639) (lf 1117015860944044072) (lf 581639) (lf 581639)) (node (lf 132503030849709) (lf 972852293282758664) (lf 132503030849709) (lf 132503030849709)) (lf 1585320401054597152) (lf 963856091224653852)) (node (node (lf 1220629) (lf 8412679166894570913844) (lf 1220629) (lf 1220629)) (node (lf 140200551866551) (lf 6125039690877872898070) (lf 140200551866551) (lf 140200551866551)) (lf 140203907735759) (lf 1080981567373705302)) (node (node (lf 972861642219094152) (lf 8412724216084984234060) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 120960038027404) (lf 8781559994178788212768) (lf 120960038027404) (lf 120960038027404)) (lf 140754603065534) (lf 9150395792063801491480)) (node (node (lf 88859811120685952419553286) (lf 9372026978707803340900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53332287332377) (lf 999917871512141912) (lf 53332287332377) (lf 53332287332377)) (lf 3178833) (lf 9371954881531346681884))) (node (node (node (lf 81000834017446539126980612) (lf 8412526040109193527340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309015) (lf 720652911562194956) (lf 4228309015) (lf 4228309015)) (lf 1035953273856082082) (lf 1116987274648551468)) (node (node (lf 117110136316053) (lf 1080962874132480052) (lf 117110136316053) (lf 117110136316053)) (node (lf 15235326147) (lf 855766399552307222) (lf 15235326147) (lf 15235326147)) (lf 140753663541424) (lf 1144039658134208523)) (node (node (lf 88521223397525) (lf 8265105231896812109908) (lf 88521223397525) (lf 88521223397525)) (node (lf 12396716465226540220432) (lf 999890383050244134) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3211529) (lf 8412670144302153367576)) (node (node (lf 7046832169) (lf 1103503963624030216) (lf 7046832169) (lf 7046832169)) (lf 14564368537) (lf 3490145) (lf 94565113888808)))) (node (node (node (node (lf 1204357) (lf 1080963973643681832) (lf 1204357) (lf 1204357)) (node (lf 103915460059277) (lf 1103500666699710496) (lf 103915460059277) (lf 103915460059277)) (lf 1810589) (lf 3383707)) (node (node (lf 1695919) (lf 9150611975841031946284) (lf 1695919) (lf 1695919)) (node (lf 991285) (lf 6125012668180596998164) (lf 991285) (lf 991285)) (lf 57731273498665) (lf 1035927978913873974)) (node (node (lf 963870386017198214) (lf 1144014369366818870) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 125907840311429) (lf 720660608143589402) (lf 125907840311429) (lf 125907840311429)) (lf 8523800631) (lf 702645111867277336)) (node (node (lf 87046200935750735069642768) (lf 8486529212276024311894) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117112149942421) (lf 96764003221552) (lf 117112149942421) (lf 117112149942421)) (lf 3440925) (lf 819740897712603164))) (node (node (node (lf 10000343173) (lf 116555346772008) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 6125039683181291503624) (lf 16040468655) (lf 16040468655)) (lf 17114587351) (lf 954846692946640920)) (node (node (lf 11879456905) (lf 8412634130898297126964) (lf 11879456905) (lf 11879456905)) (node (lf 103366643761306) (lf 81370840350740) (lf 103366643761306) (lf 103366643761306)) (lf 925741) (lf 1035944471588290644)) (node (node (lf 88520954929301) (lf 8855464078357723643962) (lf 88520954929301) (lf 88520954929301)) (node (lf 12175202411205714526218) (lf 8781442900588476366880) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 2007229) (lf 7822194189957278826520)) (node (node (lf 125905692565667) (lf 1080987063388291168) (lf 125905692565667) (lf 125905692565667)) (node (lf 999917878962176150) (lf 1071967769371164742) (lf 999917878962176150) (lf 999917878962176150)) (lf 3506491) (lf 8855274910680699322396))) (node (node (node (lf 79790579942186610048679940) (lf 1117018059967332392) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131953275027600) (lf 6493929530858903093260) (lf 131953275027600) (lf 131953275027600)) (lf 1013431976714764448) (lf 1035913683047514123)) (node (node (lf 46732801187861) (lf 8486511179185817124916) (lf 46732801187861) (lf 46732801187861)) (node (lf 139650796044462) (lf 720658409120333846) (lf 139650796044462) (lf 139650796044462)) (lf 1080995317645164718) (lf 1035951068658057312)) (node (node (lf 10537361555) (lf 1026932872340865100) (lf 10537361555) (lf 10537361555)) (node (lf 5436465223) (lf 8191327234213792120864) (lf 5436465223) (lf 5436465223)) (lf 17249067257) (lf 8264961083723387158552)) (node (node (lf 1035923583015338118) (lf 9150666050922397696102) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 136903762043093) (lf 3375445) (lf 9150611967044938924060))) (node (node (node (lf 112711552868493) (lf 9150422824656682041388) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642742935) (lf 7453250294686092181516) (lf 105015642742935) (lf 105015642742935)) (lf 134155788370116) (lf 963869285364187188)) (node (node (lf 7822122132367603810436) (lf 9372026952319524274228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55531042086981) (lf 882787997316579350) (lf 55531042086981) (lf 55531042086981)) (lf 974931) (lf 1117019160485757030)) (node (node (lf 8117414155484147122316) (lf 8412724220483030745172) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14430150867) (lf 8781442906086034505770) (lf 14430150867) (lf 14430150867)) (lf 3195149) (lf 9150539907251877609496)) (node (node (lf 102815948431523) (lf 1103473177566429196) (lf 102815948431523) (lf 102815948431523)) (lf 136904298930329) (lf 3539307) (lf 918833285130780712)))) (node (node (node (node (lf 1335431) (lf 1035930175722176552) (lf 1335431) (lf 1335431)) (node (lf 846773498580123788) (lf 1103503968992739416) (lf 846773498580123788) (lf 846773498580123788)) (lf 14832804045) (lf 3539327)) (node (node (lf 2214731789) (lf 9372062976718496792620) (lf 2214731789) (lf 2214731789)) (node (lf 991273) (lf 7010483405318030360596) (lf 991273) (lf 991273)) (lf 66528037642341) (lf 1026922976333217803)) (node (node (lf 13745439023113) (lf 8265096210403906191418) (lf 13745439023113) (lf 13745439023113)) (node (lf 12027664488512300269574) (lf 765696606027989018) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2039929) (lf 918817891967893528)) (node (node (lf 123156108116120) (lf 9150621006130030886998) (lf 123156108116120) (lf 123156108116120)) (node (lf 9002984002601856041108) (lf 909831585313407038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244321) (lf 85769020833820))) (node (node (node (lf 11074117765) (lf 1026938369496236072) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 720650714149552136) (lf 12819226791) (lf 12819226791)) (lf 1843297) (lf 1116976279532273688)) (node (node (lf 1812111379) (lf 9371864822732938641460) (lf 1812111379) (lf 1812111379)) (node (lf 12685058221) (lf 8191327227616722354196) (lf 12685058221) (lf 12685058221)) (lf 1957999) (lf 1080980467862077524)) (node (node (lf 119307817394327) (lf 1080966172667363386) (lf 119307817394327) (lf 119307817394327)) (node (lf 1679437) (lf 882793493264105504) (lf 1679437) (lf 1679437)) (lf 69826438225983) (lf 7527082313574408159256)) (node (node (lf 125905692565637) (lf 9372026976508780085344) (lf 125905692565637) (lf 125905692565637)) (node (lf 1777753) (lf 118754235842630) (lf 1777753) (lf 1777753)) (lf 3547567) (lf 9150503880653881835548))) (node (node (node (lf 10268844169) (lf 1117019159478976552) (lf 10268844169) (lf 10268844169)) (node (lf 1482805) (lf 675616916899020812) (lf 1482805) (lf 1482805)) (lf 1859683) (lf 1080949679992307723)) (node (node (lf 117108257235091) (lf 9371954894725486215220) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259873) (lf 765694407004733462) (lf 4228259873) (lf 4228259873)) (lf 7584211025) (lf 1080987064931844192)) (node (node (lf 1286173) (lf 1035940071595622476) (lf 1286173) (lf 1286173)) (node (lf 7449731147) (lf 747687705076613156) (lf 7449731147) (lf 7449731147)) (lf 17249018081) (lf 8855256894083166552088)) (node (node (lf 3288670247) (lf 1144050653250650218) (lf 3288670247) (lf 3288670247)) (lf 123709622509721) (lf 3539285) (lf 9150620974244193681436))) (node (node (node (lf 774704907479523460) (lf 9150503889449974857772) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282282134) (lf 792710507210866700) (lf 12282282134) (lf 12282282134)) (lf 1892455) (lf 1026919677798285323)) (node (node (lf 1237015) (lf 8855274924974350483510) (lf 1237015) (lf 1237015)) (node (lf 15369543875) (lf 909809595080851478) (lf 15369543875) (lf 15369543875)) (lf 2007251) (lf 131948912394251)) (node (node (lf 4228128799) (lf 9150593983432754987092) (lf 4228128799) (lf 4228128799)) (node (lf 1761491) (lf 855780693203468336) (lf 1761491) (lf 1761491)) (lf 3244303) (lf 8486511163792654336024)) (node (node (lf 102266125508770) (lf 134699570298892) (lf 102266125508770) (lf 102266125508770)) (lf 14832787659) (lf 3424627) (lf 1026919677798285352))))) (node (node (node (node (node (lf 286725) (lf 1144013269854748712) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 1103478675661520916) (lf 24741897609229) (lf 24741897609229)) (lf 122060556353690) (lf 3408249)) (node (node (lf 385055) (lf 9150539918246993887276) (lf 385055) (lf 385055)) (node (lf 450601) (lf 972854491232206860) (lf 450601) (lf 450601)) (lf 15973802210) (lf 1080962874132037643)) (node (node (lf 84023517546408279781031942) (lf 1026920777712959542) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15369609413) (lf 8781623039076013375510) (lf 15369609413) (lf 15369609413)) (lf 2007253) (lf 1144046255808168048)) (node (node (lf 6375858207) (lf 9150611997831264501844) (lf 6375858207) (lf 6375858207)) (node (lf 48933972254741) (lf 96762392526896) (lf 48933972254741) (lf 48933972254741)) (lf 3211543) (lf 8855464059666025971736))) (node (node (node (lf 873787397950718084) (lf 112157300195368) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7449485359) (lf 5682263782215928414216) (lf 7449485359) (lf 7449485359)) (lf 12913153249393488019486) (lf 123154362793995)) (node (node (lf 5435957257) (lf 9150404814656219037748) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629402) (lf 8781370836397368541204) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 13355938164155175485482) (lf 1035940071326973963)) (node (node (lf 48930482233367) (lf 963872581952913466) (lf 48930482233367) (lf 48930482233367)) (node (lf 1769668) (lf 972862188887408666) (lf 1769668) (lf 1769668)) (lf 140754200461528) (lf 1035911484024356888)) (node (node (lf 11476967587) (lf 9150666042126304673878) (lf 11476967587) (lf 11476967587)) (node (lf 48934106488855) (lf 1071961172301643838) (lf 48934106488855) (lf 48934106488855)) (lf 3326257) (lf 8412526031313100505116))) (node (node (node (lf 73735) (lf 1026943867054456872) (lf 73735) (lf 73735)) (node (lf 7583703085) (lf 792708308187611144) (lf 7583703085) (lf 7583703085)) (lf 1585320401457315920) (lf 837755296490422283)) (node (node (lf 10403111059) (lf 8855392017465150701620) (lf 10403111059) (lf 10403111059)) (node (lf 8523341879) (lf 7969687076654419230742) (lf 8523341879) (lf 8523341879)) (lf 140203907735783) (lf 1035945571099918422)) (node (node (lf 720660063086346376) (lf 8412679180088710447180) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 44535388872717) (lf 87967910117408) (lf 44535388872717) (lf 44535388872717)) (lf 141304358756543) (lf 8486313005409049673752)) (node (node (lf 56628540153895) (lf 1117018059967381604) (lf 56628540153895) (lf 56628540153895)) (node (lf 53332287348761) (lf 118754235842640) (lf 53332287348761) (lf 53332287348761)) (lf 3293511) (lf 8486511165991677591580))) (node (node (node (lf 614411) (lf 1144046255204073512) (lf 614411) (lf 614411)) (node (lf 134152566636692) (lf 693631315408535564) (lf 134152566636692) (lf 134152566636692)) (lf 15369789603) (lf 126450682626059)) (node (node (lf 117108525703317) (lf 9371972909123995729972) (lf 117108525703317) (lf 117108525703317)) (node (lf 5033746499) (lf 792716004769005590) (lf 5033746499) (lf 5033746499)) (lf 62129454063665) (lf 1080989263955099748)) (node (node (lf 1279039888305635348) (lf 1144026463994724428) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 16040845519) (lf 792724800862027814) (lf 16040845519) (lf 16040845519)) (lf 3350935) (lf 9150503878454858579992)) (node (node (lf 2751766537) (lf 1103473177297993736) (lf 2751766537) (lf 2751766537)) (lf 136904298930389) (lf 3375457) (lf 819749693805658152)))) (node (node (node (node (lf 548883) (lf 1008906378532012072) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 1103503964429336596) (lf 97318390292621) (lf 97318390292621)) (lf 1843421) (lf 3219847)) (node (node (lf 1695889) (lf 9150593961442522431532) (lf 1695889) (lf 1695889)) (node (lf 8120623129) (lf 5903633724897170210836) (lf 8120623129) (lf 8120623129)) (lf 130857387704486) (lf 954863185621057590)) (node (node (lf 118209782145171) (lf 9150620988537844842550) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369543813) (lf 6493974574551758274586) (lf 15369543813) (lf 15369543813)) (lf 8121147479) (lf 7895909108658213191704)) (node (node (lf 53328528777241) (lf 1117009263874359380) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531270608053633044) (lf 909823887121399856) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326231) (lf 1080947480969691160))) (node (node (node (lf 4630618117) (lf 1008922871206674472) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 7969669054559328321544) (lf 11879702699) (lf 11879702699)) (lf 140202833862871) (lf 702645113813434392)) (node (node (lf 10805715085) (lf 8855274923874838855732) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 855765300040679444) (lf 105015911211163) (lf 105015911211163)) (lf 876589) (lf 1008922871206674443)) (node (node (lf 2214797333) (lf 8855446063959214129210) (lf 2214797333) (lf 2214797333)) (node (lf 1769608) (lf 792721500716531744) (lf 1769608) (lf 1769608)) (lf 2105565) (lf 1143997876691861528)) (node (node (lf 15235113123) (lf 8855464099248444571744) (lf 15235113123) (lf 15235113123)) (node (lf 119311441748119) (lf 8191327254005001420868) (lf 119311441748119) (lf 119311441748119)) (lf 3391803) (lf 8264979100320919928860))) (node (node (node (lf 1122439) (lf 1035953265466703912) (lf 1122439) (lf 1122439)) (node (lf 132503030833297) (lf 6124985642184786214924) (lf 132503030833297) (lf 132503030833297)) (lf 123710025212121) (lf 1008892084880637959)) (node (node (lf 29139004497941) (lf 963869283418030132) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200551866543) (lf 6493974572352735019030) (lf 140200551866543) (lf 140200551866543)) (lf 140203907735727) (lf 1117010364392734806)) (node (node (lf 972865490711134344) (lf 1008918473831350348) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 990904631520952460) (lf 972865486348484640) (lf 990904631520952460) (lf 990904631520952460)) (lf 140754602934462) (lf 9371756720948718764056)) (node (node (lf 127005875298467) (lf 9372063007504822370404) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526426865689) (lf 1071975465952804952) (lf 66526426865689) (lf 66526426865689)) (lf 3244369) (lf 8486529180390187106332))) (node (node (node (lf 81000834017453136196747268) (lf 810742498040643628) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3691307031) (lf 7969714092754625363980) (lf 3691307031) (lf 3691307031)) (lf 1876069) (lf 819754097288069172)) (node (node (lf 99516339626117) (lf 1116991671688314932) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161633475) (lf 8781505945485701529622) (lf 14161633475) (lf 14161633475)) (lf 16175186096) (lf 126450951569419)) (node (node (lf 88521223348365) (lf 963886875604074580) (lf 88521223348365) (lf 88521223348365)) (node (lf 12396716473473078771728) (lf 8191327237512327004198) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227913) (lf 8486457120597125791768)) (node (node (lf 7046766601) (lf 1103463281961631756) (lf 7046766601) (lf 7046766601)) (lf 136903762026649) (lf 3514795) (lf 1080958476085461032)))) (node (node (node (node (lf 1335429) (lf 1116992771199516712) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 1103503965234642976) (lf 97318390243469) (lf 97318390243469)) (lf 15101305045) (lf 3408255)) (node (node (lf 113261375783046) (lf 1080958476085968940) (lf 113261375783046) (lf 113261375783046)) (node (lf 8120606761) (lf 7969687075554907602964) (lf 8120606761) (lf 8120606761)) (lf 66528037642343) (lf 1116992772206690358)) (node (node (lf 963870385950048390) (lf 9150666024534118629430) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377182341) (lf 7969714100451206758426) (lf 125908377182341) (lf 125908377182341)) (lf 7986798679) (lf 774702701744554008)) (node (node (lf 123705863938193) (lf 1026938369899003990) (lf 123705863938193) (lf 123705863938193)) (node (lf 121510599237781) (lf 1071953475720052784) (lf 121510599237781) (lf 121510599237781)) (lf 3473693) (lf 1008892084880736284))) (node (node (node (lf 11074084997) (lf 1080980466318344232) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 7010483398720960593928) (lf 11745452199) (lf 11745452199)) (lf 17114587343) (lf 963853892201398296)) (node (node (lf 11879587985) (lf 918833287144243252) (lf 11879587985) (lf 11879587985)) (node (lf 12685107381) (lf 972858889278717972) (lf 12685107381) (lf 12685107381)) (lf 827469) (lf 1035944469373550603)) (node (node (lf 84122774184073) (lf 9150611983537613340730) (lf 84122774184073) (lf 84122774184073)) (node (lf 13893214411) (lf 855771897110446112) (lf 13893214411) (lf 13893214411)) (lf 1810621) (lf 7895981166252251250712)) (node (node (lf 125906229436579) (lf 1117015860944126048) (lf 125906229436579) (lf 125906229436579)) (node (lf 118761685926038) (lf 122052099571782) (lf 118761685926038) (lf 118761685926038)) (lf 3522875) (lf 8412634117704157593628))) (node (node (node (lf 9739988966106397196292) (lf 1144039658134208552) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131953275011216) (lf 7231799293808627335180) (lf 131953275011216) (lf 131953275011216)) (lf 1153045214564941984) (lf 85770967531548)) (node (node (lf 46732801122309) (lf 1008905279691817012) (lf 46732801122309) (lf 46732801122309)) (node (lf 139650796011694) (lf 8191075027137100775446) (lf 139650796011694) (lf 139650796011694)) (lf 1144046262788145326) (lf 1035951066443415563)) (node (node (lf 12550643867) (lf 8855464088253328293964) (lf 12550643867) (lf 12550643867)) (node (lf 6376005711) (lf 972865487422292000) (lf 6376005711) (lf 6376005711)) (lf 17249067249) (lf 8412535036313332006936)) (node (node (lf 1035927981061849222) (lf 9372063008604333998182) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 119311441764505) (lf 3391829) (lf 9371972895929856196636))) (node (node (node (lf 95118293049477) (lf 8412634126500250615852) (lf 95118293049477) (lf 95118293049477)) (node (lf 104465886920854) (lf 765688909446594572) (lf 104465886920854) (lf 104465886920854)) (lf 134155788370084) (lf 1008905281637974068)) (node (node (lf 7822230218758660702340) (lf 9372062981116543303732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11953940561512599404548) (lf 82468741365782) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 679987) (lf 1117019159478976523)) (node (node (lf 8117414157133615890572) (lf 8486511196778003169364) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1745107) (lf 93465468256298) (lf 1745107) (lf 1745107)) (lf 3244301) (lf 8265105198911463276568)) (node (node (lf 837765199746654370) (lf 1103478675124649996) (lf 837765199746654370) (lf 837765199746654370)) (lf 16711884953) (lf 3285391) (lf 954862082686615592)))) (node (node (node (node (lf 1597575) (lf 1116994970222805032) (lf 1597575) (lf 1597575)) (node (lf 846771849111306380) (lf 5460866824533992112136) (lf 846771849111306380) (lf 846771849111306380)) (lf 14832803997) (lf 85770966892555)) (node (node (lf 3288473613) (lf 7527091336166825705524) (lf 3288473613) (lf 3288473613)) (node (lf 991257) (lf 720657309608706068) (lf 991257) (lf 991257)) (lf 62129454227497) (lf 1035930175722176523)) (node (node (lf 1677910037) (lf 8412670162993851039802) (lf 1677910037) (lf 1677910037)) (node (lf 12027736546106338197510) (lf 792718202181648410) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8121032793) (lf 954846689523728408)) (node (node (lf 123156108116112) (lf 9371981935014948159574) (lf 123156108116112) (lf 123156108116112)) (node (lf 9003002017000365523092) (lf 104460584615998) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407) (lf 1116978477548240924))) (node (node (node (lf 11074183301) (lf 1035945568885194792) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 6125057697579801018376) (lf 16040452263) (lf 16040452263)) (lf 53332690018385) (lf 1143997877296545816)) (node (node (lf 1812127763) (lf 7896161325630509187124) (lf 1812127763) (lf 1812127763)) (node (lf 12685058205) (lf 972858890352525332) (lf 12685058205) (lf 12685058205)) (lf 62129856929895) (lf 1080980466318344203)) (node (node (lf 119307280507017) (lf 1116994970223198266) (lf 119307280507017) (lf 119307280507017)) (node (lf 44535388921925) (lf 7969876233336327274528) (lf 44535388921925) (lf 44535388921925)) (lf 1720444884563640414) (lf 7822230218754297856024)) (node (node (lf 125906229436549) (lf 8855473108646722584676) (lf 125906229436549) (lf 125906229436549)) (node (lf 53332287348821) (lf 122052770775110) (lf 53332287348821) (lf 53332287348821)) (lf 3195205) (lf 8412670146501176623132))) (node (node (node (lf 684626317392527492) (lf 1144040757645852712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1387137825643986964) (lf 6125012663782550487052) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6913040483) (lf 1116978478555529244)) (node (node (lf 99516339626131) (lf 8486529193584326639668) (lf 99516339626131) (lf 99516339626131)) (node (lf 401441) (lf 7231916392896497319958) (lf 401441) (lf 401441)) (lf 7584210993) (lf 1117015861950873696)) (node (node (lf 18143888236565) (lf 8855473095452583051340) (lf 18143888236565) (lf 18143888236565)) (node (lf 6375989319) (lf 765702103586127908) (lf 6375989319) (lf 6375989319)) (lf 17248952545) (lf 9150404799263056248856)) (node (node (lf 2751782921) (lf 9372063014101892137072) (lf 2751782921) (lf 2751782921)) (lf 16711885015) (lf 3359063) (lf 1080949679992946716))) (node (node (node (lf 918820095555379332) (lf 7896161321232462676012) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 104465886920854) (lf 8781442889593360089100) (lf 104465886920854) (lf 104465886920854)) (lf 61029942616135) (lf 1035926877187244043)) (node (node (lf 47832447000599) (lf 9150503894947532996662) (lf 47832447000599) (lf 47832447000599)) (node (lf 117111747289283) (lf 82470352060438) (lf 117111747289283) (lf 117111747289283)) (lf 1859795) (lf 136348502524010)) (node (node (lf 2080595991) (lf 9371954912317672259668) (lf 2080595991) (lf 2080595991)) (node (lf 14430134467) (lf 8781505959779352690736) (lf 14430134467) (lf 14430134467)) (lf 3260687) (lf 1008889886529028120)) (node (node (lf 102266259726498) (lf 1103503963892465676) (lf 102266259726498) (lf 102266259726498)) (lf 14832722075) (lf 3506547) (lf 1035926877187244072))))) (node (node (node (node (node (lf 548869) (lf 918834384642424872) (lf 548869) (lf 548869)) (node (lf 26941055082509) (lf 1103486372243030036) (lf 26941055082509) (lf 26941055082509)) (lf 122060556288154) (lf 3449251)) (node (node (lf 81605370723245044590002182) (lf 9150548925446248644652) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 450585) (lf 76972793921548) (lf 450585) (lf 450585)) (lf 130857387704486) (lf 1116991672695062580)) (node (node (lf 100615582834835) (lf 8855464076158700388406) (lf 100615582834835) (lf 100615582834835)) (node (lf 13758931077) (lf 999881587628425238) (lf 13758931077) (lf 13758931077)) (lf 2007221) (lf 1144050653854679160)) (node (node (lf 1318945) (lf 1035944469642133588) (lf 1318945) (lf 1318945)) (node (lf 1531272257522516036) (lf 972874282441424944) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227927) (lf 9150611964845915668504))) (node (node (node (lf 872488965) (lf 1080976068271767592) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 5903624711100845686792) (lf 4228243499) (lf 4228243499)) (lf 15101321431) (lf 125353386082315)) (node (node (lf 5436088337) (lf 8264979113515059462196) (lf 5436088337) (lf 5436088337)) (node (lf 1414164371814563866) (lf 765693307493105684) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 925803) (lf 963886877550231636)) (node (node (lf 1677910025) (lf 8412724206189379584058) (lf 1677910025) (lf 1677910025)) (node (lf 14497120392) (lf 7231916398394055458848) (lf 14497120392) (lf 14497120392)) (lf 16712106200) (lf 83569997578264)) (node (node (lf 15235063971) (lf 9372062999808240975958) (lf 15235063971) (lf 15235063971)) (node (lf 52232641372183) (lf 107759119417412) (lf 52232641372183) (lf 52232641372183)) (lf 3424565) (lf 810733701947621404))) (node (node (node (lf 188423) (lf 1035951066443415592) (lf 188423) (lf 188423)) (node (lf 7583703081) (lf 999873890375745544) (lf 7583703081) (lf 7583703081)) (lf 1585320401457315872) (lf 954848891969896476)) (node (node (lf 14161207443) (lf 9150539922645040398388) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 693636812966674454) (lf 69823216705591) (lf 69823216705591)) (lf 132507192058063) (lf 1035945568885194763)) (node (node (lf 7969714099905612644488) (lf 963882477557563468) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 112713566560397) (lf 1071944679626948640) (lf 112713566560397) (lf 112713566560397)) (lf 140203773386943) (lf 810731502924365848)) (node (node (lf 88858040197222780681601030) (lf 1144039658134257764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526426882073) (lf 122052770775120) (lf 66526426882073) (lf 66526426882073)) (lf 3342663) (lf 1008892085552283676))) (node (node (node (lf 1155085) (lf 1144050653250650152) (lf 1155085) (lf 1155085)) (node (lf 1098981675319459988) (lf 6125039685380314759180) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 15504007363) (lf 136348502523944)) (node (node (lf 99516071190661) (lf 1035926877456089140) (lf 99516071190661) (lf 99516071190661)) (node (lf 13624713411) (lf 8781442895090918227990) (lf 13624713411) (lf 13624713411)) (lf 141303419363505) (lf 1080989262411497483)) (node (node (lf 1279039888305635340) (lf 9150666036628746534988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 130856783569098) (lf 8191210143922015158310) (lf 130856783569098) (lf 130856783569098)) (lf 3514795) (lf 7896161310237346398232)) (node (node (lf 7046766629) (lf 1103486371437723656) (lf 7046766629) (lf 7046766629)) (lf 123709622493337) (lf 3408225) (lf 954857684640038952)))) (node (node (node (node (lf 548899) (lf 1026920777309929512) (lf 548899) (lf 548899)) (node (lf 103915460059301) (lf 1103512760522489876) (lf 103915460059301) (lf 103915460059301)) (lf 1810645) (lf 3416479)) (node (node (lf 1433735) (lf 1026915280154820652) (lf 1433735) (lf 1433735)) (node (lf 434217) (lf 7969669061156398088212) (lf 434217) (lf 434217)) (lf 62129454243941) (lf 963870384875814966)) (node (node (lf 819738705199775878) (lf 1080963973644107830) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 125908377247941) (lf 7231844337501482516506) (lf 125908377247941) (lf 125908377247941)) (lf 8523800679) (lf 8412417942723020161048)) (node (node (lf 6509830173) (lf 1144030862041235540) (lf 6509830173) (lf 6509830173)) (node (lf 1531272257522401300) (lf 909823888732012592) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3375389) (lf 1116976278525526040))) (node (node (node (lf 4630683653) (lf 1026937269984591912) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 8191029983444245594120) (lf 11879702695) (lf 11879702695)) (lf 140202833862863) (lf 810731504870522904)) (node (node (lf 11879456909) (lf 7822338320538517733428) (lf 11879456909) (lf 11879456909)) (node (lf 104466222637226) (lf 8781505944386189901844) (lf 104466222637226) (lf 104466222637226)) (lf 925797) (lf 1026937272333533268)) (node (node (lf 1677893641) (lf 9371954898024021098554) (lf 1677893641) (lf 1677893641)) (node (lf 14497120392) (lf 7969786161343779700768) (lf 14497120392) (lf 14497120392)) (lf 2105533) (lf 6641602569237720039448)) (node (node (lf 1017906985415508131) (lf 9150612004428334268512) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 122610110881943) (lf 111056043720774) (lf 122610110881943) (lf 122610110881943)) (lf 3440955) (lf 8412553052910864777244))) (node (node (node (lf 1237127) (lf 125351439925288) (lf 1237127) (lf 1237127)) (node (lf 97318457409680) (lf 7969660049559096819724) (lf 97318457409680) (lf 97318457409680)) (lf 141302345490649) (lf 1026906486007955484)) (node (node (lf 46731190542357) (lf 9150548929844295155764) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200551833775) (lf 7010483406417541988374) (lf 140200551833775) (lf 140200551833775)) (lf 1144046262788341966) (lf 1144031962157006934)) (node (node (lf 972865490711117960) (lf 9150593979034708475980) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 120960037978252) (lf 87967910199328) (lf 120960037978252) (lf 120960037978252)) (lf 1153061708313116862) (lf 7822239225953552613400)) (node (node (lf 127005875364007) (lf 1080990361923174502) (lf 127005875364007) (lf 127005875364007)) (lf 66526963769369) (lf 3293521) (lf 1026906484061798428))) (node (node (node (lf 95117487743109) (lf 9150395803058917769260) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638307581975) (lf 720652913172807692) (lf 34638307581975) (lf 34638307581975)) (lf 6778560549) (lf 837768490630152203)) (node (node (lf 117110136283269) (lf 1144013269855191092) (lf 117110136283269) (lf 117110136283269)) (node (lf 15235375299) (lf 7453367393773962166294) (lf 15235375299) (lf 15235375299)) (lf 140753663541424) (lf 1080990363466727526)) (node (node (lf 121506572181645) (lf 8855401042256591503444) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728595) (lf 972868785957175334) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 954846691000483864)) (node (node (lf 1400875) (lf 1103464381473275916) (lf 1400875) (lf 1400875)) (lf 16711950553) (lf 3539297) (lf 1116987273641295912)))) (node (node (node (node (lf 1597573) (lf 1144014369366392872) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 134701315129382) (lf 103915460010125) (lf 103915460010125)) (lf 15101305037) (lf 3441023)) (node (node (lf 1187857) (lf 1116987273641803820) (lf 1187857) (lf 1187857)) (node (lf 8120606745) (lf 693635713455046676) (lf 8120606745) (lf 8120606745)) (lf 62129454243881) (lf 1144014369970962486)) (node (node (lf 1253401) (lf 9372026953419035902006) (lf 1253401) (lf 1253401)) (node (lf 8412670172895966150788) (lf 720660609754202138) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7986798647) (lf 810731499300388888)) (node (node (lf 123705863905425) (lf 8855464093750886432854) (lf 123705863905425) (lf 123705863905425)) (node (lf 9003002018649834406084) (lf 972874283515314224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3490077) (lf 1026906483658653724))) (node (node (node (lf 13221568645) (lf 1117009263874179112) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 720650711867850760) (lf 12819226795) (lf 12819226795)) (lf 140202699579599) (lf 1008889888475185176)) (node (node (lf 1204243) (lf 8855355988668131672116) (lf 1204243) (lf 1204243)) (node (lf 12685107373) (lf 999880487445594132) (lf 12685107373) (lf 12685107373)) (lf 827437) (lf 116557293109332)) (node (node (lf 119307280507029) (lf 1035930175990972474) (lf 119307280507029) (lf 119307280507029)) (node (lf 13758980291) (lf 8781505950983259668512) (lf 13758980291) (lf 13758980291)) (lf 140753864720572) (lf 9150359763266782461976)) (node (node (lf 99517413499013) (lf 1144037459111002208) (lf 99517413499013) (lf 99517413499013)) (node (lf 122060287959190) (lf 6979977286) (lf 122060287959190) (lf 122060287959190)) (lf 3350935) (lf 918820093004709916))) (node (node (node (lf 9740061023700435124228) (lf 126450951569448) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3959857203) (lf 7453160222693544607756) (lf 3959857203) (lf 3959857203)) (lf 1153045214564909216) (lf 85769020735499)) (node (node (lf 83417800140907063963435012) (lf 8855446060660679245876) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 516145) (lf 720658410730946582) (lf 516145) (lf 516145)) (lf 1144045712428351662) (lf 123154362876000)) (node (node (lf 12550627475) (lf 9150611993433217990732) (lf 12550627475) (lf 12550627475)) (node (lf 7449747535) (lf 8781623044573571514400) (lf 7449747535) (lf 7449747535)) (lf 17249067233) (lf 8486322012608304431128)) (node (node (lf 2751782949) (lf 1117024657037197418) (lf 2751782949) (lf 2751782949)) (lf 15101272279) (lf 3424597) (lf 1035913683316555804))) (node (node (node (lf 112711552835717) (lf 918828889097732140) (lf 112711552835717) (lf 112711552835717)) (node (lf 12752183462) (lf 792710505600253964) (lf 12752183462) (lf 12752183462)) (lf 1099004218327990436) (lf 1008905279020367883)) (node (node (lf 7822230220957683957892) (lf 8412553067204515938358) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13758931139) (lf 972859988790263830) (lf 13758931139) (lf 13758931139)) (lf 1666396739890462770) (lf 1144040757645852683)) (node (node (lf 2214846491) (lf 1008922871877861460) (lf 2214846491) (lf 2214846491)) (node (lf 14295916739) (lf 909820590197129258) (lf 14295916739) (lf 14295916739)) (lf 3326221) (lf 8855401009271242670104)) (node (node (lf 95669055742114) (lf 1103486371706159116) (lf 95669055742114) (lf 95669055742114)) (lf 9150593986187843240088) (lf 3482023) (lf 963869282075574312)))) (node (node (node (node (lf 1335443) (lf 954875276826345512) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 5682227753418909384712) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832738461) (lf 98965106622475)) (node (node (lf 5435957261) (lf 8264961099116549947444) (lf 5435957261) (lf 5435957261)) (node (lf 8120508441) (lf 7969714097152671875092) (lf 8120508441) (lf 8120508441)) (lf 66527500738601) (lf 102261695397899)) (node (node (lf 48929945346069) (lf 954865382698156090) (lf 48929945346069) (lf 48929945346069)) (node (lf 12027736550504384708614) (lf 84669375234074) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1693419988264484952) (lf 963853888912687128)) (node (node (lf 123156108083344) (lf 1080981565830152278) (lf 123156108083344) (lf 123156108083344)) (node (lf 9003002018649834291348) (lf 1071961172301447230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3309863) (lf 8412490002516081475612))) (node (node (node (lf 13221666949) (lf 117654858416168) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 738665112659066888) (lf 16040583343) (lf 16040583343)) (lf 53332690018337) (lf 810733703893778460)) (node (node (lf 10134659219) (lf 8265096207105371308084) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 8781650059574266019860) (lf 12684992669) (lf 12684992669)) (lf 69826572574827) (lf 1117009264881107028)) (node (node (lf 88520954912905) (lf 8412670172889455689804) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535388921869) (lf 8191237162221244547104) (lf 44535388921869) (lf 44535388921869)) (lf 1720444884563640382) (lf 7896017195049270280216)) (node (node (lf 810742502000967812) (lf 9150621013826612281444) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 66526426882133) (lf 130849266532422) (lf 66526426882133) (lf 66526426882133)) (lf 3162439) (lf 954848890023739420))) (node (node (node (lf 106507) (lf 131948912394280) (lf 106507) (lf 106507)) (node (lf 103915996881045) (lf 693631313126834188) (lf 103915996881045) (lf 103915996881045)) (lf 7181492323) (lf 1116978477548142603)) (node (node (lf 117110136283283) (lf 1026919678201331764) (lf 117110136283283) (lf 117110136283283)) (node (lf 175926021586976) (lf 792716002487304214) (lf 175926021586976) (lf 175926021586976)) (lf 62129856913489) (lf 1035953265466703883)) (node (node (lf 18143888236557) (lf 9150621000632472748108) (lf 18143888236557) (lf 18143888236557)) (node (lf 7449731143) (lf 792723701350400036) (lf 7449731143) (lf 7449731143)) (lf 1157564758855909600) (lf 9371765728147973521432)) (node (node (lf 7046766631) (lf 1103458883646619656) (lf 7046766631) (lf 7046766631)) (lf 14564384921) (lf 3424599) (lf 1116978477548781596))) (node (node (node (lf 918828892453707908) (lf 8412670155297269645356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 450613) (lf 909804095509413900) (lf 450613) (lf 450613)) (lf 57731273252903) (lf 98965107064884)) (node (node (lf 84022336846697872777953286) (lf 8265096208204882935862) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 125907840311491) (lf 1071939182068891670) (lf 125907840311491) (lf 125907840311491)) (lf 16376414418) (lf 139647037456490)) (node (node (lf 6375596059) (lf 8486529211176512684116) (lf 6375596059) (lf 6375596059)) (node (lf 14430134419) (lf 882802288686039088) (lf 14430134419) (lf 14430134419)) (lf 3326223) (lf 9150593950447406153752)) (node (node (lf 1417261) (lf 1103464382010146836) (lf 1417261) (lf 1417261)) (lf 14967005339) (lf 3539315) (lf 98963160465448))))) (node (node (node (node (node (lf 155659) (lf 954863182198259752) (lf 155659) (lf 155659)) (node (lf 97318390292645) (lf 134700107087892) (lf 97318390292645) (lf 97318390292645)) (lf 120960373571738) (lf 3506553)) (node (node (lf 1187975) (lf 8412724198492798189612) (lf 1187975) (lf 1187975)) (node (lf 991287) (lf 8191327223218675843084) (lf 991287) (lf 991287)) (lf 15503999142) (lf 1144013270459334708)) (node (node (lf 118207768879251) (lf 9150611981338590085174) (lf 118207768879251) (lf 118207768879251)) (node (lf 15369674949) (lf 1071939182069088278) (lf 15369674949) (lf 15369674949)) (lf 8523817079) (lf 702645107438092312)) (node (node (lf 2214846493) (lf 8855473099850629562452) (lf 2214846493) (lf 2214846493)) (node (lf 1531272257522515988) (lf 96764003139632) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277079) (lf 8855473066865280729112))) (node (node (node (lf 1409359877) (lf 1117004865827602472) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 7969660047360073564168) (lf 4228243495) (lf 4228243495)) (lf 17114603743) (lf 126452897726475)) (node (node (lf 5436219409) (lf 8412553066105004310580) (lf 5436219409) (lf 5436219409)) (node (lf 1414162721943142426) (lf 7010555462912068419604) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 876645) (lf 1008922871206674439)) (node (node (lf 5972893719) (lf 8486511182484352008250) (lf 5972893719) (lf 5972893719)) (node (lf 1605768) (lf 792721500045443104) (lf 1605768) (lf 1605768)) (lf 140754200461528) (lf 1080947480969150488)) (node (node (lf 11476983971) (lf 8486529217773582450784) (lf 11476983971) (lf 11476983971)) (node (lf 103367511432038939215151174) (lf 8781560013969997512772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227961) (lf 9150395794262824747036))) (node (node (node (lf 319495) (lf 1080987063388209192) (lf 319495) (lf 319495)) (node (lf 91882494582086001678942224) (lf 8191327221019652587528) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12986944728738332016672) (lf 954848888546885643)) (node (node (lf 14161240211) (lf 8265105214304626065460) (lf 14161240211) (lf 14161240211)) (node (lf 105015911309487) (lf 8781343815899115896854) (lf 105015911309487) (lf 105015911309487)) (lf 132507192058031) (lf 117656804737110)) (node (node (lf 972865490711134356) (lf 9150548943038434689100) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 120960038027460) (lf 909815091028377632) (lf 120960038027460) (lf 120960038027460)) (lf 140754603065566) (lf 8855247886883911794712)) (node (node (lf 88859811084653856798556166) (lf 9150666049822886068324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66526963769429) (lf 130849266532432) (lf 66526963769429) (lf 66526963769429)) (lf 3342667) (lf 8855446047466539712540))) (node (node (node (lf 80999653353768227677749252) (lf 7527082324569524437036) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 6493974566855176880140) (lf 1499191) (lf 1499191)) (lf 15504007331) (lf 1035922479140667403)) (node (node (lf 117108257235077) (lf 8855473082258443518004) (lf 117108257235077) (lf 117108257235077)) (node (lf 14161584323) (lf 8191210135125922136086) (lf 14161584323) (lf 14161584323)) (lf 17181843694) (lf 1117018060974129252)) (node (node (lf 1279038238836817932) (lf 9372062994310682837068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12396644407632502292496) (lf 8781505954281794551846) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3178761) (lf 8265096191712208519192)) (node (node (lf 3288670217) (lf 134699301781512) (lf 3288670217) (lf 3288670217)) (lf 16711885013) (lf 3440993) (lf 1026915279751708712)))) (node (node (node (node (lf 1106053) (lf 100062672109608) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 134700241387542) (lf 95119232770189) (lf 95119232770189)) (lf 1810637) (lf 3359103)) (node (node (lf 1695879) (lf 8855464070661142249516) (lf 1695879) (lf 1695879)) (node (lf 434201) (lf 8191029990041315360788) (lf 434201) (lf 434201)) (lf 66527500755045) (lf 1008906381149601846)) (node (node (lf 963853893275631750) (lf 1116992771199942710) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 117111747289221) (lf 7453205266386399789082) (lf 117111747289221) (lf 117111747289221)) (lf 8523800663) (lf 8486204919017992585240)) (node (node (lf 6509830169) (lf 9150593984532266614870) (lf 6509830169) (lf 6509830169)) (node (lf 119311307530389) (lf 8781560002974881234992) (lf 119311307530389) (lf 119311307530389)) (lf 3391773) (lf 810733698323644444))) (node (node (node (lf 9463472261) (lf 1035944469373550632) (lf 9463472261) (lf 9463472261)) (node (lf 12819243183) (lf 5903651732698609958920) (lf 12819243183) (lf 12819243183)) (lf 14967038159) (lf 819738704125280280)) (node (node (lf 10805715081) (lf 7896125296833490157620) (lf 10805715081) (lf 10805715081)) (node (lf 104466222637210) (lf 999880487445512212) (lf 104466222637210) (lf 104466222637210)) (lf 925773) (lf 1026937269984591883)) (node (node (lf 2214797321) (lf 1026922976736215098) (lf 2214797321) (lf 2214797321)) (node (lf 1663051) (lf 792721502327144480) (lf 1663051) (lf 1663051)) (lf 2007261) (lf 7527046284777389129752)) (node (node (lf 99517413499043) (lf 1035951066711900256) (lf 99517413499043) (lf 99517413499043)) (node (lf 122060287959250) (lf 111057654333510) (lf 122060287959250) (lf 122060287959250)) (lf 3473723) (lf 837755299711893532))) (node (node (node (lf 1368199) (lf 1080989262411497512) (lf 1368199) (lf 1368199)) (node (lf 131953275027628) (lf 5682272791614206427148) (lf 131953275027628) (lf 131953275027628)) (lf 1153045214564942040) (lf 1026906483658555403)) (node (node (lf 46732801155093) (lf 8412724202890844700724) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015844192430) (lf 720658408449245206) (lf 105015844192430) (lf 105015844192430)) (lf 1144046262788341934) (lf 1026943869403299936)) (node (node (lf 1269787) (lf 8486529206778466173004) (lf 1269787) (lf 1269787)) (node (lf 5436465227) (lf 1071944679627030560) (lf 5436465227) (lf 5436465227)) (lf 140203706269886) (lf 7896026202248525037592)) (node (node (lf 819750800901554310) (lf 1117019159479009382) (lf 819750800901554310) (lf 819750800901554310)) (lf 14564384981) (lf 3342673) (lf 8855464061865049227292))) (node (node (node (lf 112709673787525) (lf 9150404810258172526636) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633159703) (lf 738667311682322444) (lf 65424633159703) (lf 65424633159703)) (lf 125909316706469) (lf 954862086109429812)) (node (node (lf 6641530511650192507012) (lf 9150666023434607001652) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1613893) (lf 882787995705966614) (lf 1613893) (lf 1613893)) (lf 17181843632) (lf 1080990361923141643)) (node (node (lf 8117414157133615939724) (lf 9150548947436481200212) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5839167571) (lf 792726999885283370) (lf 5839167571) (lf 5839167571)) (lf 3178765) (lf 8855392002071987912728)) (node (node (lf 102816082665643) (lf 1103469879031496716) (lf 102816082665643) (lf 102816082665643)) (lf 15101272217) (lf 3457387) (lf 819754091852234792)))) (node (node (node (node (lf 1204359) (lf 1026922976333217832) (lf 1204359) (lf 1204359)) (node (lf 846773498580123812) (lf 134702925742142) (lf 846773498580123812) (lf 846773498580123812)) (lf 15101304989) (lf 3506559)) (node (node (lf 1140957193) (lf 9150666019036560490540) (lf 1140957193) (lf 1140957193)) (node (lf 335897) (lf 6125039689778361270292) (lf 335897) (lf 335897)) (lf 66527500754985) (lf 954865381221548043)) (node (node (lf 18143619768341) (lf 9372062982216054931510) (lf 18143619768341) (lf 18143619768341)) (node (lf 56630687883331) (lf 8781370839695903424538) (lf 56630687883331) (lf 56630687883331)) (lf 7986667575) (lf 819738698689347608)) (node (node (lf 88521156264080) (lf 9150611998930776129622) (lf 88521156264080) (lf 88521156264080)) (node (lf 9003002018649834406036) (lf 104460584534078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3522845) (lf 1035913683047612444))) (node (node (node (lf 10000375941) (lf 1008923970718318632) (lf 10000375941) (lf 10000375941)) (node (lf 16040452267) (lf 8191075019440519381000) (lf 16040452267) (lf 16040452267)) (lf 1144037465621446862) (lf 1035911484024225803)) (node (node (lf 1543675923) (lf 9150503893848021368884) (lf 1543675923) (lf 1543675923)) (node (lf 12685107357) (lf 81370840432660) (lf 12685107357) (lf 12685107357)) (lf 630829) (lf 116555346771979)) (node (node (lf 88520954929289) (lf 8855473085556978401338) (lf 88520954929289) (lf 88520954929289)) (node (lf 113263389532354) (lf 882793492593016864) (lf 113263389532354) (lf 113263389532354)) (lf 2089087) (lf 6715425574329711493144)) (node (node (lf 125906229502117) (lf 9150666047623862812768) (lf 125906229502117) (lf 125906229502117)) (node (lf 122060220809366) (lf 999917870841004102) (lf 122060220809366) (lf 122060220809366)) (lf 3522881) (lf 8855355975473992138780))) (node (node (node (lf 9731907717) (lf 1080990361923141672) (lf 9731907717) (lf 9731907717)) (node (lf 3959873587) (lf 675616915288408076) (lf 3959873587) (lf 3959873587)) (lf 1153045214430691488) (lf 1080949681536499740)) (node (node (lf 99516071190675) (lf 9150593965840568942644) (lf 99516071190675) (lf 99516071190675)) (node (lf 516129) (lf 8781370837496880168982) (lf 516129) (lf 516129)) (lf 7584211049) (lf 123152416636939)) (node (node (lf 102265051635858) (lf 9371972922318135263308) (lf 102265051635858) (lf 102265051635858)) (node (lf 5302214727) (lf 1071944679627227168) (lf 5302214727) (lf 5302214727)) (lf 17249018097) (lf 819738702179123224)) (node (node (lf 22542605918217) (lf 1144046255204073578) (lf 22542605918217) (lf 22542605918217)) (lf 136904298930391) (lf 3490133) (lf 8855473069064303984668))) (node (node (node (lf 112711552966797) (lf 8855355984270085161004) (lf 112711552966797) (lf 112711552966797)) (node (lf 12752183446) (lf 7969786150348663422988) (lf 12752183446) (lf 12752183446)) (lf 134155788124324) (lf 1026919680147488820)) (node (node (lf 7822230220957885309060) (lf 837769593363054646) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 14295802051) (lf 82470351978518) (lf 14295802051) (lf 14295802051)) (lf 2007267) (lf 131950455947370)) (node (node (lf 2214846487) (lf 8855446078252865290324) (lf 2214846487) (lf 2214846487)) (node (lf 14295916691) (lf 972870984980430890) (lf 14295916691) (lf 14295916691)) (lf 3162383) (lf 9150548914451132366872)) (node (node (lf 102266259734699) (lf 134699570216972) (lf 102266259734699) (lf 102266259734699)) (lf 14967087259) (lf 3359091) (lf 1008905279020367912)))) (node (node (node (node (lf 1597587) (lf 1026932871938015272) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 5903588682303826657288) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 116557292929035)) (node (node (lf 2214731785) (lf 8412535051706494795828) (lf 2214731785) (lf 2214731785)) (node (lf 11511308763640348606488) (lf 8191075026037589147668) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 66528037642281) (lf 1080966172666970123)) (node (node (lf 18143619768329) (lf 8855392020763685584954) (lf 18143619768329) (lf 18143619768329)) (node (lf 12027736550504854511622) (lf 84669375315994) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 140754200461528) (lf 1008889885857480728)) (node (node (lf 2617548835) (lf 1117010363385987158) (lf 2617548835) (lf 2617548835)) (node (lf 1761367) (lf 972881980096708670) (lf 1761367) (lf 1761367)) (lf 3178801) (lf 774704904928591900))) (node (node (node (lf 13221798021) (lf 1080981565829988392) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 6494001586253917896712) (lf 1450033) (lf 1450033)) (lf 53332689952801) (lf 810733698323546123)) (node (node (lf 10403094675) (lf 8412670159695316156468) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 6493947550754970746902) (lf 1564735) (lf 1564735)) (lf 69826572574823) (lf 1144030862645379156)) (node (node (lf 119307817394325) (lf 954875278302806092) (lf 119307817394325) (lf 119307817394325)) (node (lf 42336231399437) (lf 87966299504672) (lf 42336231399437) (lf 42336231399437)) (lf 1720444884563509310) (lf 8264952076524132401176)) (node (node (lf 1026915284114751620) (lf 9371981942711529554020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48934106603545) (lf 111057654382666) (lf 48934106603545) (lf 48934106603545)) (lf 3227975) (lf 963856089278496796))) (node (node (node (lf 221195) (lf 136347495776296) (lf 221195) (lf 221195)) (node (lf 134153036538020) (lf 7969687071156861091852) (lf 134153036538020) (lf 134153036538020)) (lf 15504023779) (lf 100064618266664)) (node (node (lf 86321931657349) (lf 8855464075059188760628) (lf 86321931657349) (lf 86321931657349)) (node (lf 4765294659) (lf 792716003158392854) (lf 4765294659) (lf 4765294659)) (lf 62129856913457) (lf 125353386131556)) (node (node (lf 15944730714125) (lf 1080976068272013388) (lf 15944730714125) (lf 15944730714125)) (node (lf 14966972619) (lf 8781442902787499622436) (lf 14966972619) (lf 14966972619)) (lf 3187075) (lf 8412634115505134338072)) (node (node (lf 57727112241161) (lf 1103463281693196296) (lf 57727112241161) (lf 57727112241161)) (lf 136903762043033) (lf 3490135) (lf 9150666010240467468316))) (node (node (node (lf 253969) (lf 954857686116761644) (lf 253969) (lf 253969)) (node (lf 3691421721) (lf 76971183226892) (lf 3691421721) (lf 3691421721)) (lf 61029808136231) (lf 98963160465419)) (node (node (lf 84023517438318590189256710) (lf 9150548930943806783542) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 125908377182403) (lf 8191327228716233981974) (lf 125908377182403) (lf 125908377182403)) (lf 2040053) (lf 139646433312779)) (node (node (lf 4228112407) (lf 1026937270387376212) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 882802289357127728) (lf 1728707) (lf 1728707)) (lf 3195157) (lf 8486529178191163850776)) (node (node (lf 26941055131685) (lf 1103469879568367636) (lf 26941055131685) (lf 26941055131685)) (lf 14161633435) (lf 3252619) (lf 1080962874132037672))))))
set_option maxRecDepth 524288 in
private def p18376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x199c369840b084e114c0c28c870a960afc33386d30816109c201805f00ba018429a81650552163434d8c898b360a920c9c19301253206071839698f703440b34c798dde129437546dd860e0e52351c6a309521baa333c6670dd612a463c46678cce321233dc5b10b2a31d2333c6dd0d363204328805f00c2140429a8c7b0cce0ae433d825518ea320e1538c7d8b36163236ecc830dba140429a82b518f9321e2808c8499033204642c6dd1907129c3754c818a0214d463fc2bd18fb199c63dc4ab0dd531e620786a298ef09541534c7580be0174639c18d02c931c61b084d0815702ac0494c6f8a660d1a2b3c40f080d010e18d85670085026e04d833f005615aa5f3c56717cd31b62178379080131ae061815698d309a407e445587de114622a852b08a1319e293819a98cb05fc13680fc98c70274015834300d131860ab80c70801317e23484fc98bb0aec12f4c5b89ea0a825f4c55309cd10ae215844e838b2fc4227419f8992151a014c19f005230f40e24be5809a024a07bc25f01ed2abe1e783711851044e05e81128c2308f4557460d84aa0a82305c4410321085610a85348c0b06940df44f58b6613d22ffc2cf047a151a086c0bd021917f618184708bf3151411e82d28bef08f404945f5825a01422c0c0510b0204da2f5c5510a4504f6057813d0062310a2b5c05d0ad5157e024855e817303945f2409f8172027a033c05d00cd045e0bb811680ab13fc5f4404380860152028c04300a1071602381c480d30174034406b80ba01aa18ec04906390c6e024831a8633012418c431f80920c7a0e3c047038d072602381c88207011408140ff808a03fa080c045020103f602280fc8663018c198451f89fe147a2eec6050bf116e630285dc8b1f18342c745a78bfe169a2dbc5b90b6d16ce2dc85b28b2f16e42cb45e98bd617a22ebc5eb0bad16562f585948bdf17d42f745e18c2217da2dac5b50bc1173e2da85ce8b77182c2dd44f58bfa13d22fdc5fb09e917de2fb84f4826f02ec0228136805f02a40178c4280b7012c02d4c0d856630325ffc4ff17fd149e27f852688e7140423942638a0a098a0e7c04f039d074e02781d283a3013c0e843978a060e5a086c04d02190446026811082270134089410f809a043a23bc50108ed11d62808474873b140c1ce43998a060e621cac50307290e6e281839a84cb1414132425f8a0a097a5ebc2bb17ad2fd62828bf498b30ae410b451f87b6147a2e3c5b50b8d315e0198bf8822f02dc08b80fc98ab007c18a4c53817e008a628c1a1037d313e0278092988f08dc26a456b8ad601a2304c0b1012516f627083688acf16f42b345bf8456024a2bcc22b189915de1258092810b021462380fe80a702142bb85790c1217fc2b385bf00a6001418c4c4d8166024a2e4c0850aee18242e48368988b08dc0fd40298086075c014805097cf010c02945c5846213522b7c5b50b8915ae2b780848ad302141b58be70aed035611884e6813f009c021809f02b6014c2b480d480cf010c04b806700a615ac2b94c1d809e30722d5c6130c1a16aa61acc3904ed02b62e785b50ae901e6056821300f130c60d3823303f51db63b680cb019e1ef23b6c76d01a21c422b2c5650bad30761168c308bbf177c2f586168ba718342e9460f852224ea2e1c50f084214fa151c257058a0a8a2d4c0ab186915fe308860f183915a62bf860b0ad1016e057805a8ac702a42b1459f89de134a2b5c5ff0ad516760228085188e040a2cdc6110b5115c630585708afb167c1234079807201e22b7c5770c1215ba2b1c02f00f115862e280850ac615f22afc59b0b3a157c2b085670b863112625c579010931166228054989317fc2df457b8af602122c2c5ff0b09311e2c285ff0af115ee2bd858701f916862b085a0988b001418d4c3582d630d261ecc3d0b3504de0bd80fc80b704dc02d4c438096016a620c21d034607ea2dec6090b7930fe11782d08b03160461ec6090acd30ee2b0859c98730b4461bc23904f107de11a81f68b3f02142cf86090aed30d601b80789867013c11c8c318342073a617c04f047206840e84c2d81120b425eacbd50a3930ae2a984c30a9130a6281830108320e52613c1a909f9309627f83e70a3d15962b286069847062c2224c1f983e2242610c10904f1307e14c87e6983b141c29f4c1b85760384130c50504c130661688091086d305e1ed8524982b13fc2ab851e98270f741d9452589fe1492608c1a50045179e222836f0bce17541c34c0f8a2214fa606c50301d209822fcc5f909e9302e2c885d58c0a1752290c4ff0a41302620b816e980f17442edc6110bb5169630285a4980b007400f84689807145c1e180fb0751300611981f488e314042384bff8aa214825fec2af0562068c5fdc23503e92fe602580b100b5149e2ac852697ef0ad415845f38b82161e2f9858697eb0acc12f4bf3811e008a0d2c1a509f92fc627384ef04622abe1b18092951f2ae454783a3155d0ba617382e909f92fbe05e80f097db10541a64beb810e066a5f4c3ed0a4d148e27f852297cf18242e44be581ae06bc0114be3837606cc0114be189f2107415e853497bf08dc0fb4bdd834e07ca5edc4f917b3105429a4bd789f203ac1304bd58c022f4e308860e97a313ec24384830476073a1bbc37506ee008a5e7c1b70ffd2f3614382991021) (ReplayFast.packedGroup 6 0x9c0ed85890b0e30ec2b681c9010217d2089c2df063904460888113029928b61b0823709a1289e218818a944b15542a54a239446289425784ad12a1289651189c10966257a511c4a50952129c4a945f98bf232a45894a2188260e5a50fc5130a16143c4e94a1d88be120a50dc2b1040e2ff24bcc0d107c51b0e1b984028d83119c01143318a0e2f5429d42e185c20cec19846a9834e3002352cbab03f5133e15c8cd0899b133404884ce8d23289c0928a8c8c6b0efc1e183c512f118c631886a907821a92318c3c7077a1b022fcc16102b6297a2edc3e5032d16d60c083a501fd15965f386ca8abf005c00780f507ca03ba211c4230b6a162a223c04d071313ec1db41d78aca1472014c1d7005109be30182298ba60e32003c5c11892161c625800701fd077e22f8472838f13ec1d940fb831a196a021c043144a286c0ae8a228087010c50f815f145d010e0b0815b143900360438115033a04aa001ca2107b61b0c07d812501f6021c3618115033a28841dc8447009609bc001812907ce0c9c31882ef19aa145c1b78cad0711000e051808f009e01345698ad5159e2b2421b81df06a211f42af80030452071a001c00d0006010a137c44701f6028c04386c3022a0674047804f009a176c5698ad5159e2b2421b81df06a211f42af81c9045308a41138ad70a8a2b3207dc08f009a012c07d8a45145903ee04386c3022a067451083b9009e012c51b826701f61b0466a83e7064e18d451c8a31146a0bbc23e826d04de1a442fc8a32946f021c3618115033a023c0258a47148a28da523c6c30bb7333c2ed4a4597fe10da361cbff199e02341698a21011e013c02683db07e610dc31d862f05862b9a358c185028504ae026804b02551a4634886b10d860dbc07d8c0694530dbc1c24a2180960caa097c08f009a04bc21b45f98bf21222368c04d0096291c51683a3148918d6043804b022a063c0ce8a36888f111c292412f86f20eca095c12f0c6a04ac0908a208c6b0134097804b1452046c512412f825e04b40928a8a888f18d41f38bff011e0f6c21b83b9199e303c5b4808f086e013402586910da21ac43618cb306de06142234b69809e2f145d9847d16d118d61f98634981f023c046804f0a4212242ab84d28c6b333c317863517fe18ec1dc82c3181e185c2f48442980716dc30c4663857a198a2edc18f0d1d111e22385db180533560c786c099a7130c244462b8c8a18aa318c631031e1aa2603c3a9180e0e12668c1b704bd333e027804d04f1333622f84868bb7176c2f141f583f607d4665c2b5055d067e2a9819e999305ec05d810298d305fc05b811b18d1331e17684fc998b04c40874769852e0a3c400470d89fa19be1b082ed066d105e0c98416819719bc065870d019e1eea065c0cb01a21da2337c7410f46033445f462b8c5618c4068862c8c8b19bc31e80cf0c8919be06680cb0cdd330e26185469983142428e4cbf86e213f265ec3e71851105e20b84529977141c28e4cb988be11c265bc2f90616008a62ac01118a932d6012856a995b17442ed83a896cb03346564a5396ca295c19d8a5296cb0cf419f8aee95cf2b9c1358b64996703ec569812f145917ee2fd85d7070932c620e8348995f12e429e4cad86de0efc1c34cab8bde16ba1efc3df0a4532a60af8a6a990b08cc0d381d098ff08b463cc1a103a1308e2948bab835613f259ec5e508892cee59d843b08822cf259dcbab087e2cea5b1c2ab02ad290e286853c83e708ac10381a303e5180600f86b306ee03c20ecc1d91486076c5b141e7815e00cc62141d983d207640f38a408aff15fc3004be7809a0ed2527c379149d1bd65f383188de700ec07946eb846a024a042c04501091b4e01f80228d8b15542a346b388ca13f2351c071043111ee1ae847b0635094e15d8260849f094c044824e8cc7107403b81728a4f0fc4293465186de0eec1c345e188b617821f1c36f07c518de21085778b860fae22285e90c2d0f8e1dd85c3070e175430a43d78aae14820c5c3790805059605f815680c7059435986630de631e42bb86510cc61bcc02f805d0772018c36983f107ae18dc36280cd06de059c605838680c715dc3288c750aee194433186f300c6062c63f40638b2e17b41dc86630de6018c37586f482cb15dc32886630de6018c37a805f00ba1a8c1dc83e307a20fac36986c50c6e10840c58c2302ca163e2c785e48d47321420c86a298f332a42ab8c789953198c29186f2990b32141838ca7872a329627d847098ff0fcc31b46eb888a0f6c21086c48aef31fc20886eb0aee198c3798ca389fe155c29a4ca1881a0dcc1cb4c9f86020e6a64ec1530561326e03b834c993306dc1324c97881e01dc0a98170992b0c1c1b88398992717541c641c581660712648c55b08ad323e1b883968cc70a643314c8d87c20e52645c30d08e9321e084827694e30b041524a6182120f741d84a4f82a6100a377c30708e1199e29684e68c4f118c230802280c71bac03185530aef129437742a9849215da055c2b50a69018e63c86670da6109c15485470992132c205862700be018c02e806106f20e043628a7108a602ac0498a6114ba06541d2810f149d29c61c085470992132c2a583ff190e055c1558453015629c2154c2a90ca231e433386d3084e102c3138547190f132c264819308a51a6e26580928553)) (q (ReplayFast.packedGroup 6 0x140429a82090eda152c27784db83da167c26d87c318ee16c42ca84a50f8e25dc4dc80d10582058c16d8aa68f87129449544db92ea1f144da8929136203441608aa709b62ab23dec30308e91db646984a509de2352023c3330b6a1c0c207804688fb129c065c2911359011e3dd804711ea070a023c34d0c820d4c61885b518d60ce40fe84ef0336082429a86a51886011c3b684a70195070e4d484ad1361011e4f58a01008e070a033c1810c8a019a198c47d06611eae25288c28f53129c14889828ecb0a444c546e3894a2722367c92f05822712356c04d00960034345c1430c59192e25289c68acb0ee41e383bb0ac919163458333081e0d3419a83030c89139627284eb03e611ca272c52d09ca08dc620464587fe16d43818c310a5a14a4611864503f608ac11b86ad0a9e192c2ae46ad843a068c0fd823709d51a960a3832102851a2e207834d066a05540f8868b081e0d3418186a48d4f03441c68c0b02c51a960f88155081e0d34177814f066a0c141a98023010e066c33b864d01a2033c0c68a9f08762a6a326c64d094e194a345c303060a008c315c6b509e7129c3564145809a012c0a2862b09e5033e06880ce8c9715442ab859f0911019e08c85b50c82019a224c0d10891163e11b84e888930634224858f02c519165d58c5e8c8300440ab45b5811207ec00e815680cf0604207834d0606019a1a9c0bf01e90a9e475806b850e2282033c3330302103c1a68119066a0ce4033820900d613bc37140d387821d92035c19b00d613bc069826d1515034e1778c6b029e03441538157017e034c1a9457382860fd21a9c4f3078e0eec1da89a3095a265a153c14f05de034429180d38772033e1c685d90b2e02760c6816280d713bc51b40678a6a0a9c03386e300d613ba033c06700d708ac21f40678e06152c63581fd043a13bc0d1859f03f6023410f82330046059405a809d01a6033c068835300ce01ac2b985850c8216d40cd87da8b6b0c844f389e90b6a2782320ca15142e3194507435393ea27e44fd89f313da28d44f8409d9416282450289eb141a280c4fe8353013a060c27080450b910a9e21f822b054d10fe0fd801901250a9e381854b09de167c50c41198302103c19a81fd056a055415581f10a6a046401182a3860a0d32136c4a5094e1f3a105c9f913f610fc4f74119801e013402780f504f6013c026804b008213fc19c81870232070c322820b01a21af4140868a8417013c026804b00ce19044f289e304da27820e1ca0b1412281450089df06a602740c18227196904664fa89dd13d627dc4fc89fb13da27c40c1811901460d6c05b83a5044e02120c3c5010ced06061ff814f081e0ccc19a81ed065e07f4032820f04160d14108807500e21c0c15388bf0a521b3c39b8c6b0f8211d422c845f0d4a087c11b82330a9e09ec15187bd03022274353891912e625ec47e819b09820b142528b35173a2d9c5bd8ba1030e02941a981c30af906063d5864b0f921f0c3d484c1058a12945ce8b6715d62dec5d0835303860604053857c913b31ec2c9858d0bde166c2518c77124e130449647bd8f7a25d2151c8a511a6234446c889d09820a8c467ccab09451f063dd88cf0f7a1f0463d858d094e166c63b892491eb129425389aa8d9f1b5425384770d9d22fe29a85010b221cdc3dd88bf119f25c42538974917f053c28081ed0f7a22fc06887c1894e1f0245fc70302ca066c4ff8a0505b2280a3dec7c514e224a23ddc8cf094e234a39bc1ef0125164636784a70da90a9e1078065054e164423b814f03da195c3de84a70f761cdc48d46e38dda1b8a3edca110876110450947bd923a1ef439bc255190631ca381c23516c6005c04946ed894a129c4c046e393121b26256897e8caf22fc25388c08b2305540f880230d6a129c23b86ac854f083c23b82a689e72a74559843f157110f632b86ed0e061b2406884c108422af21c1c749050e1cda153c20b00ca053c0f6843d0dc6007400b8155018602fc0fd86eb046e08cc0cd8383054e13cc25284a709d61f3a279c7cd095a13ac3ed42a781a231ec2c8858d0b4a17542cd8387071a13cc12d82a708da09cc13e88f495171f3425687da94e3034412a8c8302cd1b9e14886e68dc71b8c0ab4a3985221bde4ea84ad13851b8e0f7809300960c9a36fc6df094a129c37146df8dbe12b437b459f846e134a21ec20b07fe167c00e815503f608dc2758a3687070ee421e843b08822cec1c18a9e887b28e45d4843d167128d602380a7030609b41a9857a8b3f082c2cf8a351431297e4548a7111d9293e47084a711d5291e34282870cd528662768a369423284421f8a188b3f082c11b8b630b3e28d62948a34948b0a643fe4a358cee28d22cfc54b0b3d28e61c18ab5087a2a6a51bca3711ba129446f4a37895a129c4744a359756008a33bc677094e19f2519c37914c11da614d87689463140c65f4a2f845e313237ac2b7192d04a62ad84ee813f04a404f4067804a019a209c41319190206206808085c30d3c17045f5883a326a2c4c411149d045e022811680ab156402a456d8aa6330a18ec23317b9072619b8373029b0b941cd412581220cda041c05f00c231da040c1530d8501fe1e7839480a70f741da400180a6000400486f480a306840e9402784d604940ed80b7004e020407e808300fe072461e80508103) (q (ReplayFast.packedGroup 6 0x7b40b182110146046403385590a72068c3de8a3880cf103c023818b08060db427d838101f6058c10880a303da046419a81c303da019a12dc5d70c0e32ea0e1c2c506220e2a08cc55b0aae16bc21e860f058218342d986190b860462051c21102c613ec27c836d081e14d4104820d01461ef427c8535041213bc1508a38814707b427787bd00cf096c03381c3151603441f180a280cf1b3c03382c1095a24e21c5c1fb011a008a12dc92313420b0412d421182c613ec27c836d081e08442aa8bdb0412083427787bd05221bdc2aa82a187da113a108c2110aa6154451c82a10a9e08d434042a18d1628e2108c40f03da14d42a58547041a0afc10887bd0522148437b421189861ef412d82a10422034429082910ca224ec4e189cf0ba2095428985e084231ebc3e682110fa90a8649489af042226a212dc9930f7e248c0688255054216b42d285d504b611b41c5421184aa144c22d8c5a82c70e0427d833511521e9410884d711a619f42ad8163146e1a9e0d184728cfb13ec33e44d791960eec47688cb08420b040c683eb09ad08461c084fb09f2084233ecbdb0412083427787bd146d084633e83350422154c51b82c50622008a345c2370d0307ec188c1a30f7908462078535041208342778473146d03ee2078403070213ec27c818b056a07c46658535062203ec2ad8559066a14e41088023058a192e148862b894e192a29cc1f300460b1451c443d8522267a07dc1f103de0ccc31580fb0b3e18ac19a843d0a721bb41628023094a1ae229cc9890d6a008c16286c8887b18ac07d82bf081e0cd429c854d058a03d4011804f0916129421e86d88a9b129c47a85410a9a034425287ce8a9b0f8c3714541894e12944ca4539857e15340118075054503ee2a8833501f61d9425382910d7a14e44c140fb859215442a083350ca61a0416280f50046013c245829117d61b6c380865b01f61bc406884bb15451a06253829104fa241a329c2910c9b09f4487462b8aa60ccc19a840f056a01045f285ab012516c63ee8979133d16be14889d88b57013c2afc27905a5153636a86fd0d6a194c4bc86c68623103c20181f1070213ec188833502c514e6162802282c7058c01182c5146d135e47685c3119504ae07a8023009604ac3454311881e100c27c82b50a6a07c40f783810ab60cd420782b500820ccc136800f01250b1618881b908e909b607a802317d61ab2113c303064d011e199814f008e0004294855b0aaa15642cf818118d616d4320870306a6089c13684a50666167c63585b50e0619041a9826d07fe0b1414889da84db30c413685390eca0a443ee893b01a20b0455684d7155514e614889d4844f28dc0c184a503da23bc3b68299179d060e52288ea8303060c0f88155066600042ad8559081e0cd4113818088b30a444e3443f8522272a113c1f304231294148870083e70a4437d418785221c120c1c0010ab607c40aa840f06660cd40b181818e6e008c03882a282c719f4252868080030604000864106a6103c6358c31066607cc2da8703030e167c0c1853504220ffc1138163058b30c4635814f03da0cbc27e827b08b21294162845f087e1534068891f0a72261a2a6c7b10fae14e663b84c1119d10fe21f8c770b5e17bc25184c104fa242221fc8f9126e0b0c2608aac858b1294253827d1209058e20781ed029e31ac618833303e616d438181870b3e060c1ff84fd04f60b1421f845f0a9a058c48e8539130915363d787d50a730b0463b85ab09b5058e0a7840f01a214e463b85b10b2a058c0c284528a7323dc49a82c3097e2ab221fc2c515161b242278453069a0ee40c282ef0d4d0b1613e890c844f103c19985b50e06061c0f98c3118d609b421f8273094a089a136c27d04e624420c1c27b0305089e48a828113b5060e2808183094e09b4371822701a21bb20c1c5011516028c0c1822701a21b22113ca0b140a14e45064183927224344c482c501a22812051c9c500cf12b44eb4001881e0ccc19a82b50a6a00042a681f102aa0ad420780668003103c15a853503e205540c08333066a113c22980010083021c03887c30045000628082ab0e6e065c020804b009a013c2af862b022a19340688a0b140a27f45008a0713be28240c1822706b60e9405180008a9b140436f4181829e103c19981ed030216d4381818703e628dc2808535041a153421f84a50edb23c447788ab0582141c15285b30c3214f426081df11cd163e14c87fe8a9b22a44768a5f11d20b042d9861909b6077c47244db897e290a21fc44f08a60fc40cb41f38b6a055c00e801703f616fc2c741878666153411b843e8303103c1998335056a05540f88535030e019e39b802300e2114c1a680b30ed9011e0a783330302019c023867318d616d43208c310e060d4c3e387c903e60a4413e8273120107ce2a8855709b608ac0f981fb035611ca3e4c7c711a61f2425288d48f93234c45281ed0aa6155c46c88d70582141c15285b30c3214f426088d108be13923e3c7bb0f8e129c47a855701951f1e4d484ad1362155c08c4673866a1f1c3e486d50ce61f6c25286d88fb7155c14886da8f9307c40aa840f00460c441a647c783e20554296840f06660cd42c8873700461f0c47a81c30f87092c1a6876d807e087208cc2911365011e0338181029e103c19981190b6a19043818353008e) (ReplayFast.packedGroup 6 0x16342cd808305221a82065c05f0d1219b406582c119121632031c05f00ba07b42a9856d0412018c25c845d094617c42cb85b30196020c3218c7b0d2d032e31f8c750ce9028e02f805d0cfe195435b869d18f631f40414001808e028c065840f0ab60004201816317b5028e02380a30197032c25384a50dc9032e37c84ad0dc1028e02380fb081e0ccc0b381810806062c1b684f909f60e0412a80a301960c42051c36d09f213ec1c08255008e07b433f8119014506060f6805f00ba1f042da864106a6066c381820d0622060425386ae8303129c32786e903021a62188c4a70cf1083637f867f0caa1adc34e8181831a03441608a9882cf103c07d855302ce100c513820d0622028a0b3c0fb066616d4381806681f7059c0c080fa841f129435d420b894a1a0a0b3c1f1056a011c02f805d066a103c07d81550416140429a847d041e0d1403a84750046111c30e86230c3e186c31080d102ce302c328447d88fa03ea105c0fb02aa103c199833503e20ad4023862500461cdc03a87c3069a00fc10e80b3041614d423ec6450ce5082e02e84ff04161b5c23e8a368c4b189425386288c1f06345a8460d852215020a6c02301de05322f0c18d0e2117761ca839705ca314a2e8c291138516fe20c85be8b93172418085f48b9310641b984030b9219042dfc5bf017e327a2e4c333066a0dcc0a98155061e003c2df41f38cee07cc25386e68b7f10641808c2907360fa4077430f82aa07c420c8737004601c4187834c8b5f0a3443045ad85321fca2d5c28d10c9167e1bd80228af30ee41e483bb0f1a15e44cf454f8592153a115c2ed05ca11c20d5c557035608ac0fd41ab83561a9a115c22b09dd16261b084e68af304241da4577857e07d22b5c4fb075d15661818cb88a9b0c0c23b45418592193229cc0490ad513d61ed83ae89cb0a3413e881089b70a343cc446d851a214222cc02308ab0df427e443f8ab6139a1c6c0bd04f10e2e3fb829911ad0b161be810b076d0a9605385c885430a34148885e83870a643fc419385321e3a0a8c55b08a5019e2a9854a808f0cd4199840f008e01dc020c06708b2054402082a100ee0af40c981a303860e2a020c2c5066a0ccc207807700ce11640a88041057a0a9410e81a3071606e41c684a7094a0a34427438d871a12b4146884c871b0a3442e42a5858a0cd4199840f00ee019c22c83ff0542010415e822b087e16fc0fd80b30cc60d34064845505de053c0f682a50aba14d428084db0dda23d4315846d18ed0a96177814f184607b429a854b0a020afc37684db054a129c2d684a511ea17541c689c689b7129c252893089af129c499446d878e324c2d64455860628e21c6c3c70719064e10e822b03f6064c009866308aa03ca22cc2bd02e205bc201838108b208740d1803b071511661508578858b010420782c4887f0af427f85350456308c0fd41118222052a162c077069a0c0c51b42a1803202340fd406780ee0af42078333066a07bc0a981f10dea16240b78403018233145f08ccb00ce013c13c82d30aa2291c148826d84fa1a4a033c023145e00ec10e404186660cd4136804100ee0af4207817102de100c0608be10ab6019c3e180df81be0672033c2bd00ce0e2a136c3350666010403b82bd02a2019c0fd838b045608740e1c03f0be9019e00c81a305520872020c077057a103c0f7815303e21bd42c4816f080603046628be10082332c2a985ab0dd5011e207833303da011c201818b06da13e427d838101f630c40338255041a167c13682a1066a070c37642a1923a26244c682c10c1a16cc30c84db090a2612136c7ab11810836207818b08060db427c84fb070203ec12a8335054209b4106855103861ea2106c26d081e100c27c8535041a103c20184fb08e61bb2136c26d0aa21d92136c40f080613e44c484fb0a6a0834256826c85430cd41504255881e0cd41978255054210fc29c85570f520b142bb838a887f103c0f6891d131a25ac160860d0a1e16cc30c85c30a7a25d425c855b041313b410485348543070c32b425583da154c2b685350a96151c10682bf0972095415084a708e6246c26b846d12f90a863de865684ab230448e896b130a095430685130b5a177422d826d88e625fa033c04701f630c42078403070213ec27c836d03160ccc19a8067062209b421f859f03860a821f6c45d0982128a150c2a10c96129c2ac854d09ca12941608930854307b42538541090a0fb40688459054223d2272c4a70dc511661dd818d0ca2174c25285e513921084222443f881e0cd406582c50716068c23a834509ca0842065c3330a72156c2ab84a70196155c22c843f186207b427a85af01a212141f645af85220f8c2d2c2c1126513d62438c4688b30a444cb43ed8fa61eb416084f484db0cd41f683350a72156c22c82c504da15de0d18475068a139229cc40f0421116625388e30f76229c3d188c9087b10841dd82c1031a15da188c0fb081e100c1c084fb09f20cd421e831108b215440e1864a88b3103c20184f909f60c4429a820d08b10a8625384a505220a844e34459894e11cc252852108b113d63d6846d0f95135e49089910c1a1174467446d84aa183422e851309e910f619a840f080613e427d80fb06220e041f6c1c3146d0c462a982118a6a058e10484ee80cf011c07d840f08060e0427d818b066a)))) (q (q (ReplayFast.packedGroup 6 0x100c0958335066607243428047095621b20e4c00106e610342018333066a065c020812b0392011c146866483931034186837307360cd40958503095619a41a680370046118c27e4047856a0c3c023408d811a00020cbc001032e02361b9840d0102023420141978522065a0d8c1df0362083204ec09d01920e6c0e4831305ca2fcc12ac463036211ca0cbc4a9041103ee1dc86dc8083129c02080fb068905360a8844f07ca065c05984ee81f70a440208254811b0c042df839b006e0d3200dc08d066e008400d8015029a0f942ee408d8ab6022c0a885db089d010602083af149d010604680010b920a4419980fb056a0ab41638677008110462068373007e00ec1cd42a18f3e12d43e641838542060a175c4a705d50ffe15f82ac87f31304286853a875f129c236438b852216aa1a9c29910050b2e20a844e83df108429d4153894e21fa000c00103de054c16540d581aa13ba15bc5c509dd054e207830306a611dc15b815317f90d4e181834d0ac6089a175c4ab0f390b2e00082cb05d60a441a984b507ae22521a9c3d713850bae00082eb094e0d4c255852111210d4e2ab834589562242175c00105220b2e12a886b096a2372153c8cb14661d12151c6a904e90956253825480df01bc1514255895621a206fc0df02e108461158589066d07be00081ef00d60844115833706c2064c1488162842300040f78170840f0bac66341ef800207bc103822b066e0d840c98291041712a42558878840f000406f41ef800206ae25584a910cd064e2ab84e6830332bc273417182e212d4259887482e3223425b895082c7225425b896081bf12a425384ab10e501ae43584b71165019601c807a80030ad4035800100ca328a068c2a909dd006623881c080030004105825480030ad403580190aa60ab408c80010c1a0a9a000c01900d6000415a8553011a1404055806587f60ac200cc0010032019410381ab0a0207ba067c29103010196000806503561404046c0df0522058a032c01900c70e2c148808c8033000400c806b00c6019426d87a480cb0194475896104fa243c2bc8bf7029e033c1a0844880cb0a4452240638002006403280d100c61e9a068c29103250196035817100020b2c10884a912ce09f447d806517ee0ee41dd83ff075e251a032c0d10a020ad45fb82ad00ca0ffc15f85d90c3225e41c3894709e20edc29e84fd02121304147845f0f110b2e14884a9059501962cb85b7031a0ad45fb82ad029e0afc63982dd00ca08fc10c42cb878e0ad445c828711362fdc156814f07fe0afc1a286170b860a6c1654345831a16542f4809d088a033421082cb8e722984457420793660a4446941ef83de06060c089c283df0a440a241638952129c4aa40fb850e129c44f406b80020ad407d850103de154c0b180ab07f6332c103806b0a8223aa035c5530232081c148806a840f154c08c820705960842188c4a90f710b2e254827d11f5084625488b6840f0a442a9811909520a1c44d41ef81f6000410381ef042209563b288c08423081c108829109522502108c4a91159081e2ab84ef040e11cc33784e683df03ec28081ab03e207bc00080190416060c12a82cb01560fec4d989d90df615dc2d8827d121e0b1410842cb8df614ac095821084ab082c1488182842332dc238847705da06e4011420b8002082c2548291041f0a34413420d88be11cc23881b905ca2fcc19b420b8952000445b820985321fc20d5c55b081602aa0b3ccb708e104ae1c08155080503ee00082b501f6154c08c81630256059c253865282cf059c09541638aa613fc651854707f21c3208cc2c90a9503ee07d837902c6000408c84f50355046607d837902c6000427a816681f7000407d8119094e12cc49f4119927a12a44bf40fb82c6000400c82b502e2328c20580fb0772305207dc0fb094e046425987b48233129c2598945129604644b140fb81f6264c4e289a90f9a04661b7818d0842046459e40fb81f6034425489491286255c0c681f38842179a0b8c163000205c40d5c4a705220606259896082e3058c00081678ba20a44254895482c7000406f814591ba12cc459412b81be0a9a08cc5d3070e0e1406880fb0f9a0bc43da40fb894e12a43d940df8952129c45840cb864600d41954019856a10440a98403056213e41c082eb03e202ac19b855b01162fcc039817101be05ba000c2b50002327400c408d851a2122041c8010506228a03ac2b50559018e146879a8033000400c82b5066a0ccc1588155008e012c11340478552018c0d882168033000415a840f19460ccc023808d0032020c3b284f300e9020e0008333081e0ad41588047011a0ffc6518083001e01341a98591076e15945f5804d009615cc0a24075856a01d2046c2b50ab60ab4065804d009e02342af40cb85520104051c23d09d9006615a80010562055419a80830032003c0268beb0255020e00082b5066601d615682a9008208f427540638552008c03a8218808f0ad42078ca30666000403382cb03e6010615486a3012500060008077083a0cd4199804080030004207804701f6028c1978063010614042ad821080c7028c03180838416032c041820e8197129432c408380be017463d858d094a166c041869e80c7140405181ed0356018c06581190d561a5c323867b0105046608c82910cb9046602f805d18f6) (ReplayFast.packedGroup 6 0xa1c13c866a801b009401386cb001a005c00783e707e603ca006c0270d96009400683f30c65009e32e80270d0a1a1c2108002804f009c13f8027011e19740018ccf0cc1023e3428ccf04fe1a4a013c027011e013c026827904d9023e1f98024804f03bc32e4025811e10dc32e804d009600940a48027012e038c077c6390cde000a071c3c30235025e026804b029200343194027809a012c0a480270c660f3408d4027809a012c0a4804f0782046c31d866f0da22edc5b58aff151e0cc40134025812e009434380e30006061a071c65d0ce6021c026804b01c5025e01286cd0d0e032432e804f009a012c00b800f07161afc07986510ba617940a58185088a09f413c8660804b023c21b865d002e003c07780f501e6047c21086d1000618c40268aff009e2dac08a804b0296076c135816902d62c845438097004a160208fc671009e013413c827d0d19038e071867481df1974047843706e610342018649000618bc36880ef0d0a0f0408f863d17d6183a08fc04d15fe0a540b4811f0c5903be368800306e61034201804d052203bc32d841b052a05a457f8639023f047c5a840ef802e003c07746758336052a317c0030c5e1b2a324c65d002e003c21086710c9203be0ac80ef009a012c5f5814a8c930dcc2108649052a19ce147866e8c5f0a44338441b8772197431883c30c720a5620d8c8085030a0414a862e88ff0fa4650433188fe0cc2337c63b084218ca330c68d08421a5232ec65d0cc119b62a985488cd3174c5144663809e013413d465d8506333c3474631873e18c435e83bb0db519660e08657837e195615c8260869701dc1a5465385660982327c0bd1989180601086008af701142bd4007808a001a326c03318210fc62aa83f087cb03a41f2464b857214d21f2c3e51441191e2aa85348c8b132434d423184623132321c18d08890ade15b84e6868b0d144ea84af12c10d1625283448aff15fc65d46418112022c269463f8216071a314c10b04f11896082827885ff131424142a388c20bfc238420b8546082a311c10b04ed15f6168827482e7141c2be416f82e605bc05f86f28c43118c23941f3943e07ca2cbc21b043a09240fd42a7854e0a442cb420f841e22da30fc1a1184118761bc84fc8c33024430c461b985a08bc126461981160932096c1a303f1046e348812d023628aa306c2e5004503fe05b80fe8be3043c13c43838a0213f42808455070515f650f857c81c303840a445bf857616fa2f7c109184217b613b85e7847207421a3c335068d177e14c829b0e55177614c8287102916fe2df8be28bb7233414688408bab0e141b780468b5b0a442d645c984f2171606284fc8b7f036c13045b585221f822d9c0db004516c6044808b09a916ae11d81d08b3710dc1b184ea808f0a44023438b8d7e0eec366435387160d4a2bcc0771961088614788028053088401442a78af21da415345978ed20a6438a45958b2a0a0c14287288b2b1d6c14b88128b270a6c14382990e2d164641a828d118907660ec81eb03d2077451f43ff87fe1fbc14287148a23030427e441d8a0e14420cec08b03390d4e1a988f2869710741a5450985a209ca0f9c5091335020e15881f301050ac614882b08b1b0dfc19b43c5878a1dba2c4c589077a0f2c399458990f60f1439843bf910622141df87348547146414d82a28afb14344cc45798ed21d220c0c5070c2606022bbc3ef192110ae2aa842a84db09b4342453b8a1e084429d45118a1e144447f43f187e2148a2b9c4fd0acb1194360455f832e008a1d4c3cb0e3d08462ef83a88417082c1084547879e323a2a0c465090d13e6169823d0472122227ac37b0d6513ce44884ab1385136e2a9845c894712d4253889488fb029c27082230af911b6247849d1089117626184e682a712d40a9444987960ef43b943eb87d614fa00dc01b094a12ac253888e888f300c16e43ff851e09f41468716845708ac20343b5886a0ed21f6c4ef18ae0c9a1d7c3f30bd50e0e1bd8be2868b12a44b2433386f613f2197c5d5070e032413043118ab20232187c35f066d06ae22f847480d706ac03542c78a02117c27e42b1850e0a643f742a7851a1ca2151c20b070508ae1af843684231d2414288a2841b127c24b88e684170a4413e828f0eb507ce13e828d102501fe1b8807e811b023425484ab094a21da040c0810956129444b41638416058a0f6c3e9073905c60d281bc829f0b24157414d85920ab20a2c3f30a4903ee1dc8524819f0eec0f9409d8ac60c9a046c08d095e12c443a408d92be12dc449408193aa12c444a401b803612c4256888c8037270425a889280030004206801b0ab602040a6401b8002140c206808d0aae02ac04e801b042205c204ec08d03da0002046c08d0036033c47588d3028a006c00080810f4a10341b98403029e04ac108855311da01ac04e85970bda03ec0c68287088a0a6c4508421054d033e00d8001011a033c1838373081a0e54115833706c20fa4193847718ae13aa00dc0010036155c61241ed86e632f20e4c22d09d106c615182ac832f119c27e404785321fd2020c2b117f60aba00dc00106e61034201814f025602040208197008e006c10583110392140c055855303620ad4197809d0b2616342f78bd30952259c4ae84c107da290c0f683fe839312a44a64047832e01040008373081a)) (q (ReplayFast.packedGroup 6 0x62c21782b5057a082c1db852d0cc5070e14881c28b5f16bc477466381aa13bc1688663055117462e88a370d5e129c51c45898b1221421edc3db0e4e0a3c3ff43db851a0a5c3a34209852208220c5c3db0a66082c15e82b5031631ac13b46c98d9212b445a829112c91b264aa82911161174625684a50ba10f6e10582bd056a14cc0c58c6b18720ede1bc85330862289c63583b684170ae436586c907b6082a365c3dd0d9314b415c852301051b1e1bc8431144e31ac1d846c3920a129c48646c18d821e0c253878a8d8312b425287808aa315443e281890ef51afe1bc861d08be19fa35ec9b7031a1f7a35cc52d0a3e1ae235dc52d09dd1ae635d82910d711aee254885f051a1ae625482b901f51ade35b87f9051e1c8235bc297051a1d0235ac3ad18d6062a357c8df05220a3c4e383df0f0517462e880fa874b055c20340e7883a145c48b40d981b2039c011419182ea06421adc35b0749001e052800683df143c0f7408f86aa023a326c22d03a117860198c5082c315140b0410d8266043229bc3cf192905ce29b817283e714640f945958096193223ec35508f90d1e207834683e7141c0f944238b26165207fc42301fd155e01d8c10832302640c841d383a60744133821f0af50b2e2ad82ca8223319c0884551831e178224ac831093a25fa07dc1830a421544476855711d203ec35788e5099a1ff425f849517960fcc14b87448d5f1abc474443383a231fc310419f8866067a357ca37095e156445946ad8aa613ba355c0f904ed191e31384708983105432344538ab6105422941718a0217f42a6830309f605c4193441186e6104430244bd897a274426089d4897b12f425f89ce8977274c4ed84bb13b11a9e12d80e504c11a8e23381fa846308c4277467f84ee09e411c867e8d430a343f6463784c2097c0728c5083bb0eec31b41d583ba075234fc1cb04f1004e009801d01e10cfe1a1833f17151a7607580db0ac917fe207834c8a9717fc2a5469b88e60bb22cfc3030119157e060859e81e703cc2af4699968e0cfc534407b806e01ea34bc38106fe2f8a0f1c4c705a107760ee81e283ab078c0ed81d51479158616f835d0ac11a5600e8011037d1a462ad8bd88d1f0394131468d84be09dc0da810b00451a1e08483d91842072c0e686890d0e0dec1d94689990e2fd416846878d121a1a345c46509051a2601d803302911a1e01180d70cb118d65fa8c2c8b7b0ae464c43c98c6a0f241e583cd12d1168e2d185bc88930d7c0494201840229e453781ff14e50f2631a898f0c6a0f244b740d381a61df43b883bb0eed034e06984490ecd034e1e380d28d0b013c08946838572036c64c464b881e0ebe282864a840b0c041d7420184022dbc1018b5c840308141008b5a87570eac19541398272043a340cc510caa070233fcc2703a1044e0d08672801715bc089400786a205dc09183a3000e00240054007824605dc1d180068cfb0cdc20784028be7040c2f980168cf7120427e43198c120c9a003c007063119e607c81468cef162c2b7831e874b0e9418f422582fe0892059c0b317c90b8e171831a8ceb305c40441eb814e138c0f542a589c20a92304c04b0c1108960308225189519ce17486d28ce30eb4061466b8342196232dc0a709c60daa324c5c5021d18f612f82610c7700ec078447b88f60a3c14d88b688f71d8c148873885bf0b7c23d46398a0214140d081c08c670eec2c842ad80c20ab2318c2910ff10cee01f831484db0d8419b41eb867609b20f2c2910ff502164cc849d1075002e042800700160c620f1c1e316b207ac51d41e383c60794520462f8c5e063c0c487928c5f1c7c0c687068bf32e6c16b8b4c871717e41c5462d860e3294209407f860e01fa30fc519054d0abe0878276855b08942bd415f82be29920c8c15d032107c615a82af03e20ab2157c02302aa0aba307c0b70201182e0bf80fe886b10d40cf45298a522fc22dec973079a1daa2d1c3c707961de2297c4b311f507162978529038908c611884e6838b04a40e28c908b130a344704581832a115a29fc51100450d8e0db81de861b1064186839484630d8c118417d82f605f458244d386a20d545c442118a1e084429f448d86de143c2e184210776084220dc533043105861b1829482b705840ad8a5a85ab2cbc16a8b3287c3018402f8b18877f06841388239039d0ebe20c839c86630cc4525438b949a2a4c0ae8a9c86632a440ae8a9685db0cc4176436982c2057c58a42ed85da2144430848d10b10cc61988369109e124c4254369891e126442b4331892e127424f89ba82e300cc0b842ed85da271c24a89bc85db124424d89d0852b08f4269428b85c60d5c18d428187c2288200cc033003109fe052860a8467069c11981ce804b009401980891885030e061810e84fb102c2138402829704240a5426d869e0da2135c52d0a41096e01180d704c1061e159826482d70dbc1de825b070d05a630f85ee823f03a41f48398823713ec201840705da0c3a07ac589077d03ce28286b281df14cc1cb40e3895e208a04bc4a509522092047c0a70b79009e053824706d2173c2d140258342073a00bc35705c60c62007c40d0d85003600783af0019003e006800f002e333c3354017801a003c316828b17fe1a12007cccf0502003c13f8bff0c71003e5ff8692801b0034027804d0522) (q (ReplayFast.packedGroup 6 0x264052835509a602be16d8b4481330d441ae8b9305b62d3a002c339015e00141d1831f0b82161c0938100800b01140028a6b16262d545968b4b00ba05ec0f4847c800b05dc09080fd0b06162c2b8856f0b9e0c6c002809915062a240478a76815f0ce404a808b0ace19f421b8439014a0d9c2e585850b4e02bc5c282db168102be0578b27024e07a428d829e815f05dc09180fc814b2cfc16d8b82809f0684052804f0bda0142027c0af0176068401982f9039a013a063c3bd078e20da05dc04b006602ec2408639034231440e082b9097902ee0d08a1d090631440e0846505721a9a057c0330342012c0e7823b015e159424140af806602bc62881a10066070415c804b003e096a057c1a1039e08ec05740b785062182053c35106aa0d3c5d840a5834200cc0258133014a073c028823b015e19aa052c659020a32da03dc65905d2013a030c2990e0d016e56f82db15a1002643082430fd9001e004800715f600cc02d8b4d077e0b5c5cd4007800e1a0403081a100660be411d804e80c301ec0528009000e0c8401986390342012c27580a700c232140e88089188619640a2846f060e32dc22a810516022be45718b0715b2128427089d5133a0ef44c440a78642001c0288525014e020c15c85e1015f11bc24140a7864214941308082814b02941728007034200cc03081d1012219641818336814b00cc02581a10c1a18e42e8407b800e0684019822d0cb20be4027401786aa13841b54009800e0c840d0804b01f200241198c1d039e0094619805117a208ec08a83b3002e2ed45588bbd170e2dcc5cb80b706aa029c0bf82690559005e2758479008a005c1a880a5015e0e8c18f8c4901762a94554807b155502ee307860b17462de4270852513460a2441f40af957631a45cf40a586a2162c2c2856f014a0e8c18f4017956e2f0c5cd8bc70746182c1ae86768013001c19080330c720684025826700122adc5e18bb5023a0e8c30786590b160be4181856f002e2efc30685d1143a04940e8400984ce001c19081a10066012c004864d190a07442f385ab0112024462181150cb20be41818cb7066e02d40578bbd170e2dcc5cb8355014e05fc15640af815e040407e83a302fe2e7a057c351008a162c2c2856f014a0e8c00b8b75171a01ec5cc40a5808a2e545bb8b9f00f7029c112400980120c840258479039a02941a880bb0b1615bc03d835b063e0e8c5a98bc9015e112205dc0610902099c0048007064200cc31c81a10096031c07f81e7022a19640a3860f074602ec591414781762a5207fcaa116a602dc08e83a30201031e09b8cc9022a0e8c0f38b52814b01842408009000e0c8401986390342012c5a18bb9156202bc0528658817732dc06384fc814b0c0c17c811d01f209b465b84fd175e09dc063834f0c222c740be8bbb074210ec07f4009801231e403080330c72068402585d10ce501ee1a880ba80c3001c36440098642061407c8007006602240a38c42800f0c840d08033027a0b5410f80f905b204840038bc3176a0e8c004853f0bce17e2004c0bf163e03040d08033188600bc0448a8518f205741d982c70e16036c0e0400785b202fc05a801f05aa087c0bb806104ce0c840d08033009603f42c28599000e2ee458e844104fe06440ac8a810ac602a4017807b01720c0c0e04007816a05dc13380fd0b1615bc05280c1017e00cc31c81a106a2074c23c831f06360e8c00480070cf614fc5e58c5704462e520e9cc8507c2074a05dc31f05c60e8c5e0400782ee0d44003857b01762c8a16cc0330c7206840258672843f0b5416c82d7006618e40d0804b043e2ba457185e718ae19cc29fc0c101ae0b1c0e042d985b60b5210fc0330c72012c05e811282f304cc086c0bd021d018616a8321034208cc60e81cf1866043410f823b05b22c1c57d8af715d214fc5718ad906aa0294270804902f201842b442d98b3a2e1c16c8b968b3b167416c8b91000e2e522cecb9b000e2e7a16ac13d0b3a307461982d48b3b0c8409e8b53168616740998ad5074604545a68351006618e40d0804b0d9619342f382d48d97099c23c831f0b82161c08080b50ce5167609e8b43169a0d441908b53006618e40d0804b18ae0094621802f165e099c044809514da31e402e8673016a02f405f80c115aa2c5433d83a302f62d5c111859c8d932874340c1a100661a0235fc555089d1ae60bb8b108d5f198c56b8175158d198e0bd8177162d0c7618e81f704e90f161de83c4809f013c01181d107020b1a2e8c5ab070219ea248c4910f36123c3cb4491892212743ec453f9602110457d4531809600c429f4035806a0c52297c891095a225a152c35505490d1e17a8346897b13f413080c10ce512ee25e84ba842b085412a8cb68a3f147c4aa84b71121147e25a84b310f111ee25184f2885f14cc29683ef0aee08c42274425884e289215ec30d09f6322a15ac52f120d028e168822f0145085610a84708473129425488b4842b189c0dc847682cf09540b3420b847230820c5cc3704ed026604c8068825f04bc59584df169d04be27184dd16610346296851f042a082c35c82b90a62034423d81090d7d03462e8818b085e109415a82bd076e14b433183dd025e0342331c2150d720ae423d45d1842a1ae415c86c8842b14b415c86630ba214cc298852d0606153410a834c8cc7) (ReplayFast.packedGroup 6 0x5ea0cdc0e904c503fe044819a8007000c07f40518006014203dc00300f5017e001805e81a7000c0694099800602620f8c0030aad07ae00184bc81b3000c06c41e9800608520f3c003085d059e001816683bb000c35341d3800608c20e2c0030d0d070600186968323000c34641898006157a0bfc003082d05f6001856482f7000c2b9417780061a72079c00301e505d6001867282bb000c2fb4159800607c20a3c0030c4d05060018528826f000c0e2412f8006096a093c0030c890496001860c8247000c2df412180060e0a08ec003196d046e00186008227000c517411180060aa205cc0030171040e0018be28127000c04940238006008a080c00306ed03f60018bd081c319c413b40b5829e030c13b40af86de0ef419740a7884e09f42c6840481373184202409583f6311411a8548811f0ae412f40878a5a097a027c4270d7d01361e98ca08097109c3624049800603ac2d9404583961212015c2c303b9000e00182870532333c32f4003800619941418ccf0d25009e1f7832a801b156c1d74003999e2ffc02a8c170cba000c330800d050a19ba006cc17001a021c026804b07e60384088400d80aa305c0064025990a09d200cc30707ce148c2958ca6802f118c0d08472801714cc1304007895a12cc4b24005814e012401986390342012c0a08c571886022463c800509d60f5c09484810cf6034c1c783f4800b00cc0d08005009204f40a080251886022463c801918ae001c65c8c5103fa11e404a808b04ce00bc025800b08722fb401380450972120c23285650d3a0cdc05a804f002e00ac0bb808f0b16048407e408f86aa15bc2e7836b09ba2e1c1458b8c80572ca4533802b1649005e11184e1002e172c2e685850b42091c16d81e9052e04dc58a404f809e0b6c59c81010d322d340f48824809f2cac58d8b7f14ea048419f815d0e11011600380490342001401981411886022463c80250016009c31c813d18ae00bc5f684390116099c0258045090201ea022c47901f2120c35784650aca0cdc05a8045009e02bc5c4404f86ae0a2c2e08c490b0e172c07e8121169e2cc432d8b56808b2e3c16d8b48801700cc0d08005009204f40a080251886022463c801918ae001c07c82771972314412e84790116099c017804b04320114618804f05920aac14a848309f611942b280b5001617fc19b400b8cc6023c1cf81030be6162c0058ba6809f30c4164829509062e245a28bbd0d3a0472022c0490282315c01981a1000a04f40128c43011231e400c800701f209dc65c8c5104ba00bc10c81fd08f2022c133804b0972120c27d84650aca013c34e86a30bfe0cdc05a82c9008a0e7c047c43708110116022811b0b8231242c385cb1992040c0898177162a2c2c58681eb161d01160918045011e15d42c58c6319922972022c045170629fc5d68b3f04460d640bb809a82472df459b8ba5023b07a4317408f8b9e171c1708a7d17020d0c047411b86ba0c7a089ccc90d72040a080c4df09c22d32028c1c701a501260d0804900a2179c3558006815b160c2dd82f280d309041228896805700ac1a7833d06ce02b403440ff86ee0e6a069c33308b102ee1e480d2814b0294143828310810296404829911fd012600280330091001e0028033000e0294099804902660684019804b00a204143238658814b029402881a10bd9029605280a7800a0c8a052c005000e00cc0a08048813303641cc407b89fa017e1c0837f0045017602e89070532203202ec28700b70a0c4284007800e00cc621808918f2001431c81a10096012405e817909ea008a003c0250066310c0448c79005e315c00281a1000e006402483d704ee2ffc290825d185a14ac65c834d18a2086432082ab0236120a00cc0330382117c00c4007800e009e0198c43011231e40258027009f117c2b280bf0cd5009e0198c43011231e40028639034213f4024837f0a61001e0198c43011231e401781e7000a18e40d0804b000e120419180190cf60ddc024825d0a22157c0788c0907e9001e00380331886022463c8005143a31440fe868b0066310c04a808b005e315c0f38af115f62b8c52c8ad5158a2c1c57b804f005605d41aa82230a71001e0198c43011231e404a808b005e315c0f380050342012c50e8483000e31440e0866b08ca15940fe804f01b6009a027c33914a60cdc576834314a9012665c866a804f00cc621808918f20254045802f18ae079c0028a1d0906119400385ff004e13ac19b8049087218bc027875f03121eca027c49b093a1af2003ca5700ba001a024c4eb004e029c1b385cb18920124271876103121eda024cae515ba0b7c56d400795a22bf456f8af315822bbc111804902ea1582002c0330c7206840258321000e013c0f38c57188600bc0448c790226001403d80bd0a2202fc22f848118a2070427581fd01b603742928c550672016c013809915862c0c57a8ae100be05d411180490549009e0978acb159e2b5c1a8822303d2009a04cc2db15ca294455f84dd02ba146c3ef407b809e00cc62180890c72068403d4005809e00cc621808918f2001c19080050132117c33540998066012c31c8113070213f2002c0f9004a00cc621808918f211e4133802f18ae079c31c81a10096044c17480b50a2202fc060845f0902071c62881c103fa096415c80dd18aa0864351814f000a))))) (q (q (q (ReplayFast.packedGroup 6 0x9e413b80170bcd032e6028510810b10841b7821107c60fac06480f90d6100060008271036208d404283ef026e079c2ad840b0a69021600080850362000413e808582de0a6400080850196036400080e103ca2fd46068653183605a441680c90f2a06740c680ce810b000406c846d091e000424e80e103ca2fd46068653183605a441780c903d6033c04240e1800203840d8800104fa038614c8001046a06541f7822303ba0384254884c832b000414f8001032a03640b7c271053205bc11a84c9109a08d42a984ef095604443f34271800208ee247849d094e2152118c11109dd065614c8001032a05bc25c881710960b0452186170bd20004065851b03ca306c3ca8643083e28cc13841958a0e05bc25c8001091e127440c82c10a7a185c2f4800108da146428d81e518361244321841f146608ea0b7c235087e000414f823517d208d42758667000203640f2823104c2097c15f80c901d205a40ca819d01960f8c0b742318002079412f826118fe09cc0998135065507960f28231092e18c20f2c48f093a079214fc1b104fb123c24e829b0e4506c614d81b084e308ec0658421033908ee2368421010907ae28c818d0921078e254818283bb123c24e84b3104105be4be84971059036606c816e8197032c42141b18e42125c3bf419d9072125c4c8400f801e0d7c0554195891e127423680d9010a0f8c417416f90a6125c4df40e1929e125c40f40d9891e127442d40858a32123c04240cb892e269a055c373081a0e9405f8406800308d400085030196038407483e90caa098c60682610d2a14cc26d80d9073a05d434280ab008903860658001032a03820aec3cf06450386000815d01c205bc000823509b613ec232819d06120c040be830f05021034203854702aa3062070c00102ba000427d819d060203820cec40d0735038600084fb02de1194187840d080e0384650416f8002032c0b780ed01ba05f42818a310282192434f419581da03740be815c82df05bc11a856d0196194c61f81e309d5061e0c3834c82df00040ae80cb0002119c232827f046a09d4240866704c10576281837309f9002e005839a8283140c087c10109f9000611a80010512043c065815d098605040b7415d82ba13140ca415d82ba0504145415d82ba07340b74195898e057621b80930ab60fbc0ca827c821f08d4000856d019606740e681cb02821314240810f02ba141402c8c2d0c6a0c9c15981ea82bb0004065819d039a08d40a084c502ba043e13b809300b2043a0cec2350002032c2b6816f098e0a920bfc005064d05be242866708ce11940ee41418396120c232829e821f0414282832706561a1409a82628197070c059c51900e7129c0c140418cd2184a01ac829078220aa000c2350a32010400080350122022c262828b0282199c275848309f6119403984db07ea0eb430f827705a2097c1308a1b017e07c201ac0410a32032c1fa8035039608d403982a70a0a02ca065c0cb02fe187a065c035046a13ec27b84650902199c275861f04be0984088869503e100d60008041046a00d426d8436806b121c13c810b075a032c0be4001808208d428c800107ea00d4262828b00e6120a01ac0410a3200041fa82350c3e141401a81cb00e602ce065807a806b08d402085190002187c05983f50a0a091c263856d09f611941958323019600bc01a817d188602c4277852b069219f40aa80c30a1102ce11a861f0002199c27580b304f1015e02b817c8167043c08880bd0d2a0992039c4810656032c5fc84ea80af0ae40da8265006e165a000c2350ada0104162800100ae024417f84c5033a0b4433384eb08ce11942b5838902fa186427381910a561ad4039816f0b2d015e11a80b30c3e015c240817e830f00bc193417f8a0a187202bc50503960734162868b0046024c02b8667047502ce11a80010ada1224055c4c70af9000605582ff098a0a2c1b2866709d6119c232838900021864138819081570b1430f8505056613d405981cb004602ac33d8bd70c7902ce1628489090e131c0be809300ae0c9c01f803d030d02ae241838904e2199c27581110361010611a82a90596130c30f80b302fe072c24084c705aa112c2ad804105a2141415640418a0a0acc05580410cf505fe11a82cb098e130c155857c816708d415482cb0c3e02cc0bf8481098e141426182d1055905fe240855b098a131c0bf850505660984288863c8237005408d40b3846a0b2c30f855b098a131c0bf84c3055602cc0a8853305b309841c6863c8167156c168827b016613ba155c2350552187c15982aa85ab04dc111832b064600d417386b2859710fc11a42ad8c9209da155c279021e02f4130404187fa0102154c3d506560c8c09b80cb044600d462a8224854b09d4243846708ca0b4415981dc84ff03b413f40d988ce13ec23280d9072d0a7e33381dc852b012412942238ab60b2c0e9822285171314244428982120de46094235846a127424c84a710b90146085805084ff037401141fd87de15540fe404f8816013a13ec40b08ad09b60e682d0846b08d412d4269817a0e2a12dc299109d091e2e485f0848b042461c8c86848710841f5423b84be1a1419340b98572195405c825e846b127c252884c84630a4446d422586f605ea111c55b082a115a10fc415075d08561c7852283fb160404941fb86e2) (ReplayFast.packedGroup 6 0x12b442e419188be28c20c3c097021d04962fa81250af1032e06580f082df154c1d74143854609540b740e78a16039a022c4670089025e230809682470ae40c840f38a0a03ca08fc5030821043e0918c5c81531b0c25680a881fb0bd45f6400f81560cdc0b2800e81c70ba401e831480df01bc20940af82fa043a037c30905ee09fc0808280805f00bc249849f00de0a1c0178001093202a6252890280df129442a855900dd02461ba8102805f00040178bcc81170f144b683cb0ee901d61e383bd118d01be25280e280af050c20c830107d2061a017c1fb00ae00bc15c825f035e06d40d88101025e0bdc08f406d84fe098202bc1fb0002015c044808b049608c435d84eb0a56154c169806d00de01c410e8219069a068c62282f502b101b602b808b011207ec1188553049613ac26a800105a61aec01784cf042e01b42a08487062a119c0be83270152086403a826080db06d4036821c80af07ec0178057099e083202bc0570002024414581cf08ce0bfa03ac0bf03e9015e0fd8057099e00ba02bc05709b6083202bc1b1000207ec02b82b103d20ae403a405783f6015c088812880af015c0fd802f0572000411984b90bba03f4000851900ba02940f78615015e129c24a4233822213aa10bc2b90466073c0d7821681fb000428c805d093a0a1c405405783f6015c2a981110475015e0d8802f03f6034402b81e900eb06dc06b826480af07ec00080d1005e083407e8c13012613e408384c709061224233823300ea015a07ec0fd02bf06bc12f415b8662056c0af8b0884e706cc13e423b824e13a211cc0590655088e2a6830309de01e42ff420d8002146411d805c83fb06cc5fe815504f907ee00082870532203c0eec4ab0fc506f617885fa836300042c941ab81d211fa0cac25f04c21a5431d415385d60a820a8c15310fa12ac4bf414386020c8a032c065042d03fe28181fa81df03bc130406b82fa1212017c2b100030004017806b01fe05440d8814282a30c1c2a983ed08ed03fe0358099000103de2a6808c812f0bf4238406b80d603fc07b8001012e05040a1c29b053207720a0c1b30a0206f423781750b8a036204bc00101fe01ac2a6809681ff03dc000836301fd044e28880f081ef01ac07b800100d60a4407d8559047103fe000806b06210316062827681ef0a4407f40b183fa10b435f406b805e000428084db0aa609345f484c900d602c40d981bb039206542778609064e11bc2e440b1805e01ac0008be9099209342a984db0162146414f80f70a8a13bc3048113018e0544299825e80d700bc0008be90992154c0a08303046201aa0a0c02f17d213241268553063213ba07bc02f0002136c239824d028502c6148800101ee02c407f814101c3038409b41418002050418581ab0216051c23941ab81ee036400040ff841a088a058c0f7005e00042a98435049a024c27780b104e600bc126855309de10d418c40f78002140428c845f08aa33340e5811d0356048400280ff0651025e07b84970926025c42e427386160364280810b028e0eac27e40f781ee2734254895a849b0b34265866c842304041ca418188e6035c0a340f7894a12bc4ac402f81ee00bc139824d005e09cc10880f784e603dc000829f037606dc017859f030109ce017800101ee15641b1808c84d3072c243424d893e125c14e878681ef00bc0d880f7036200bc14882238ff6124c3ff400384c214cc0014211853607720f5c4fb0a02079e086867e83bb1c8c2498726837b06ec0c041b9837206060f58470828311dc00040ff87ba0a9a07bc49f092e0a4447340c787ea0caa01ac0c70069035622f8313028100be000802f0c5a06040f48011003e035434180b9036e16f415c80f681ab1464153802f000206040f481dd037a0fbc19182ef020a04a42ad80d5086618b428c851b06a616b413982bf01fd0776000802f030207a40ef845f06c600042808519054e0fbc0ee41bd8ab60f541be810b076210a415b4181805e156c06a843f025209342d880010302140465c81df08be0c2c0f34181800200bc21f855b01aa04a412681bd0b6105be13f85bc81ff06042e985d480fb186415b402f800206c401786ef08c60c1c1088477037605ba017c00104220a940dd81b304fa007c091821100020a940db81bb0a3200bc03e81b101fe066415483f5036609f411182ab01b2030c13442ab85361c1c24b870e8553000410882a5037606cc13e81b101c10a9600081b1042211dc185862108e605be0b780d881ff306c14f81bb036607ac23882f9023a04bc08280d7056603fa14fc4730d1e07aa13ec11d04e3051c238406b852201aa11ac10b0cfd07260e885ab0391088e2d18497046a088c1e6871a846b0f1c1d44099860e0fa404c414388c6074413a40ff8d4a050c07f8508844725cc24b882a84230004017851903c608220f5c0d9020a051a0f3c1b300f507960028ccc83bb041413c80050a2205220dec1df19720c2c0de8017199906c6000819d99720c2c22f8501199a072c03d402f860606742ff802f044d06762fe846109f60c0c2a68501033a0cb400286250b2906762ac80d90276089a032c0650431050e0e8800501fe050a04cc2a308e213ec2318098832b14040a3817508e105be0a380bd0ca60984296816f0147028c13a416f8b56199a09bc10308c20482070c10b01b3)) (q (ReplayFast.packedGroup 6 0x44c10681bb08e900c601e82b9000e0b64005800f006200f40d7850509ea09fc32a803d801e334c0384031811e003c669801b0016003c0c8845f0a0a04ac131400f8016001c018800f007a068461785ab0a9214b40328195010e00540914087806200f40d08c2f0b561524296826080cb188c09b403d801e00c413180130bce16ac0438548801f00c4642800b14620dc40d480c303a2179c044822d0a9214ac296803d001e2abc032400f801628c40d4800f18a203b42a3400f801628c4230827f001d00f60058a3103520dc406185e70a9214b42958265079e0402018c00b000e016c0488553086a00c412e827504f2042c0fa8a3106e200f40b78393022215ac2a284ec807b14140f8403180b602bc28280c7019600c401e8326818f02bc02d8007001609e408580f1007a11da05ac29b03621c92057c0fd0015024600580070a0a01c415c8091035e06dc13c81f5146211a4174815c8123023c038c05b0016001c282807104ba09e408581f506e207c2038c0f70035016e00583b704c1003e29b800b800e002c16482b30169002e003800f049a002c02d8013015e136c0e8405b8016001c28280710236016c0e5827e80e3002c2828007001e093402d81d1184e0e3c048405b800e002c06e85f0801f002c0038505001e016c038825d0076044c0fa845f04f2001451184c1018d01c602d800702b202bc0e68c31025a0ae4038412d80161414007805b025a006a0acc08f011904b622f812b841a11d2057c007054a002a02dc0070016003c009805b0bce01b6086827680b7002c003850500b6030405e867e80b717c4003400f8a0a002c057811b001e0ae4036805a815f002c0038505015e02440f340af8016001c282838f03cd016e047800f801e016c005823301230e44191400f8016037402d800f061a024415e400f80161414007405b801603b406e8505071e016c0cb80ae80b7001c005838f00b608c4076812701ba141412f85f1184e0a72093c5050c09016e003850500160e3c0f584fc8017001c02d800b05660532005c655024e154c22e8007001613ec093824d0a0a04aa093c01b024e002c27d81c10f79049e32a812709b60232093c655001613ec0038505024e08c4126812b84c631e412341278016098c003850509f619240d9804b89f614142f682468017002c025850504c6069432a81bf006600fc196400b8016049c0bf8262824f098c0258655000e1a542f840c38a0a030a005c00b07ea15540258505024e087c182860504c5049e005850505d2012c19d82628017002c2828263034a012c1848656818719ec2d540818fce12b43f5404b8a0a13f4025826308de0c8a025c04b07ea0c1c005404b800e0b1c0ee82230095016e32a800700b60acc164814f01861aa413d405b83ee04b42968264800f016c282827d049206bc0da805f000e103c325808102f6007c095854302b1020613e8007049207f40da81af00be14141a38080800f09f4003816f0492016c159821b0496286c088812707ee0fec1b2421b8d5a001e0fe81cf000d01c662c821b00e2094213ec1cf08f607f612481b70376016c15981fc84af035c072802284932fd402d422f849e076413e4081834a317a02dc05b1836108a02dc05b0102154c218854a810308bc04084cf055508be5e682990102133c14384ad1019016e02d822f04ae30ac2a984c3059e09242764257839e0aac117836300b508be02d808118560b3c11784c309d5050e42884a710bd02de42684b31045016e158805b0aa602dc32581cf099e0ad205bc2b10286016c2a9800d0c96073c26780b709ae24ea0dec1cf0689050e1588143081a05ba0a1c1cf0562050c15540b78596095c02e828310b2210441a82b7037a209a02dc2d30562133c02d8907095a244a02dc05b095a02da169c2b1099e01742568bcc80db06bc03642cb859623fc289890a8597145428b899885630b2c0e782b109e60a0c25a886e8597020411181cf02c509f613e8860856f00d44248841077620d2158c1cf10be12ac3f642238aa6088a13ec4b10fd903fe07680fe8423084413e42ad84d60982155c62b0ded0aa60ba8328854b043413c40b18b4a272a055c3ef0161003e0078207015506f622d836f037907de5ef81f70a910a8e616827485430bd419140ef86e20f4c07480ee853f0b6c5a9410181ba03b4282802305d20402045c4ad01150a7601182fb040e31ba145c2b3029e055431e409b87b210aa025c425084e012c20582cd18e2026a140c4ad042212d41e3888084fb26ac258888681fb10341e786c680ef01dc07e4211896a12b4444410181da0842003c101000e271a137c26f0a3908ee5f68230844b08942974101895e12b44aa406f820201ba040c1cf010108ce6148230845708ac201421d87120872118c231096212bc2568872846308c444784b712a508c625984b510ed089625884b5138d076e62e81af0529056e02181db02b5087622a82250045086625384a5109d085e22f81ea841b00f408941f18076069427e81f108c206fa0fdc13504f1005600f801501e105860b0845083eb097c130803b17dd077620581dd084e012c04d8361066e029c00f815683bb0b2421241cf850e073c14c880e839f0ac40e784cf050e0a640ee41cf8a32129c02e407580ea22ec1e088bc836312ac254872e801b102c00641a3909a) (q (ReplayFast.packedGroup 6 0x2fd4122806500e6028400a819b04c6032400380a7896a222c44c88850126220a050c065002a028425a87ec814312d404fc2970e690116335804504e9026e00a8065094e1e3414b885e808b06fc168823d0089025625b804280e70194039408f8e260a3c3f0406f80de195415c815f0075022e047828d0115023e04787f28103020409a852481270f8c16b80ce8103020413b4065828a0f5c032846b052e1b02032c3d708d60192048cc170572097c32a84ff02ee076c27e824705ce05fa047c28f0e35022e14b873a81130a5c3a1407d80fa1fd2042c2970e7901f6147871c80f701ec14682970e9501ee110872a80f31c8c14787fa80ef30841ef852d0c6d01d629285210a5a18dc0fd826080df012c020826300db1a54030c5f1185e0aba025cc5d04a603ac06d804a80bf0a5c146872c80af015c14b828d0e7d015e38f828f0fed0106009803b80da179c1524017808207ba00ac015094e12d414c87e8802b015c059805f00ea01bc00b82b904be06bc32a803b0a0a01dc31e81f5002a087c069821d089a18fa00bc0b300de015c15c825f035e195401d850500fa1a4403a80b300c2005c283805f0002022c253829903ae021441e8b650e4901d602b80b3017201bc1f782a080df02cc02b800d08d6288a02fc05701660ae412f81af0caa00ec037405781660ae412f81af0caa015c06d80790076049202bc0b300be005c000807900ae01d40cc851901760fd4253855116a501e603d805f81660ae412f805f042602e403c840f066a0d2202fc0b30caa0ae412f81af0076146400380b9011201e4325840f00be0cd42ae859b0801022606b803b0a0a05a40c4817a80f311ac2538078810f001413c407780ee0a52042c2991061005615c825f035e195400a81f502460206617827880fb036c092407b896601a203cc299016d01d6068825f035e06d432a8189000218f400a81f5058a048c1d9841f057e01e201ac035052601d203cc3b90afd01c60b5882c80630a6c018406985360a6438c40618536018202ccc87041601643444067873e039a02cc3f1000d013e28780848093117c06c40438412083a01ec4fb0cfd00963f284b71039006e2678299007a11dc18180b4802f146400385de8017156c03e8128800f002c00380170a0a006c27a80248037005c003800b1836006c06d80eb00b6072c2f8403185321c82012c01b02ee09a40244017800e002c15d8017059200940a64017802e002c28280430036036c01881af009205d4103834a8063005c00d800b01d6036c01880071836314409383790be1012e62885f08087005c003800b1836012c2a9824d18f2006c06d85f1086a010c0d7816f012a05b4088841a809700c4511404381be00c600b80070016306c00d80db036606dc282813703e20434025401b84a6002a00bcc5d0017001c005801705660b240a78bf50ca6053413a81550342039402d8c84802f005c26d800b000e006c084850506f219fa00dc01709b6001c00b824d0aa6002c282801b0caa0ae4074825f036e31e413c81350266192c033401b800e005c126800b033e006c11c80928037001c0058017003600c434a824d18f209e40278275057e055c08f8553026a04ec09c832707720bbc277823f00f201c4021814302b61f4425387dc8087096402c815300860da4536809f14c5013e213804f03ba04e42294031800e01a400b824d033e002c6278031047101a6005800704c609e409980310655016614c805909e21474301822902a100c6003800b002e006c2828263019203a40b2825f0a6600c41dc81350cfe0db413b82bf0aa613bc11f806900e3000423d406988f60a6402cc15102a60e1c2ec85d70b6e181c16e8cc1031a2112018c19f084e013c053813f08a5006e00380170036002c1268c790061006e00b80070016093400d800704c6035c3478505063a051c0d6807a803718840e84017802e002c02c801b0caa06bc0da80d700b5006e00d801700b20704163400980d20022033c0e30651019610c81a280b7017c0794059802e097c15c81df003500a62b185a90295005e003800b005203bc0b48c21190a04242f78021017206a434d826304be14cc00b809b00b60194127818b076a313c02c814b0b520804112821105020f1c43e4065849e2d845ca8b7703c207fc040405b80520f740054029800e002c282802900b630bc0d0800504ee16ac082854902ea14b4194813504c1016e12f82b9003600a4003800b0a0a016c61781bb04ee0414081814706fe13f202dc00b007b098c017c68f030100a6003800b0a0a189413c803d026a04cc01782ed0052016c0d782a880b7001c13c8131026604d4074824f03b2013c15b805a80530bb40038279026604d40748275059a0454133825f03aa14cc15c824f01560adc5b08b9516da29240508028805f001c0058279007a04c4099813501d2133c127804f03b20adc117802f00b70a7c5ca403d8caa006c003800b04c600c63128505036606ec0a3807a801f00fc0f6400b800e002c00782c9006210c40334031801e001c159814f001600c405f803d01fe0a2a01ec2b3029a10c42a78119046e28b42958c6d09a100c6329800f801e136c01880070016003c01e8071036a016c03280f108620b12032c1cb0a0a0192038c08f007b002c007805b007a006a032c4f504fd00f6282845f0322) (ReplayFast.packedGroup 6 0x2e40d82c110c900260008422800f00040e7400386de143421083bb03de005c29d86130c2a185c2e985b90bd219441d38445005a045c18b80ac8003002400080110006117c0908472800700040088505001213d40018c87184202e431b80770566001c13640098002002c00485ef02d21882004c0110016133c00080e104be002429683d7000e18840e4804480130044000800b099e093c006825f17ea317400d8533001e001c04f800900fe004c01a847503f212ec266809516be2dc401b820314f5003e60b8000801b141413181b303760254069400b8002004400585ef02d204240108bf5017201dc0038c348017002c00783d70061002e0008011001e000c60d85ef02d2308401081a704c602e4127807700860bb460f80290401000e000800f182e00c2000c001033a0044007800307ae00c4003800b019203a402c83ef0656102c09e85768017004400183d7000e1414329826304c2195434a800b0d0a05fa005c52d014500165ff80068007000c0ce80008007004400180150006004400680d7000203940be80e90192002c02c800504f209d409a864f02c2122a002c0110006003400580230572097c002832b01d203241f7805880470044001800d01d20324007824f0016011c011803b04f1008e00880d7000203940e5805a801b0044001800d002b0514003400d8022195413186950006306c32980010016003400a827505a208f40358039007e08ea00ac0110006306c005800d04c60014013400d801e195460f8653001a12c412d400d809e2142005c1450007004400180010096003c04880308007003c0188bff001e004401880030016003415c80550c7a148406080bf0a5608aa006c03104d60652005c00100220a940e58505023609fa001c00f00220ab401840018022000460d8c5d04a6036c0304001802200342678023000e000c064800b03760054017800103e609cc06e80d7042e01a423882ef004a12dc07a402584de009201dc17903b100be00a8011001a002c0dd80030046133c13980d7013e00ec25b80a0804b0a640124015801a000c008800b0376005406b8272802b0c0c10b84708017000c008800d005e01040cd83070029000e0018011001a008c005403b896e209a005c4cf000e0194005808c8007004400680030282098a001c011001a008c003800307ea098c0dd8653007611bc1968c43000a0a8a01dc26300c2141401d400384c606ec0d983070005008e006802300320514020403b848e30bc0434023855a0042006c0110076001c01e802300921954064800d00b1011e4288001008d016600780590532272c4cb8983012626b202cc8391086214c049882c8093003c01d8c1f00920a6423d404989562132011c03d002200ec0038023181a066c07482610caa14b402480a7014501260078c1f00920a64027c7d11396265c05889ad0482170c0c68446809320e4421879510a6214440b884b084206341e082c100e500f6008803b000e008c00782ed007a195406480e9008e0a64155403d8076003c01e82990449011e41c885300e22142021c26317ea001c09a8c34807b1f9c258884e80770044011803b0caa0ae4040825e807701d4011c00f004600c60188851052e1e12011c50500de008c01d80dd00c217c412f81a90a5a085427e402384c619540364011807a00441f7805f001e149c02380231972077c22f8255061607940b381050a7e0522011c011007a149c0118043002200f429381e28047004401e8527001e011c02f83030045011e0e18588807b01f40084035811e0472011c1b908ed004601e83d7054e0a24044803d07ae0a9c031805f008e02640f4803500b2041402484730022136c0f28277009e0d4a008c089007a0f5c153805f03d2007c00882550045011e02385da807b017c0448255007901662d68590806b018c01a86330bb500f601e814500b1013e15f804e80b3015c252818280af02142d7403d81120a9c02b803d19720bbc5ff852500f60ee406a808b182e016450e84b9002d00f602b83db054e02242808079182e006402c808b17fe0dbc1dd807b084212fc29d801701f20bbc01e8470812b140427d84610129008e01181050bda189204ac2350045023e08585ed0c51022600781c30112003c2c44089801e051435b4087818a13f203ec055054d01e603c828d01110196181809d17d9017e007805f00ca070c043807c80cb017c00780650b12021e0b88094810b0a442c7407d853216d2039c50d07d50196350886c80bf05141eb83db0962017c047405980fa0a340424015842e11d2007c06500e6001c235800f0136005402c81c502d10056039800f0136005432a80b90572097c28282e907de0c940bc8086814f0684053401580ca005425140a78ab60722007c0730a0a003c32a82b904be06d40d780a70312026c05c86b302d1029e039800f0caa03240328007002a026c07484a713b2262c4cf80931365028614b8762813f027c3f6404597ea097c13a861b0d75003e0328073000e11ac05080ab001e321c61081690c6e0acc136400f80ca01cc0508c1b002a02ac0078007008a194c06480a6808b12d43d0888b11322214441843d10e1003e60d800708d6303407482610a6602bc0078044815f11ac25a87a1111622644428871058206340b9842107d60ee4102851e8157019403980a1000e)))) (q (q (ReplayFast.packedGroup 4 0x4600883ef003500462ad81d30021007e1418018803b148400640198002228c00c8907099e21bc255890e80330004253890e8007006c000800300320a5c40540198012000c000801f0012006400183c3003a10840c784450bc62f4c0f784b90325006600c800101510076004800317fe008200cc0010032000c00e8097021e0a5c1ff402180020a5c40a401d8006007400082971009007e14b8674803b000c000828f052e12dc25480fb099e1f8a00cc0090032000c14b8bff0002201c3c88815019a024c33a401980320022001c00900060f9c0008003182a1d6425680190ea5005e1e885248007000400d87510e9a00743ad8bff182e1d743a780030ea6129c3ab400388420dbc1dd8003088617942f185d317a60e141778cb90eaa0fe43ab400388d60eec00f801705de0d0465c80030ea9007e25c84d903261d6200ec5190011006e02a8008802b005460b847708e60c2c19081c7028e02f4131800c802b006c17c80150206305c006401b802a00cc13840158a02305c00a830300360c8401981bd003a014200dcc170012005400f801d0066305c0838053001a04bc12b852d03a61a9200ac01507ba041c0e38470802b305c004401380020172008c32b0022156c227853308a204f4130401180aa0032007c0c9030a19e2006c0010105) (ReplayFast.packedGroup 3 0x220a01ac007111500ce00388988063001c437402f800e209a016c007110900a6003885e803b133c0064019800a154c00e400385060a3400182990031000e29283f30005009e60d800880470a1408a8002802f005c004804d079e1494074800c80431e6c0c68848803f107403389a4801f007c0078008803f1294392400f87ae003c01187fe801f00044088027000220440108861003e211c1f985eb10c6305c41f800f035620ca007c2c300560f8c007848c804f0a14393402580020292011c00109c9007e0118727050a007a011c52710c200860008bcc803f0004408401b80ae096400f88608023004420585770035)) (q (ReplayFast.packedGroup 2 0x7c2558011008600a400c81870002133c0188037005a00d4019803d0055010e020801a80230104008801a8083129400f401d87ae007201ec18d007900a61eb800c803f000c0144007800e007a010c0070041006e003801a8017001c005403f800e058a01ec0070f4100ee00388488073001c4324037800e) (q (ReplayFast.packedGroup 1 0x303407480250072002c1b98ca107ca0ee40108243007500460208011000600fc00d801d002612cc01740118022004c253801e8023004400a82268023) (ReplayFast.packedGroup 0 0x8003004605140074001801a00140138011002e000400380090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18376 : (runProg 6 (evenMask 217) (s18376,get4 s18376 0) p18376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h79 h84 h89 h96 h99 h100 h104 h109 h116 h117 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s18376 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5086 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1079,Z6118,Z1079,Z1079⟩,(R (R u109 Z2342 109) u125 125),Z3858⟩,⟨⟨(R u7 Z305 7),Z5274,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1398 28),(R (R Z7020 u99 99) u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2652,Z4302⟩,⟨⟨Z517,Z5492,Z517,Z517⟩,⟨(R u100 Z1749 100),(R Z7288 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 (R u121 Z2996 121) 126),Z4722⟩,⟨⟨(R u7 Z723 7),Z5776,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7712 u99 99),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3422,(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5143 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1135 7),Z6731,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2407,Z3939⟩,⟨⟨(R u7 Z340 7),(R Z5323 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z7080 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2735,Z4415⟩,⟨⟨(R u28 Z552 28),Z5553,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1859 100),Z7392,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R (R Z3119 u92 92) u116 116) u123 123),(R Z4762 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5813 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2196,Z7795,Z2196,Z2196⟩,Z3550,Z4935⟩⟩,⟨⟨⟨Z88,(R Z5163 u84 84),Z88,Z88⟩,⟨(R u32 Z1193 32),(R Z6816 u116 116),(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2472,Z4062⟩,⟨⟨(R u65 Z422 65),(R Z5378 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1557 32),(R Z7183 u104 104),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2836,Z4594⟩,⟨⟨Z587,Z5715,Z587,Z587⟩,⟨(R u54 Z1936 54),(R Z7470 u99 99),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z3246,Z4793⟩,⟨⟨(R Z914 u84 84),(R Z5857 u117 117),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2248,(R Z7838 u116 116),Z2248,Z2248⟩,Z3647,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5190 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1337 u89 89) u92 92),Z6929,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,(R u121 Z2541 121),(R Z4162 u84 84)⟩,⟨⟨Z478,Z5406,Z478,Z478⟩,⟨(R u1 Z1666 1),Z7244,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2888,(R Z4679 u117 117)⟩,⟨⟨Z663,(R Z5748 u117 117),Z663,Z663⟩,⟨(R u71 Z2019 71),(R Z7562 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3326,Z4856⟩,⟨⟨(R u28 Z981 28),Z5962,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u100 Z2279 100),Z3757,(R Z5057 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5093 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1104,(R Z6150 u104 104),Z1104,Z1104⟩,(R (R u109 Z2347 109) u125 125),Z3866⟩,⟨⟨(R u71 Z321 71),Z5295,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1403 28),Z7033,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R (R (R Z2664 u99 99) u116 116) u123 123),Z4311⟩,⟨⟨Z529,Z5500,Z529,Z529⟩,⟨(R u100 Z1753 100),Z7294,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u57 Z3020 57),Z4740⟩,⟨⟨(R u32 Z770 32),(R Z5783 u117 117),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z2160 u58 58),(R Z7717 u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3428,Z4896⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5148 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),Z6749,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2432,(R Z3959 u117 117)⟩,⟨⟨(R u71 Z361 71),(R Z5336 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1476,(R Z7126 u116 116),Z1476,Z1476⟩,(R u62 (R u54 Z2780 54) 62),Z4562⟩,⟨⟨Z557,(R Z5568 u117 117),Z557,Z557⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z7438,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,(R u126 Z3200 126),(R Z4766 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5839 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2212,(R Z7809 u104 104),Z2212,Z2212⟩,Z3589,Z4959⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5176 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1212,(R Z6879 u116 116),Z1212,Z1212⟩,(R (R Z2480 u46 46) u64 64),Z4086⟩,⟨⟨Z440,Z5384,Z440,Z440⟩,⟨Z1592,Z7189,Z1592,Z1592⟩,Z2859,Z4610⟩,⟨⟨(R Z596 u92 92),Z5732,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7478,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R Z3259 u123 123) u125 125),Z4797⟩,⟨⟨Z942,Z5861,Z942,Z942⟩,⟨Z2255,(R Z7849 u116 116),Z2255,Z2255⟩,Z3689,Z5041⟩⟩,⟨⟨⟨Z270,Z5202,Z270,Z270⟩,⟨(R u28 Z1347 28),(R Z6941 u104 104),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2556 u117 117),Z4246⟩,⟨⟨Z482,(R Z5412 u117 117),Z482,Z482⟩,⟨(R u65 Z1695 65),(R Z7263 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2926 u116 116) u118 118),Z4691⟩,⟨⟨Z679,Z5754,Z679,Z679⟩,⟨(R Z2053 u36 36),(R Z7624 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3352,Z4862⟩,⟨⟨(R u28 Z988 28),Z6018,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u100 Z2283 100),Z3762,(R (R Z5069 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5099 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z6334,Z1110,Z1110⟩,(R u126 (R u109 Z2384 109) 126),Z3881⟩,⟨⟨(R u71 Z332 71),Z5301,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z7055,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2670,Z4350⟩,⟨⟨(R Z544 u79 79),(R Z5505 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1757,(R Z7302 u104 104),Z1757,Z1757⟩,(R u57 Z3031 57),(R Z4747 u117 117)⟩,⟨⟨Z780,Z5802,Z780,Z780⟩,⟨Z2171,(R (R Z7725 u104 104) u116 116),Z2171,Z2171⟩,Z3454,(R Z4906 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5153 u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),Z6780,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u109 Z2439 109),Z4010⟩,⟨⟨(R u71 Z366 71),Z5367,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z7156 u99 99) u116 116),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u62 (R u54 Z2787 54) 62),Z4570⟩,⟨⟨Z573,Z5574,Z573,Z573⟩,⟨(R Z1893 u45 45),Z7443,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u126 Z3206 126),Z4774⟩,⟨⟨Z897,(R Z5847 u117 117),Z897,Z897⟩,⟨(R Z2238 u123 123),(R Z7822 u99 99),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3595,Z4976⟩⟩,⟨⟨⟨Z162,(R Z5181 u84 84),Z162,Z162⟩,⟨(R (R Z1233 u84 84) u96 96),Z6906,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R Z2502 u104 104),Z4103⟩,⟨⟨Z459,Z5398,Z459,Z459⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7197 u104 104),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2874 u117 117),Z4654⟩,⟨⟨(R u109 Z632 109),(R Z5739 u117 117),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u7 Z1984 7),Z7483,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3291 126),Z4806⟩,⟨⟨(R Z966 u84 84),Z5866,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2271,Z3707,Z5045⟩⟩,⟨⟨⟨Z289,Z5233,Z289,Z289⟩,⟨Z1384,Z6976,Z1384,Z1384⟩,(R (R Z2607 u116 116) u118 118),Z4278⟩,⟨⟨Z488,Z5416,Z488,Z488⟩,⟨Z1729,(R Z7270 u116 116),Z1729,Z1729⟩,(R u57 Z2940 57),Z4702⟩,⟨⟨Z703,Z5768,Z703,Z703⟩,⟨(R u121 Z2112 121),Z7642,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3373,Z4866⟩,⟨⟨Z1054,Z6050,Z1054,Z1054⟩,Z2287,Z3809,(R Z5077 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5110 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u118 118),Z6690,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u126 Z2391 126),Z3886⟩,⟨⟨(R u7 Z336 7),Z5312,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z7073,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2677,Z4399⟩,⟨⟨Z548,Z5544,Z548,Z548⟩,⟨(R Z1787 u36 36),(R Z7341 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3071,(R Z4757 u84 84)⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5809,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z2186,(R Z7785 u116 116),Z2186,Z2186⟩,Z3471,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5159 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1172 71),(R Z6791 u116 116),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2454,Z4042⟩,⟨⟨(R u1 Z392 1),Z5372,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1544 126),Z7167,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2825,Z4578⟩,⟨⟨Z579,(R Z5581 u117 117),Z579,Z579⟩,⟨Z1924,(R Z7463 u104 104),Z1924,Z1924⟩,Z3231,Z4788⟩,⟨⟨Z909,Z5851,Z909,Z909⟩,⟨Z2242,(R (R Z7828 u99 99) u116 116),Z2242,Z2242⟩,Z3620,Z5010⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5185 u84 84),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1288,(R Z6915 u116 116),Z1288,Z1288⟩,Z2507,Z4111⟩,⟨⟨Z470,Z5402,Z470,Z470⟩,⟨(R u32 Z1614 32),(R Z7236 u116 116),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R u54 Z2881 54),Z4662⟩,⟨⟨Z652,(R Z5743 u117 117),Z652,Z652⟩,⟨(R u7 Z1993 7),(R Z7499 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3302 126),Z4810⟩,⟨⟨(R u28 Z975 28),(R Z5871 u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2275,Z3715,Z5049⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5266,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z6990 u116 116),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,Z2613,Z4291⟩,⟨⟨Z493,Z5428,Z493,Z493⟩,⟨(R u100 Z1741 100),(R Z7281 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u121 Z2952 121),(R Z4711 u117 117)⟩,⟨⟨(R u7 Z713 7),Z5772,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z7703 u116 116),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z3385,Z4884⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6082 u104 104),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u109 Z2326 109),Z3837,(R Z5082 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5087 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z6126,Z1082,Z1082⟩,(R (R u109 Z2344 109) u125 125),Z3859⟩,⟨⟨(R u7 Z314 7),Z5275,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z7027 u104 104),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R (R Z2660 u99 99) u116 116) u123 123),Z4303⟩,⟨⟨Z519,(R Z5495 u117 117),Z519,Z519⟩,⟨(R u100 Z1750 100),Z7289,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 (R u121 Z2997 121) 126),Z4726⟩,⟨⟨(R u7 Z725 7),Z5777,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2151,(R (R Z7713 u99 99) u104 104),Z2151,Z2151⟩,Z3424,Z4891⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5144 u84 84) u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1139 7),Z6732,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2423 u45 45),Z3947⟩,⟨⟨(R u7 Z341 7),Z5325,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7081,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2745 u61 61),Z4535⟩,⟨⟨Z553,(R Z5555 u117 117),Z553,Z553⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R Z7393 u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,(R (R Z3120 u92 92) u123 123),(R Z4763 u84 84)⟩,⟨⟨(R u65 Z843 65),Z5814,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2198,(R Z7796 u116 116),Z2198,Z2198⟩,Z3551,Z4946⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5172 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u32 Z1197 32),(R Z6837 u116 116),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2475 u46 46) u64 64),Z4067⟩,⟨⟨(R u65 Z424 65),Z5379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1560 32),Z7184,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2856,Z4602⟩,⟨⟨(R Z593 u92 92),Z5719,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1937,(R (R Z7472 u99 99) u116 116),Z1937,Z1937⟩,Z3247,Z4794⟩,⟨⟨Z926,(R Z5858 u117 117),Z926,Z926⟩,⟨Z2249,(R (R Z7844 u104 104) u116 116),Z2249,Z2249⟩,Z3649,Z5037⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5191 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1338 u89 89) u92 92),(R Z6930 u116 116),(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,(R u121 Z2542 121),(R Z4171 u84 84)⟩,⟨⟨Z479,Z5407,Z479,Z479⟩,⟨(R u1 Z1672 1),(R Z7246 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2897,Z4682⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5749 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u71 Z2023 71),(R Z7586 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3328,Z4857⟩,⟨⟨(R u28 Z984 28),Z5978,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2280,Z3758,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5095 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,Z6158,Z1105,Z1105⟩,(R u126 (R u109 Z2377 109) 126),Z3868⟩,⟨⟨(R u71 Z322 71),Z5296,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1404 28),Z7038,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2665 u99 99) u123 123),Z4330⟩,⟨⟨Z535,Z5501,Z535,Z535⟩,⟨(R u100 Z1754 100),Z7296,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u57 Z3021 57),Z4742⟩,⟨⟨Z771,(R Z5784 u117 117),Z771,Z771⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7718 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3430,(R Z4898 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5150 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),Z6760,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2433,Z3974⟩,⟨⟨(R u71 Z362 71),Z5337,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,(R Z7143 u116 116),Z1487,Z1487⟩,(R u62 (R u54 Z2781 54) 62),Z4563⟩,⟨⟨(R u28 Z558 28),Z5569,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R Z7439 u104 104),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,(R u126 Z3202 126),(R Z4767 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5840,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2219,Z7812,Z2219,Z2219⟩,Z3591,Z4972⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5178 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1224,Z6888,Z1224,Z1224⟩,Z2481,Z4093⟩,⟨⟨Z452,(R Z5386 u117 117),Z452,Z452⟩,⟨Z1594,Z7191,Z1594,Z1594⟩,Z2860,Z4614⟩,⟨⟨(R Z597 u92 92),(R Z5734 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1975 u118 118),(R Z7479 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3260 u123 123) u125 125),Z4798⟩,⟨⟨Z958,Z5862,Z958,Z958⟩,⟨Z2258,(R Z7851 u116 116),Z2258,Z2258⟩,Z3691,Z5042⟩⟩,⟨⟨⟨Z272,(R Z5204 u117 117),Z272,Z272⟩,⟨(R u28 Z1349 28),Z6942,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2560,Z4254⟩,⟨⟨Z483,(R Z5413 u117 117),Z483,Z483⟩,⟨(R u65 Z1703 65),Z7264,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),(R Z4695 u117 117)⟩,⟨⟨Z689,(R Z5757 u117 117),Z689,Z689⟩,⟨(R Z2055 u36 36),Z7627,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3353,Z4863⟩,⟨⟨(R u28 Z990 28),Z6030,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2284,Z3763,(R Z5070 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5100 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,Z6338,Z1114,Z1114⟩,(R u126 Z2386 126),Z3882⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z5307 u117 117),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u28 Z1409 28),Z7064,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2671,Z4362⟩,⟨⟨(R Z545 u79 79),Z5506,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1758,Z7303,Z1758,Z1758⟩,(R u57 Z3032 57),(R Z4751 u84 84)⟩,⟨⟨Z799,(R Z5803 u117 117),Z799,Z799⟩,⟨Z2175,(R Z7726 u104 104),Z2175,Z2175⟩,Z3455,(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5154 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z6784,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u109 Z2441 109),Z4014⟩,⟨⟨(R u71 Z368 71),(R Z5369 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u126 Z1533 126),(R Z7163 u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u62 (R u54 Z2789 54) 62),Z4571⟩,⟨⟨Z574,Z5575,Z574,Z574⟩,⟨(R u109 Z1899 109),(R Z7459 u116 116),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u126 Z3209 126),Z4775⟩,⟨⟨Z899,(R Z5848 u117 117),Z899,Z899⟩,⟨(R (R Z2239 u99 99) u123 123),(R (R Z7824 u99 99) u104 104),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,Z3596,Z5006⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5182 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6909,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R Z2504 u104 104),(R Z4106 u117 117)⟩,⟨⟨Z460,(R Z5399 u117 117),Z460,Z460⟩,⟨(R (R Z1604 u79 79) u96 96),Z7199,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R Z2875 u117 117),Z4655⟩,⟨⟨(R u109 Z635 109),Z5740,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u7 Z1986 7),(R Z7484 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3292 126),Z4807⟩,⟨⟨(R Z967 u84 84),Z5868,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2272,Z3708,Z5046⟩⟩,⟨⟨⟨Z290,Z5262,Z290,Z290⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6980 u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R (R Z2608 u116 116) u118 118),Z4286⟩,⟨⟨Z490,Z5417,Z490,Z490⟩,⟨(R Z1735 u36 36),(R (R Z7273 u99 99) u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u57 Z2947 57),Z4703⟩,⟨⟨Z704,Z5769,Z704,Z704⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z7671 u99 99) u116 116),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3375,Z4869⟩,⟨⟨(R Z1070 u69 69),Z6058,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u100 Z2288 100),Z3823,(R Z5078 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5113 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u118 118),Z6713,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u126 Z2393 126),Z3899⟩,⟨⟨(R u7 Z337 7),Z5316,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z7077 u104 104),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2679,Z4403⟩,⟨⟨(R u28 Z549 28),Z5545,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1788 u36 36),(R Z7348 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u28 Z3091 28),(R Z4758 u84 84)⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5810,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z2187,(R (R Z7789 u104 104) u116 116),Z2187,Z2187⟩,Z3498,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5160 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),Z6793,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2459,Z4046⟩,⟨⟨(R u1 Z398 1),Z5373,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1545 126),(R Z7168 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2826,Z4579⟩,⟨⟨Z581,(R Z5582 u117 117),Z581,Z581⟩,⟨Z1925,Z7464,Z1925,Z1925⟩,(R (R Z3232 u61 61) u64 64),Z4789⟩,⟨⟨Z910,Z5854,Z910,Z910⟩,⟨Z2243,(R (R Z7830 u99 99) u116 116),Z2243,Z2243⟩,Z3633,Z5015⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5186 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6919,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u57 Z2509 57),Z4114⟩,⟨⟨Z472,Z5403,Z472,Z472⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7240,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u54 Z2882 54),Z4666⟩,⟨⟨Z653,Z5744,Z653,Z653⟩,⟨(R u7 Z1995 7),(R Z7510 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3304 126),Z4811⟩,⟨⟨(R u28 Z978 28),Z5872,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u100 Z2276 100),Z3716,(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5268,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1393 u89 89) u123 123),Z6991,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,Z2619,Z4295⟩,⟨⟨Z503,Z5462,Z503,Z503⟩,⟨Z1743,(R (R Z7285 u104 104) u116 116),Z1743,Z1743⟩,(R u121 Z2961 121),(R Z4714 u117 117)⟩,⟨⟨(R u7 Z716 7),Z5773,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2123 121),Z7704,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386,(R Z4885 u117 117)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z6090,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u109 Z2330 109),Z3840,(R Z5083 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5091 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1088,Z6134,Z1088,Z1088⟩,(R (R u109 Z2345 109) u125 125),Z3861⟩,⟨⟨(R u7 Z317 7),Z5283,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R (R Z7029 u104 104) u116 116),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R (R Z2661 u116 116) u123 123),Z4306⟩,⟨⟨Z522,Z5496,Z522,Z522⟩,⟨(R u100 Z1751 100),(R Z7290 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 (R u121 Z2998 121) 126),Z4730⟩,⟨⟨Z758,(R Z5779 u117 117),Z758,Z758⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7714 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3425,Z4892⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5145 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z6733,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u109 Z2428 109),Z3951⟩,⟨⟨(R u7 Z343 7),Z5333,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z7116 u116 116),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u62 (R u54 Z2774 54) 62),Z4554⟩,⟨⟨(R u28 Z554 28),Z5566,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z7436,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,(R (R (R Z3121 u92 92) u116 116) u123 123),(R (R Z4764 u84 84) u117 117)⟩,⟨⟨(R u65 Z847 65),Z5816,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2207,(R (R Z7801 u99 99) u116 116),Z2207,Z2207⟩,Z3566,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5173 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z1200 32),(R Z6866 u99 99),(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2477 u46 46) u64 64),Z4082⟩,⟨⟨(R u65 Z428 65),Z5380,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,(R Z7186 u116 116),Z1566,Z1566⟩,Z2857,Z4603⟩,⟨⟨Z594,(R Z5721 u117 117),Z594,Z594⟩,⟨Z1957,(R Z7473 u99 99),Z1957,Z1957⟩,Z3257,(R Z4795 u117 117)⟩,⟨⟨Z938,(R Z5859 u117 117),Z938,Z938⟩,⟨Z2252,(R (R Z7846 u104 104) u116 116),Z2252,Z2252⟩,Z3651,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5192 u84 84),Z247,Z247⟩,⟨(R Z1340 u92 92),Z6933,(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u121 Z2547 121),(R Z4182 u84 84)⟩,⟨⟨Z480,(R Z5408 u117 117),Z480,Z480⟩,⟨(R u65 Z1692 65),Z7247,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2913,Z4683⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5750,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z2024 u99 99) u104 104),Z7602,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z3337,Z4859⟩,⟨⟨(R u28 Z985 28),Z5994,(R u28 Z985 28),(R u28 Z985 28)⟩,Z2281,Z3759,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5096 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1107,Z6166,Z1107,Z1107⟩,(R u126 (R u109 Z2380 109) 126),Z3875⟩,⟨⟨(R u71 Z328 71),(R Z5299 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z7049,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2667,Z4334⟩,⟨⟨(R Z540 u79 79),(R Z5503 u117 117),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1755,Z7299,Z1755,Z1755⟩,(R u57 Z3029 57),Z4745⟩,⟨⟨(R u32 Z774 32),(R Z5785 u117 117),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7721 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3451,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5151 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),Z6761,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2435,Z3986⟩,⟨⟨(R u71 Z363 71),Z5363,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7144,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u62 (R u54 Z2783 54) 62),Z4566⟩,⟨⟨(R u28 Z560 28),Z5571,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z7440,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u126 Z3203 126),Z4768⟩,⟨⟨(R Z859 u89 89),Z5841,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z2222,(R (R Z7818 u99 99) u104 104),Z2222,Z2222⟩,Z3593,Z4973⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5179 u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6897,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,Z2486,Z4098⟩,⟨⟨Z453,Z5388,Z453,Z453⟩,⟨Z1597,Z7193,Z1597,Z1597⟩,(R Z2872 u117 117),Z4618⟩,⟨⟨(R Z598 u92 92),Z5736,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7481 u104 104) u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z3261 u125 125),Z4803⟩,⟨⟨Z961,(R Z5863 u117 117),Z961,Z961⟩,Z2261,Z3694,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z285,Z5206,Z285,Z285⟩,⟨Z1358,(R Z6944 u116 116),Z1358,Z1358⟩,(R u54 Z2579 54),Z4259⟩,⟨⟨Z486,(R Z5414 u117 117),Z486,Z486⟩,⟨(R u65 Z1704 65),Z7266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2928 u104 104) u118 118),Z4698⟩,⟨⟨Z696,Z5758,Z696,Z696⟩,⟨Z2083,(R Z7628 u116 116),Z2083,Z2083⟩,Z3355,(R Z4864 u117 117)⟩,⟨⟨Z1023,Z6034,Z1023,Z1023⟩,(R u100 Z2285 100),Z3764,(R Z5071 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5101 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1119,(R Z6430 u104 104),Z1119,Z1119⟩,(R u126 Z2388 126),Z3883⟩,⟨⟨Z334,(R Z5308 u117 117),Z334,Z334⟩,⟨(R u28 Z1410 28),(R Z7066 u116 116),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2673,Z4366⟩,⟨⟨Z546,Z5507,Z546,Z546⟩,⟨Z1763,(R Z7305 u116 116),Z1763,Z1763⟩,(R u57 Z3033 57),(R Z4752 u84 84)⟩,⟨⟨Z802,Z5804,Z802,Z802⟩,⟨Z2183,(R Z7728 u116 116),Z2183,Z2183⟩,Z3456,(R Z4915 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5155 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),(R Z6786 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2444,Z4022⟩,⟨⟨Z387,Z5370,Z387,Z387⟩,⟨(R u126 Z1535 126),(R Z7164 u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4574 u117 117)⟩,⟨⟨Z576,(R Z5577 u117 117),Z576,Z576⟩,⟨(R u109 Z1902 109),Z7460,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126),Z4782⟩,⟨⟨Z907,(R Z5849 u117 117),Z907,Z907⟩,⟨(R (R Z2240 u99 99) u123 123),(R (R (R Z7825 u99 99) u104 104) u116 116),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,Z3613,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5183 u84 84) u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u57 Z1242 57),Z6911,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2505 u104 104),(R Z4107 u117 117)⟩,⟨⟨Z461,Z5400,Z461,Z461⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z7200 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2877 u117 117),(R Z4658 u117 117)⟩,⟨⟨(R u109 Z644 109),Z5741,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u7 Z1987 7),Z7485,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3293 126),Z4808⟩,⟨⟨(R u28 Z972 28),(R Z5869 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,(R u100 Z2273 100),Z3710,(R Z5047 u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5264 u117 117),Z292,Z292⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z6987 u104 104),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,(R Z2611 u118 118),Z4287⟩,⟨⟨Z491,Z5425,Z491,Z491⟩,⟨(R u100 Z1739 100),(R Z7274 u99 99),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4707⟩,⟨⟨(R u7 Z707 7),(R Z5770 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u121 Z2117 121),(R Z7676 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380,Z4873⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6066,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2291,Z3830,(R Z5079 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5138 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1128 u118 118),Z6715,(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u126 Z2394 126),Z3911⟩,⟨⟨(R u7 Z338 7),Z5320,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1414 28),Z7078,(R u28 Z1414 28),(R u28 Z1414 28)⟩,Z2681,(R Z4407 u117 117)⟩,⟨⟨Z550,(R Z5547 u117 117),Z550,Z550⟩,⟨(R Z1789 u36 36),(R (R Z7381 u99 99) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z3092 u58 58) u64 64),(R Z4759 u84 84)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5811 u117 117),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z2188,(R Z7790 u104 104),Z2188,Z2188⟩,Z3505,Z4931⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5161 u84 84) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R Z6804 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2461,Z4058⟩,⟨⟨(R u65 Z415 65),Z5375,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),Z7171,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2827,Z4582⟩,⟨⟨Z583,Z5711,Z583,Z583⟩,⟨Z1928,Z7465,Z1928,Z1928⟩,(R (R Z3233 u61 61) u64 64),Z4790⟩,⟨⟨(R Z911 u84 84),Z5855,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2245,(R (R Z7832 u99 99) u116 116),Z2245,Z2245⟩,Z3642,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5187 u84 84) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1331,(R Z6925 u99 99),Z1331,Z1331⟩,(R u57 Z2518 57),Z4115⟩,⟨⟨Z476,(R Z5404 u117 117),Z476,Z476⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z7241 u99 99),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2884,Z4675⟩,⟨⟨Z654,Z5745,Z654,Z654⟩,⟨(R u7 Z1996 7),(R Z7520 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3315 u96 96),Z4812⟩,⟨⟨(R u28 Z979 28),Z5954,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u100 Z2277 100),Z3719,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5271,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7016 u99 99),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2623,(R Z4298 u117 117)⟩,⟨⟨Z514,Z5466,Z514,Z514⟩,⟨Z1744,(R Z7286 u104 104),Z1744,Z1744⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125),(R Z4718 u117 117)⟩,⟨⟨(R u7 Z720 7),Z5774,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2125 121),(R Z7705 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3390,Z4887⟩,⟨⟨Z1076,Z6102,Z1076,Z1076⟩,(R u109 Z2334 109),Z3841,(R (R Z5084 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5092 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1103,(R Z6142 u99 99),Z1103,Z1103⟩,(R (R u109 Z2346 109) u125 125),Z3863⟩,⟨⟨(R u71 Z319 71),Z5292,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z7031,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R (R Z2663 u99 99) u116 116) u123 123),Z4310⟩,⟨⟨Z523,Z5497,Z523,Z523⟩,⟨(R u100 Z1752 100),(R Z7292 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u57 Z3019 57),(R Z4733 u84 84)⟩,⟨⟨(R u32 Z761 32),Z5780,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7716 u99 99) u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3427,Z4895⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5146 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),Z6744,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u109 Z2430 109),Z3955⟩,⟨⟨(R u7 Z344 7),Z5334,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z7119,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u62 (R u54 Z2777 54) 62),Z4561⟩,⟨⟨(R u28 Z556 28),Z5567,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R Z7437 u99 99),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,(R (R Z3123 u92 92) u116 116),(R Z4765 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5838,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2210,Z7807,Z2210,Z2210⟩,Z3583,Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5175 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1205,Z6878,Z1205,Z1205⟩,(R Z2479 u64 64),Z4083⟩,⟨⟨(R u65 Z431 65),Z5383,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1590,Z7187,Z1590,Z1590⟩,Z2858,(R Z4606 u117 117)⟩,⟨⟨(R Z595 u92 92),Z5723,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7474 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R (R Z3258 u123 123) u125 125),Z4796⟩,⟨⟨Z940,Z5860,Z940,Z940⟩,⟨Z2254,(R (R Z7848 u104 104) u116 116),Z2254,Z2254⟩,Z3670,Z5039⟩⟩,⟨⟨⟨Z268,Z5197,Z268,Z268⟩,⟨Z1341,Z6935,Z1341,Z1341⟩,(R u121 Z2548 121),Z4235⟩,⟨⟨Z481,Z5409,Z481,Z481⟩,⟨(R u65 Z1694 65),Z7262,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2925 u104 104) u116 116) u118 118),Z4686⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5752,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z2052 u36 36),Z7604,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3351,Z4861⟩,⟨⟨(R u28 Z987 28),(R Z6002 u99 99),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u100 Z2282 100),Z3760,(R Z5067 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5098 u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,(R Z6214 u104 104),Z1108,Z1108⟩,(R u126 (R u109 Z2382 109) 126),Z3880⟩,⟨⟨(R u71 Z329 71),Z5300,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7050,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2668,Z4342⟩,⟨⟨(R Z541 u79 79),(R Z5504 u117 117),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1756,Z7301,Z1756,Z1756⟩,(R u57 Z3030 57),Z4746⟩,⟨⟨(R u32 Z777 32),Z5800,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2166,Z7722,Z2166,Z2166⟩,Z3452,(R Z4905 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5152 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1163 71),Z6764,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u109 Z2438 109),Z3990⟩,⟨⟨(R u71 Z365 71),Z5364,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7155 u99 99),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u62 (R u54 Z2786 54) 62),Z4567⟩,⟨⟨(R u28 Z563 28),(R Z5573 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1871,(R Z7442 u116 116),Z1871,Z1871⟩,(R u126 Z3205 126),Z4773⟩,⟨⟨Z895,(R Z5843 u117 117),Z895,Z895⟩,⟨(R (R Z2236 u99 99) u123 123),(R (R Z7821 u99 99) u116 116),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,Z3594,(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5180 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6901,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R Z2501 u104 104),Z4099⟩,⟨⟨Z456,Z5397,Z456,Z456⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7195 u99 99),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R Z2873 u117 117),Z4650⟩,⟨⟨Z599,Z5738,Z599,Z599⟩,⟨(R u7 Z1981 7),(R Z7482 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3263 u123 123) u125 125),Z4804⟩,⟨⟨(R Z964 u84 84),(R Z5864 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,(R u100 Z2270 100),Z3696,Z5044⟩⟩,⟨⟨⟨Z286,Z5220,Z286,Z286⟩,⟨Z1361,(R Z6957 u116 116),Z1361,Z1361⟩,Z2596,Z4274⟩,⟨⟨Z487,Z5415,Z487,Z487⟩,⟨Z1712,(R Z7267 u104 104),Z1712,Z1712⟩,(R (R (R Z2930 u104 104) u116 116) u118 118),Z4699⟩,⟨⟨Z702,Z5759,Z702,Z702⟩,⟨(R u57 Z2086 57),(R Z7641 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3372,Z4865⟩,⟨⟨Z1051,Z6042,Z1051,Z1051⟩,(R u100 Z2286 100),Z3806,(R Z5073 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5109 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u118 118),(R Z6582 u104 104),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u126 Z2390 126),Z3885⟩,⟨⟨(R u7 Z335 7),Z5310,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7069,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2675,Z4383⟩,⟨⟨Z547,Z5508,Z547,Z547⟩,⟨Z1779,Z7306,Z1779,Z1779⟩,(R u57 Z3034 57),(R Z4753 u84 84)⟩,⟨⟨(R (R Z805 u79 79) u96 96),Z5805,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z2185,(R (R Z7780 u99 99) u116 116),Z2185,Z2185⟩,Z3458,(R Z4916 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5158 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1171 71),Z6790,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2452 u79 79),Z4031⟩,⟨⟨(R u1 Z389 1),Z5371,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1536 126),(R (R Z7165 u104 104) u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4575 u117 117)⟩,⟨⟨Z577,Z5578,Z577,Z577⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7461 u99 99),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3211,Z4784⟩,⟨⟨Z908,Z5850,Z908,Z908⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z7827 u99 99),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,Z3619,Z5009⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5184 u84 84),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u57 Z1248 57),(R Z6912 u104 104),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2506 u104 104),Z4110⟩,⟨⟨Z469,Z5401,Z469,Z469⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7201,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R u54 Z2879 54),(R Z4659 u117 117)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5742,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u7 Z1990 7),(R Z7488 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3301 126),(R Z4809 u117 117)⟩,⟨⟨Z973,(R Z5870 u117 117),Z973,Z973⟩,Z2274,Z3713,Z5048⟩⟩,⟨⟨⟨Z293,Z5265,Z293,Z293⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z6988,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,(R (R Z2612 u116 116) u118 118),Z4290⟩,⟨⟨Z492,(R Z5427 u117 117),Z492,Z492⟩,⟨(R u100 Z1740 100),(R (R Z7276 u99 99) u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u121 Z2951 121),(R Z4710 u117 117)⟩,⟨⟨(R u7 Z710 7),Z5771,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u121 Z2119 121),(R Z7683 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382,Z4874⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z6074 u99 99),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u109 Z2325 109),Z3833,(R Z5081 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5142 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,Z6716,Z1129,Z1129⟩,Z2401,Z3935⟩,⟨⟨(R u7 Z339 7),Z5321,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1418 28),Z7079,(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2684,Z4411⟩,⟨⟨Z551,Z5548,Z551,Z551⟩,⟨(R Z1790 u36 36),(R (R Z7390 u104 104) u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z3118 u116 116) u123 123),(R Z4761 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z5812 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2189,(R Z7792 u116 116),Z2189,Z2189⟩,Z3545,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5162 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z6807,Z1182,Z1182⟩,Z2463,Z4059⟩,⟨⟨(R u65 Z418 65),Z5376,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z7177,Z1553,Z1553⟩,Z2830,Z4586⟩,⟨⟨Z585,(R Z5713 u117 117),Z585,Z585⟩,⟨Z1931,(R (R Z7469 u99 99) u104 104),Z1931,Z1931⟩,(R (R Z3234 u61 61) u64 64),Z4792⟩,⟨⟨(R Z913 u84 84),Z5856,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2246,(R (R Z7835 u104 104) u116 116),Z2246,Z2246⟩,Z3645,(R Z5025 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5188 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1336 u89 89) u92 92),Z6928,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,(R u121 Z2535 121),(R Z4130 u84 84)⟩,⟨⟨Z477,Z5405,Z477,Z477⟩,⟨(R u1 Z1663 1),(R Z7243 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2885,(R Z4678 u117 117)⟩,⟨⟨Z657,(R Z5747 u117 117),Z657,Z657⟩,⟨(R u71 Z2018 71),Z7521,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318,Z4853⟩,⟨⟨Z980,Z5958,Z980,Z980⟩,Z2278,Z3722,Z5054⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5273 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1397 28),(R (R Z7017 u99 99) u104 104),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2632,(R Z4299 u117 117)⟩,⟨⟨Z515,Z5479,Z515,Z515⟩,⟨Z1746,Z7287,Z1746,Z1746⟩,(R u126 (R u121 Z2992 121) 126),(R Z4719 u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z5775 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z7707 u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3413,Z4889⟩,⟨⟨Z1077,Z6110,Z1077,Z1077⟩,(R u109 Z2339 109),Z3854,(R Z5085 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18376 ok18376)
