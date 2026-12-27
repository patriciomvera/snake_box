import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s22496 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (node (lf 16174686383) (lf 1117004866230616140) (lf 16174686383) (lf 16174686383)) (node (lf 136903762043081) (lf 5534689831825006821388) (lf 136903762043081) (lf 136903762043081)) (lf 3350935)) (node (node (lf 112710479093893) (lf 8264961094718503436332) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 123153758896224) (lf 16711622839) (lf 16711622839)) (node (lf 1603338648727093284) (lf 81368558338068) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3219847)) (node (node (lf 14564139145) (lf 8265105214304626065460) (lf 14564139145) (lf 14564139145)) (node (lf 125908377247941) (lf 1103472078591655956) (lf 125908377247941) (lf 125908377247941)) (node (lf 925801) (lf 7231871364596804927524) (lf 925801) (lf 925801)) (lf 963880280480464968)) (node (node (lf 1026919682631049378) (lf 1116994970223198266) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7584096329) (lf 1103500667370799146) (lf 7584096329) (lf 7584096329)) (lf 136905573990584) (lf 8855274910680699322396))) (node (node (node (lf 1597587) (lf 131954818023496) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 1026937271729553492) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 5682272791614206427148) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293521)) (node (node (lf 1695919) (lf 954857687458938924) (lf 1695919) (lf 1695919)) (node (lf 1548475) (lf 1117024657037197418) (lf 1548475) (lf 1548475)) (node (lf 135255904018658) (lf 7010555464011580047382) (lf 135255904018658) (lf 135255904018658)) (lf 12483387450)) (node (node (lf 981886983751221386) (lf 9150620987438333214772) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166964805) (lf 134700241584150) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 1071947978162110502) (lf 2023669) (lf 2023669)) (lf 117657073336406)) (node (node (lf 8486322024707295297670) (lf 963880278534307912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698569923) (lf 138001460822078) (lf 14698569923) (lf 14698569923)) (lf 991329) (lf 8855392004271011168284))) (node (node (node (lf 11074117765) (lf 136353804124246) (lf 11074117765) (lf 11074117765)) (node (lf 34638441930791) (lf 1026938371241181270) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008928926708973774) (lf 882782497342226444) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3318163)) (node (node (lf 14161240211) (lf 1116987273641803820) (lf 14161240211) (lf 14161240211)) (node (lf 12819341497) (lf 1130496974085505032) (lf 12819341497) (lf 12819341497)) (node (lf 108807751488355205487820872) (lf 1071939182069088278) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 16644104312)) (node (node (lf 516129) (lf 8265096208204882935862) (lf 516129) (lf 516129)) (node (lf 14497161352) (lf 134701180551200) (lf 14497161352) (lf 14497161352)) (node (lf 2040053) (lf 972878681561825336) (lf 2040053) (lf 2040053)) (lf 1117024658312331376)) (node (node (lf 1351106279510458404) (lf 9150620998433449492552) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775721031) (lf 134705073422430) (lf 52232775721031) (lf 52232775721031)) (lf 3522845) (lf 9150611967044938924060))) (node (node (node (lf 13490069641) (lf 136354877866086) (lf 13490069641) (lf 13490069641)) (node (lf 7010591510958326464662) (lf 1117012562409242714) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843416) (lf 7969876222341210996748) (lf 1843416) (lf 1843416)) (lf 3539307)) (node (node (lf 117108525670533) (lf 8412616116499787612212) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235375299) (lf 1103466580496564236) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 7010528444612839030810) (lf 62129856929895) (lf 62129856929895)) (lf 918834388870463542)) (node (node (lf 11476983971) (lf 1080963974583681078) (lf 11476983971) (lf 11476983971)) (node (lf 5167996997) (lf 1103503965503078436) (lf 5167996997) (lf 5167996997)) (node (lf 16712130743) (lf 999910174930747466) (lf 16712130743) (lf 16712130743)) (lf 10470015004)) (node (node (lf 8707709976289488437388) (lf 981896877409255500) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106603593) (lf 7231952413996934955016) (lf 48934106603593) (lf 48934106603593)) (lf 3326257) (lf 100067638165556)))) (node (node (node (node (lf 1106053) (lf 117660227125306) (lf 1106053) (lf 1106053)) (node (lf 16174686353) (lf 9150548947436481200212) (lf 16174686353) (lf 16174686353)) (node (lf 15101272277) (lf 6124985642184786214924) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 7526974222789667537028) (lf 837764097147093036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 2039993) (lf 1035953265735155812) (lf 2039993) (lf 2039993)) (node (lf 1099008066820260004) (lf 8191093040436098662420) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 10470121500)) (node (node (lf 118759605059720) (lf 8486484157588052852788) (lf 118759605059720) (lf 118759605059720)) (node (lf 7822338331541218279556) (lf 1130507970007253012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175186156) (lf 7453367401470543560740) (lf 16175186156) (lf 16175186156)) (lf 109960491778120)) (node (node (lf 1026919682631049348) (lf 1116994970625966138) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 184725470445640) (lf 1103500667773452336) (lf 184725470445640) (lf 184725470445640)) (lf 2056381) (lf 7896107269240841109532))) (node (node (node (lf 872488965) (lf 123158993305676) (lf 872488965) (lf 872488965)) (node (lf 1387139475112869924) (lf 116556689129556) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1126021967331868826) (lf 6051225687487578062860) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3424597)) (node (node (lf 11879456905) (lf 8265123224305089069100) (lf 11879456905) (lf 11879456905)) (node (lf 1548469) (lf 1130480481410842632) (lf 1548469) (lf 1548469)) (node (lf 135255904018598) (lf 8191183113528157863958) (lf 135255904018598) (lf 135255904018598)) (lf 14228185172)) (node (node (lf 15944730714125) (lf 9150666023434607001652) (lf 15944730714125) (lf 15944730714125)) (node (lf 4899528713) (lf 137999044313114) (lf 4899528713) (lf 4899528713)) (node (lf 2007219) (lf 8781532978078582079530) (lf 2007219) (lf 2007219)) (lf 119856096591962)) (node (node (lf 102816082665643) (lf 9150566955237920948296) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933972254741) (lf 1103512763743715396) (lf 48933972254741) (lf 48933972254741)) (lf 3318163) (lf 8855401011470265925660))) (node (node (node (lf 13221798021) (lf 14630764634) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855654) (lf 1080981566769725526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610177982670) (lf 7231862344203410636812) (lf 122610177982670) (lf 122610177982670)) (lf 3424613)) (node (node (lf 12147925139) (lf 1116987274044571692) (lf 12147925139) (lf 12147925139)) (node (lf 12752224440) (lf 1130507969201946632) (lf 12752224440) (lf 12752224440)) (node (lf 1630363545429098538) (lf 882790193923620890) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 900814492802809900)) (node (node (lf 778267) (lf 9150548930943806783542) (lf 778267) (lf 778267)) (node (lf 58829979607107) (lf 16844898336) (lf 58829979607107) (lf 58829979607107)) (node (lf 8523817079) (lf 909831585313407038) (lf 8523817079) (lf 8523817079)) (lf 94568469331996)) (node (node (lf 97318390292645) (lf 109959619362888) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215151174) (lf 630578719320277000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407) (lf 1116978477548781596))) (node (node (node (lf 1400971) (lf 1032298) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651826838) (lf 1117012562812010586) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 675621314945531924) (lf 7181492323) (lf 7181492323)) (lf 3359091)) (node (node (lf 12282159251) (lf 7822338320538517733428) (lf 12282159251) (lf 12282159251)) (node (lf 55530505183301) (lf 1103472078054785036) (lf 55530505183301) (lf 55530505183301)) (node (lf 1648386740367253606) (lf 8191183115727181119514) (lf 1648386740367253606) (lf 1648386740367253606)) (lf 1008906381418037302)) (node (node (lf 15235113123) (lf 918836587021303866) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 1130507971215212582) (lf 112713566560397) (lf 112713566560397)) (lf 1117028512710705334) (lf 774704906270769180)) (node (node (lf 16040468655) (lf 8855446073854818779212) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882121) (lf 7969876220142187741192) (lf 66526426882121) (lf 66526426882121)) (lf 3473717) (lf 119858847760436)))) (node (node (node (node (lf 1597573) (lf 12483280954) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 9150566961834990714964) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 7010429357724455305228) (lf 136904298930377) (lf 136904298930377)) (lf 3195211)) (node (node (lf 1187979) (lf 900814491930394668) (lf 1187979) (lf 1187979)) (node (lf 1414162721943142426) (lf 9150666049822886068324) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1892455) (lf 693636812966674454) (lf 1892455) (lf 1892455)) (lf 918820095219302428)) (node (node (lf 6107389979) (lf 8486511179185817124916) (lf 6107389979) (lf 6107389979)) (node (lf 8412670172896167501956) (lf 137998642249748) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175169712) (lf 8191264186018032074788) (lf 16175169712) (lf 16175169712)) (lf 981896878281670732)) (node (node (lf 1324114369164140578) (lf 918844283602698312) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6107619411) (lf 1130522266074546232) (lf 6107619411) (lf 6107619411)) (lf 137455329968316) (lf 900805695837372444))) (node (node (node (lf 1409392645) (lf 117661971955796) (lf 1409392645) (lf 1409392645)) (node (lf 101716973740197) (lf 8265123247394833252438) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 6789095450437302304780) (lf 1826911) (lf 1826911)) (lf 3359063)) (node (node (lf 10134659219) (lf 1008900881645305900) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 1130488177992351752) (lf 12685058205) (lf 12685058205)) (node (lf 57731273498697) (lf 8191210135125922136086) (lf 57731273498697) (lf 57731273498697)) (lf 14630871130)) (node (node (lf 1279039888305586188) (lf 9150485880549023481910) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 7047028805) (lf 1130500273828397082) (lf 7047028805) (lf 7047028805)) (node (lf 2023603) (lf 8191210149419573297200) (lf 2023603) (lf 2023603)) (lf 1117015861950873696)) (node (node (lf 837765199746654346) (lf 8855446071655795523656) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1531272257522401300) (lf 16442523718) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260681) (lf 981870489130188828))) (node (node (node (lf 1368199) (lf 131956428636256) (lf 1368199) (lf 1368199)) (node (lf 101717107859607) (lf 8855446081551400173658) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 6789167508031340363788) (lf 794719) (lf 794719)) (lf 3457383)) (node (node (lf 117110136283283) (lf 8486322028001467220020) (lf 117110136283283) (lf 117110136283283)) (node (lf 1597507) (lf 1130514566271811592) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 1071941381091754010) (lf 16175177957) (lf 16175177957)) (lf 94567329153068)) (node (node (lf 158336117121052) (lf 8412724203990356328502) (lf 158336117121052) (lf 158336117121052)) (node (lf 120410416455883) (lf 138003608223776) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800679) (lf 107759119417412) (lf 8523800679) (lf 8523800679)) (lf 112160655638556)) (node (node (lf 103915728511141) (lf 8265096220299510841420) (lf 103915728511141) (lf 103915728511141)) (node (lf 122609976631447) (lf 675614713043927048) (lf 122609976631447) (lf 122609976631447)) (lf 3375405) (lf 1116978477951549468))) (node (node (node (lf 1206988891270258692) (lf 7379508371979579588652) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 171527639580724) (lf 9150612004428334268512) (lf 171527639580724) (lf 171527639580724)) (node (lf 15504007363) (lf 7231817312605183361044) (lf 15504007363) (lf 15504007363)) (lf 3539315)) (node (node (lf 12416376981) (lf 918833287144243252) (lf 12416376981) (lf 12416376981)) (node (lf 125907571876035) (lf 1130507969470382092) (lf 125907571876035) (lf 125907571876035)) (node (lf 131957436235950) (lf 101162049536032) (lf 131957436235950) (lf 131957436235950)) (lf 100064887291958)) (node (node (lf 99517413499043) (lf 8855419042361449857082) (lf 99517413499043) (lf 99517413499043)) (node (lf 129756131049612) (lf 1130525563401519142) (lf 129756131049612) (lf 129756131049612)) (lf 8121032761) (lf 8412526031313100505116)) (node (node (lf 12819226791) (lf 1026932872340865100) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 999873890375745544) (lf 66526963769417) (lf 66526963769417)) (lf 3277113) (lf 12080463924)))) (node (node (node (node (lf 1204363) (lf 123158724870216) (lf 1204363) (lf 1204363)) (node (lf 12148170915) (lf 8855446078252865290324) (lf 12148170915) (lf 12148170915)) (node (lf 9150593986187843240136) (lf 7969660049559096819724) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3490125)) (node (node (lf 1433739) (lf 9150503889449974857772) (lf 1433739) (lf 1433739)) (node (lf 9224227824150620029098) (lf 126452293779558) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 61029808136231) (lf 82470351667222) (lf 61029808136231) (lf 61029808136231)) (lf 85771236130844)) (node (node (lf 837755303000948874) (lf 1008905281033994292) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1468229559387750471) (lf 1130496975025029142) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 811091) (lf 855775195645329446) (lf 811091) (lf 811091)) (lf 1008923973335646294)) (node (node (lf 819750800901554310) (lf 8855392028460266979400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916691) (lf 138001460543550) (lf 14295916691) (lf 14295916691)) (lf 1040505) (lf 8486421093999130017820))) (node (node (node (lf 10000343173) (lf 131955623329876) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759956) (lf 1008923971389489238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364451415) (lf 7969687071156861091852) (lf 69825364451415) (lf 69825364451415)) (lf 3391835)) (node (node (lf 10403111059) (lf 8486529189186280128556) (lf 10403111059) (lf 10403111059)) (node (lf 12819325111) (lf 1130493675550572552) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642341) (lf 82470351978518) (lf 66528037642341) (lf 66528037642341)) (lf 15436144742)) (node (node (lf 846763051944411276) (lf 8486421108292781178934) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7047028745) (lf 1130514567479771162) (lf 7047028745) (lf 7047028745)) (node (lf 1859795) (lf 882806686732550200) (lf 1859795) (lf 1859795)) (lf 126452897923174)) (node (node (lf 26941055131685) (lf 9150611991234194735176) (lf 26941055131685) (lf 26941055131685)) (node (lf 9002984002601856041108) (lf 1103503968992739416) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3277079) (lf 8855446047466539712540))) (node (node (node (lf 145140366778372) (lf 131956697071716) (lf 145140366778372) (lf 145140366778372)) (node (lf 100617327796375) (lf 1035947768177016922) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101313240) (lf 8191147079233580695564) (lf 15101313240) (lf 15101313240)) (lf 3391851)) (node (node (lf 12147925125) (lf 837768495193604148) (lf 12147925125) (lf 12147925125)) (node (lf 13624713411) (lf 137997836943368) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 8191102050933888303130) (lf 15906676909) (lf 15906676909)) (lf 1026919680147488820)) (node (node (lf 11208532131) (lf 1026920779055136822) (lf 11208532131) (lf 11208532131)) (node (lf 981897982156300426) (lf 1103486373316771876) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798647) (lf 999917870841004102) (lf 7986798647) (lf 7986798647)) (lf 125354795368476)) (node (node (lf 130303739076749) (lf 9150548943038434689100) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108004270019068054) (lf 74771488571400) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178801) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 8412526040109193527340) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 9150621011627589025888) (lf 12416639157) (lf 12416639157)) (node (lf 57731139018789) (lf 765693303332274196) (lf 57731139018789) (lf 57731139018789)) (lf 3449251)) (node (node (lf 14564139159) (lf 8412670159695316156468) (lf 14564139159) (lf 14564139159)) (node (lf 125907840344261) (lf 1103466581033435156) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974385) (lf 104460584468512) (lf 1974385) (lf 1974385)) (lf 1080966174479351866)) (node (node (lf 125906229502117) (lf 1035930175990972474) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040714443) (lf 1103489672254357546) (lf 16040714443) (lf 16040714443)) (lf 136905708437720) (lf 7527091322972686172188)) (node (node (lf 20401496108) (lf 1117004865827848268) (lf 20401496108) (lf 20401496108)) (node (lf 14564384981) (lf 8191327221019652587528) (lf 14564384981) (lf 14564384981)) (lf 3440955) (lf 116560447045686))))) (node (node (node (node (node (lf 548869) (lf 136351656640566) (lf 548869) (lf 548869)) (node (lf 11879686289) (lf 8265105231896812109908) (lf 11879686289) (lf 11879686289)) (node (lf 14564384969) (lf 5682263784414951669772) (lf 14564384969) (lf 14564384969)) (lf 3547567)) (node (node (lf 112711552835717) (lf 9150404810258172526636) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515701) (lf 9150666047623862812768) (lf 1515701) (lf 1515701)) (node (lf 125909316706469) (lf 972858889278324756) (lf 125909316706469) (lf 125909316706469)) (lf 3416479)) (node (node (lf 101165137297544) (lf 9150548929844295155764) (lf 101165137297544) (lf 101165137297544)) (node (lf 125907840311429) (lf 1130493676355878932) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584161841) (lf 765702103586127908) (lf 7584161841) (lf 7584161841)) (lf 981894679258415176)) (node (node (lf 1026915284114751620) (lf 102263037968442) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 184724396539976) (lf 1130525563669954602) (lf 184724396539976) (lf 184724396539976)) (lf 2056411) (lf 9150422815860589019164))) (node (node (node (lf 1597603) (lf 136352864600136) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 1035944470984310868) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 6051207673089068548108) (lf 122610245001371) (lf 122610245001371)) (lf 3342673)) (node (node (lf 927837190414745734) (lf 8412679162496524402732) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12685107381) (lf 131949851967594) (lf 12685107381) (lf 12685107381)) (node (lf 1108016365720846502) (lf 8191147084731138834454) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 13422878792)) (node (node (lf 1286173) (lf 1035926878798266420) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 137998776467478) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 792726999885283370) (lf 2056437) (lf 2056437)) (lf 1008926172627337306)) (node (node (lf 1400875) (lf 8855401035659521736776) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 134703328313412) (lf 14698569875) (lf 14698569875)) (lf 925793) (lf 9150539909450900865052))) (node (node (node (lf 13221601413) (lf 14362329174) (lf 13221601413) (lf 13221601413)) (node (lf 34638441930775) (lf 1080981565830152278) (lf 34638441930775) (lf 34638441930775)) (node (lf 123160269373654) (lf 76970511826956) (lf 123160269373654) (lf 123160269373654)) (lf 3514795)) (node (node (lf 1220629) (lf 94566456573996) (lf 1220629) (lf 1220629)) (node (lf 12819341489) (lf 1130500272620437512) (lf 12819341489) (lf 12819341489)) (node (lf 13282196226605860044900) (lf 765696601867157530) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 16644137080)) (node (node (lf 778273) (lf 9150539923744552026166) (lf 778273) (lf 778273)) (node (lf 118760746287240) (lf 137999849668640) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007269) (lf 8781623057767711047736) (lf 2007269) (lf 2007269)) (lf 131950724497520)) (node (node (lf 1351106279510458380) (lf 1035937873914544200) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775720983) (lf 5460866824533992112136) (lf 52232775720983) (lf 52232775720983)) (lf 3211553) (lf 1026906485403975708))) (node (node (node (lf 900799099506311300) (lf 15436071014) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 9076653869361651925158) (lf 119855224012890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 8191237151226128269324) (lf 1859683) (lf 1859683)) (lf 3162479)) (node (node (lf 117110136348821) (lf 900818888634728500) (lf 117110136348821) (lf 117110136348821)) (node (lf 1017928978064244931) (lf 1130488178260787212) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 69826572574827) (lf 7453250302382673575962) (lf 69826572574827) (lf 69826572574827)) (lf 963870385144250422)) (node (node (lf 12013854883) (lf 9150485882748046737466) (lf 12013854883) (lf 12013854883)) (node (lf 5167996941) (lf 134701181108260) (lf 5167996941) (lf 5167996941)) (lf 16577781975) (lf 8412490002516081475612)) (node (node (lf 11879702699) (lf 8412724216084984234060) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 828737102924939272) (lf 66526426882133) (lf 66526426882133)) (lf 3375413) (lf 109963242962996)))) (node (node (node (node (lf 1138821) (lf 123157785346106) (lf 1138821) (lf 1138821)) (node (lf 1080961229026328720) (lf 963886876946251860) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762026697) (lf 6272559594774731063308) (lf 136903762026697) (lf 136903762026697)) (lf 3260743)) (node (node (lf 7527046280383705464964) (lf 7527172396562072010796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638576050203) (lf 1080989262411546724) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099004218327990436) (lf 828743699994705940) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 819740903148535836)) (node (node (lf 118759605043336) (lf 9150566944242804670516) (lf 118759605043336) (lf 118759605043336)) (node (lf 8412634141899923931268) (lf 1103500665894404116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507124990128) (lf 8191237164420267802660) (lf 132507124990128) (lf 132507124990128)) (lf 1117002667811340360)) (node (node (lf 1368103) (lf 8265060189303468556360) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1130525564072607792) (lf 1728595) (lf 1728595)) (lf 2007277) (lf 8265042150715703230492))) (node (node (node (lf 1409359877) (lf 125358016593996) (lf 1409359877) (lf 1409359877)) (node (lf 1387139475112869908) (lf 9150666041026793046100) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1126021967331803290) (lf 6125012663782550487052) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3473749)) (node (node (lf 96766755176584) (lf 9150566939844758159404) (lf 96766755176584) (lf 96766755176584)) (node (lf 1548461) (lf 1130484879457419272) (lf 1548461) (lf 1548461)) (node (lf 1108016365720846502) (lf 828744801788035094) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 14228217940)) (node (node (lf 18143888187405) (lf 1080962875072053300) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166964745) (lf 1130493676758532122) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056439) (lf 93465468256298) (lf 2056439) (lf 2056439)) (lf 1035951068658057312)) (node (node (lf 102815948431523) (lf 981894678385999944) (lf 102815948431523) (lf 102815948431523)) (node (lf 1531272257522516036) (lf 138002265882694) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3383707) (lf 9150548916650155622428))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101717107957927) (lf 1117010363788755030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 8191093036038052151308) (lf 1843297) (lf 1843297)) (lf 3457381)) (node (node (lf 14295408787) (lf 7527091336166825705524) (lf 14295408787) (lf 14295408787)) (node (lf 12752224432) (lf 1103489669972656136) (lf 12752224432) (lf 12752224432)) (node (lf 1630363545428901930) (lf 84667093221402) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1035922481624170540)) (node (node (lf 516119) (lf 8265123229802647207990) (lf 516119) (lf 516119)) (node (lf 1486237360156401730) (lf 138002265882656) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 8121147495) (lf 972881980096708670) (lf 8121147495) (lf 8121147495)) (lf 98966515908636)) (node (node (lf 97318390292621) (lf 9150666034429723279432) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511405016791359471638) (lf 5682263782215928414216) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227943) (lf 85770363551772))) (node (node (node (lf 1663115) (lf 136355548954736) (lf 1663115) (lf 1663115)) (node (lf 9076653868811560468630) (lf 8486529217773582450784) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 6272586620770541846548) (lf 15504023779) (lf 15504023779)) (lf 3424627)) (node (node (lf 14429905047) (lf 8265060178308352278580) (lf 14429905047) (lf 14429905047)) (node (lf 55531042054213) (lf 1130494775330652172) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192058063) (lf 972862188887408666) (lf 132507192058063) (lf 132507192058063)) (lf 100064887128118)) (node (node (lf 8338730055520019054755) (lf 8855392020763685584954) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130305886871693) (lf 1103489671985922086) (lf 130305886871693) (lf 130305886871693)) (lf 2039929) (lf 6715425576528734748700)) (node (node (lf 11745452199) (lf 9150593979034708475980) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332425) (lf 882780300735184904) (lf 53332287332425) (lf 53332287332425)) (lf 3506485) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 112163608428616) (lf 1204359) (lf 1204359)) (node (lf 3959873587) (lf 981901275455766612) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 7231790286609372577804) (lf 15101272265) (lf 15101272265)) (lf 3375437)) (node (node (lf 1187975) (lf 8265060173910305767468) (lf 1187975) (lf 1187975)) (node (lf 105015911276699) (lf 1080989263351119972) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616135) (lf 8781343815899115896854) (lf 61029942616135) (lf 61029942616135)) (lf 1008892087766876188)) (node (node (lf 120407060603027) (lf 1008905279691817012) (lf 120407060603027) (lf 120407060603027)) (node (lf 56630687899719) (lf 1130488178931875862) (lf 56630687899719) (lf 56630687899719)) (node (lf 974947) (lf 7010528451209908797478) (lf 974947) (lf 974947)) (lf 1117004867103031372)) (node (node (lf 161635054829607) (lf 7896161336625625464904) (lf 161635054829607) (lf 161635054829607)) (node (lf 14430150867) (lf 134702523285560) (lf 14430150867) (lf 14430150867)) (lf 8523735135) (lf 7896125283639350624284))) (node (node (node (lf 2483134469) (lf 123159530176596) (lf 2483134469) (lf 2483134469)) (node (lf 99517816152213) (lf 9150566962934502342742) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 7010456379322219577356) (lf 53332690034775) (lf 53332690034775)) (lf 3424599)) (node (node (lf 10403094675) (lf 8855446056262632734764) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 134699301470216) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642343) (lf 855766399552307222) (lf 66528037642343) (lf 66528037642343)) (lf 15033491552)) (node (node (lf 86322065875085) (lf 900819989488533558) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899512329) (lf 1130504671874973722) (lf 4899512329) (lf 4899512329)) (node (lf 2056419) (lf 8781505959779352690736) (lf 2056419) (lf 2056419)) (lf 1117015862219309152)) (node (node (lf 837764100167843978) (lf 9150593976835685220424) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 117112149942421) (lf 138004682096710) (lf 117112149942421) (lf 117112149942421)) (lf 3326217) (lf 8412724189696705167388))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (node (lf 135802102669479) (lf 9150593986731289870426) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338081) (lf 7010528436916257636364) (lf 6510338081) (lf 6510338081)) (lf 3228009)) (node (node (lf 10537312389) (lf 9150404814656219037748) (lf 10537312389) (lf 10537312389)) (node (lf 4765294659) (lf 1130522262853320712) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 6272631660065350516762) (lf 16175177933) (lf 16175177933)) (lf 918833289358835764)) (node (node (lf 1335331) (lf 8855446061760190873654) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 16442523680) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800663) (lf 7969903274725300846660) (lf 8523800663) (lf 8523800663)) (lf 116558702215196)) (node (node (lf 97318390243469) (lf 9150539935839179931724) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068439) (lf 675614715594063880) (lf 135804653068439) (lf 135804653068439)) (lf 3440941) (lf 98967589650476))) (node (node (node (lf 1207006483456303108) (lf 7527082324569524437036) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1405189058262908980) (lf 1026943868799320160) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15504007331) (lf 693635711173345300) (lf 15504007331) (lf 15504007331)) (lf 3252619)) (node (node (lf 14563860629) (lf 9150503893848021368884) (lf 14563860629) (lf 14563860629)) (node (lf 125907840311491) (lf 137998105100300) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080995317645164718) (lf 1071957873766367264) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 900822189384204346)) (node (node (lf 125905692565667) (lf 981886981804605498) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062962225558880396) (lf 137999850209318) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8120901689) (lf 8486313007608072929308)) (node (node (lf 16040452263) (lf 9150611993433217990732) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 74773770584072) (lf 123709622509781) (lf 123709622509781)) (lf 3326265) (lf 131953475846196)))) (node (node (node (node (lf 1335435) (lf 125357748158536) (lf 1335435) (lf 1335435)) (node (lf 12148170899) (lf 9150593983432754987092) (lf 12148170899) (lf 12148170899)) (node (lf 1794139) (lf 8191020978444014092300) (lf 1794139) (lf 1794139)) (lf 3539277)) (node (node (lf 1695883) (lf 918828890439909420) (lf 1695883) (lf 1695883)) (node (lf 9224227824150620029082) (lf 9150666050922397696102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214755541699262988326) (lf 1071939182068498454) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 12080734260)) (node (node (lf 981870491076804746) (lf 8486529193584326639668) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1468229559387742274) (lf 1130507970141470742) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 811059) (lf 8781505954281794551846) (lf 811059) (lf 811059)) (lf 1008923973604081750)) (node (node (lf 1035923583015338118) (lf 9150539933640156676168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698602707) (lf 1130514569895690302) (lf 14698602707) (lf 14698602707)) (lf 1040497) (lf 9150503880653881835548))) (node (node (node (lf 11074084997) (lf 136353669906516) (lf 11074084997) (lf 11074084997)) (node (lf 9002857884217955877012) (lf 8855446079352376918102) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025195735) (lf 765688905285763084) (lf 123710025195735) (lf 123710025195735)) (lf 3440987)) (node (node (lf 12013723795) (lf 9150611975841031946284) (lf 12013723795) (lf 12013723795)) (node (lf 12819325103) (lf 1103473177297993736) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227529) (lf 909809595080851478) (lf 62129454227529) (lf 62129454227529)) (lf 15436177510)) (node (node (lf 103364630315148) (lf 918834386655871030) (lf 103364630315148) (lf 103364630315148)) (node (lf 119310502109321) (lf 1130525562596212762) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859763) (lf 999900278654812216) (lf 1859763) (lf 1859763)) (lf 131950724382826)) (node (node (lf 26941055131661) (lf 1026930674659786824) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098995421161226388) (lf 134704670769240) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326231) (lf 9150593952646429409308))) (node (node (node (lf 145140366778372) (lf 136354743648356) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015642742935) (lf 8855473103149164445786) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101313240) (lf 792710507210866700) (lf 15101313240) (lf 15101313240)) (lf 3441003)) (node (node (lf 14295408773) (lf 7527172400960118521908) (lf 14295408773) (lf 14295408773)) (node (lf 14161584323) (lf 1130534357481406472) (lf 14161584323) (lf 14161584323)) (node (lf 15906480301) (lf 747682207518474266) (lf 15906480301) (lf 15906480301)) (lf 98965107064884)) (node (node (lf 11476967587) (lf 1035927976967716918) (lf 11476967587) (lf 11476967587)) (node (lf 981896882577490058) (lf 1103489671851704356) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986667575) (lf 118754235842630) (lf 7986667575) (lf 7986667575)) (lf 126454307012636)) (node (node (lf 8707709976289488486564) (lf 963882478899740748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108007568553951382) (lf 74773770272776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211569) (lf 11543593004))) (node (node (node (lf 112710479126669) (lf 8486313016404165951532) (lf 112710479126669) (lf 112710479126669)) (node (lf 136901614297269) (lf 1035951068054077536) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603338648727339076) (lf 828743699054985236) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3473785)) (node (node (lf 12416360585) (lf 954862084163272756) (lf 12416360585) (lf 12416360585)) (node (lf 112713432342661) (lf 1130488178797658132) (lf 112713432342661) (lf 112713432342661)) (node (lf 7584211049) (lf 107759119400992) (lf 7584211049) (lf 7584211049)) (lf 1116994971498381370)) (node (node (lf 125905692565637) (lf 8855473085556978401338) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040845519) (lf 134701583482922) (lf 16040845519) (lf 16040845519)) (lf 136905708437688) (lf 8486322014807327686684)) (node (node (lf 167133284016172) (lf 112158642618444) (lf 167133284016172) (lf 167133284016172)) (node (lf 123709622509769) (lf 972852293282758664) (lf 123709622509769) (lf 123709622509769)) (lf 3473723) (lf 117659958689846))))) (node (node (node (node (node (lf 548899) (lf 12214845494) (lf 548899) (lf 548899)) (node (lf 16174686381) (lf 963886875604074580) (lf 16174686381) (lf 16174686381)) (node (lf 16711885015) (lf 666609712812425228) (lf 16711885015) (lf 16711885015)) (lf 3162439)) (node (node (lf 112711552966797) (lf 819749698637578284) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 1080987064327864416) (lf 16711622837) (lf 16711622837)) (node (lf 130307497435301) (lf 7231862348601457147924) (lf 130307497435301) (lf 130307497435301)) (lf 3383707)) (node (node (lf 118757323341960) (lf 963869284760207412) (lf 118757323341960) (lf 118757323341960)) (node (lf 125908377182341) (lf 1103478675661520916) (lf 125908377182341) (lf 125908377182341)) (node (lf 925745) (lf 792723701350400036) (lf 925745) (lf 925745)) (lf 1008916276754251848)) (node (node (lf 1026919682161262724) (lf 9150666026733141884986) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 184725470281800) (lf 1130507971886301232) (lf 184725470281800) (lf 184725470281800)) (lf 2056379) (lf 837755301054070812))) (node (node (node (lf 7158066364012550996100) (lf 13422805064) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 1080980466318524500) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 6272568601973985820684) (lf 120410684874907) (lf 120410684874907)) (lf 3375445)) (node (node (lf 9731940489) (lf 9150548925446248644652) (lf 9731940489) (lf 9731940489)) (node (lf 12685107373) (lf 136347898544234) (lf 12685107373) (lf 12685107373)) (node (lf 130857387704486) (lf 792716004769005590) (lf 130857387704486) (lf 130857387704486)) (lf 13422911560)) (node (node (lf 18143888236565) (lf 1116991671688314932) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286983) (lf 1130534358420930582) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 7010591503803715354666) (lf 2007267) (lf 2007267)) (lf 119856096428122)) (node (node (lf 58827831877675) (lf 9150548940839411433544) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 134703328591940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3187075) (lf 954848891365916700))) (node (node (node (lf 11074183301) (lf 123159932829786) (lf 11074183301) (lf 11074183301)) (node (lf 31339772698647) (lf 1117010363385987158) (lf 31339772698647) (lf 31339772698647)) (node (lf 123160269373646) (lf 972854491231813644) (lf 123160269373646) (lf 123160269373646)) (lf 3375461)) (node (node (lf 46732801187861) (lf 9150666019036560490540) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819308721) (lf 1130504670667014152) (lf 12819308721) (lf 12819308721)) (node (lf 61030076604459) (lf 828746997589868570) (lf 61030076604459) (lf 61030076604459)) (lf 1138814)) (node (node (lf 221207) (lf 954863185017077814) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 138000118136864) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 8781650079365475319864) (lf 2007253) (lf 2007253)) (lf 136348502573176)) (node (node (lf 1351104630041640972) (lf 1080973869248757832) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 5682227753418909384712) (lf 48934106488855) (lf 48934106488855)) (lf 3244321) (lf 8855473069064303984668))) (node (node (node (lf 1155211) (lf 16107044970) (lf 1155211) (lf 1155211)) (node (lf 9076653869361651925142) (lf 9150666044325327929434) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 882782499758440460) (lf 6913040483) (lf 6913040483)) (lf 3285391)) (node (node (lf 7822230220957683957892) (lf 9150485879449511854132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1613893) (lf 134699569905676) (lf 1613893) (lf 1613893)) (node (lf 69826572574823) (lf 7969759136447480545306) (lf 69826572574823) (lf 69826572574823)) (lf 981884783653765174)) (node (node (lf 15235080355) (lf 8486421110491804434490) (lf 15235080355) (lf 15235080355)) (node (lf 1495237412451287052) (lf 1130496976098770982) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16577781943) (lf 8486276978811053899804)) (node (node (lf 11879702695) (lf 8486511192379956658252) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 828737105206640648) (lf 53332287348809) (lf 53332287348809)) (lf 3391797) (lf 112162266251316)))) (node (node (node (node (lf 1204357) (lf 12483117114) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 8265123246295321624660) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 6493920523659648335884) (lf 14564368585) (lf 14564368585)) (lf 3293511)) (node (node (lf 7527046286980976582794) (lf 8412616112101741101100) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1414164371814629418) (lf 1117018059967381604) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9003074083391570215076) (lf 6272586621870053474326) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 819740903416971292)) (node (node (lf 1269787) (lf 981883683269722164) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 1103503964429336596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507124990128) (lf 882795693897973796) (lf 132507124990128) (lf 132507124990128)) (lf 109960223506504)) (node (node (lf 161631833481250) (lf 8486421118188385828936) (lf 161631833481250) (lf 161631833481250)) (node (lf 5839167571) (lf 134701986414640) (lf 5839167571) (lf 5839167571)) (lf 2007229) (lf 8855337961075482624028))) (node (node (node (lf 2483101701) (lf 136353133035596) (lf 2483101701) (lf 2483101701)) (node (lf 1387137825643986964) (lf 1080980467258097748) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126020317460381850) (lf 6272586616372495335436) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490133)) (node (node (lf 1204243) (lf 981879285223211052) (lf 1204243) (lf 1204243)) (node (lf 1548445) (lf 1103464381204840456) (lf 1548445) (lf 1548445)) (node (lf 62129454243941) (lf 8781478923887937257494) (lf 62129454243941) (lf 62129454243941)) (lf 14362402902)) (node (node (lf 1279039888305635348) (lf 1116991672091082804) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57729259986953) (lf 1130494776270176282) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023651) (lf 972870984980430890) (lf 2023651) (lf 2023651)) (lf 123154631311456)) (node (node (lf 102816082649251) (lf 8412724213885960978504) (lf 102816082649251) (lf 102816082649251)) (node (lf 1531272257522515988) (lf 134704670638150) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178761) (lf 8486484144393913319452))) (node (node (node (lf 1122439) (lf 126458870415456) (lf 1122439) (lf 1122439)) (node (lf 105015777091751) (lf 8412724223781565628506) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338137) (lf 738667311682322444) (lf 6510338137) (lf 6510338137)) (lf 3506533)) (node (node (lf 99516339626131) (lf 8264961099116549947444) (lf 99516339626131) (lf 99516339626131)) (node (lf 12752191664) (lf 1130511267736879112) (lf 12752191664) (lf 12752191664)) (node (lf 1630361895557480490) (lf 972862187813208090) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 94567328989228)) (node (node (lf 778263) (lf 8486484158687564480566) (lf 778263) (lf 778263)) (node (lf 1486246157188948034) (lf 134704670638112) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 8121147479) (lf 8781650082664010203198) (lf 8121147479) (lf 8121147479)) (lf 100066027552796)) (node (node (lf 95119232770189) (lf 1080973870188331080) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653084887) (lf 666607513789169672) (lf 135804653084887) (lf 135804653084887)) (lf 3260711) (lf 9150666010240467468316))) (node (node (node (lf 1155085) (lf 16107159664) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 1026943867457142880) (lf 1515577) (lf 1515577)) (node (lf 15369789635) (lf 6789095454835348815892) (lf 15369789635) (lf 15369789635)) (lf 3473779)) (node (node (lf 963870385950048390) (lf 8412634130898297126964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 1130496974353940492) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192058031) (lf 765702099425329184) (lf 132507192058031) (lf 132507192058031)) (lf 1116992772475125814)) (node (node (lf 1351717) (lf 954865384040333370) (lf 1351717) (lf 1351717)) (node (lf 129756131049668) (lf 1130514568285077542) (lf 129756131049668) (lf 129756131049668)) (lf 8121147481) (lf 7527082315773431414812)) (node (node (lf 12819226795) (lf 1008918475173527628) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 909801896486158344) (lf 66526963769429) (lf 66526963769429)) (lf 3522869) (lf 125356405981236)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (node (lf 12282405043) (lf 8412724220483030745172) (lf 12282405043) (lf 12282405043)) (node (lf 16711950553) (lf 666609715362562060) (lf 16711950553) (lf 16711950553)) (lf 3440973)) (node (node (lf 1433745) (lf 8412634126500250615852) (lf 1433745) (lf 1433745)) (node (lf 105015911211163) (lf 1117018060370149476) (lf 105015911211163) (lf 105015911211163)) (node (lf 61029942616103) (lf 792716001010778134) (lf 61029942616103) (lf 61029942616103)) (lf 85771235967004)) (node (node (lf 120409073885339) (lf 8855446060660679245876) (lf 120409073885339) (lf 120409073885339)) (node (lf 1468220762355195970) (lf 137998775877654) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 974931) (lf 765703203097755686) (lf 974931) (lf 974931)) (lf 112159515197516)) (node (node (lf 1324114369164140578) (lf 8265096218100487585864) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14698586323) (lf 1130534360702631992) (lf 14698586323) (lf 14698586323)) (lf 8523735103) (lf 8265060165114212745244))) (node (node (node (lf 4630683653) (lf 125358553464916) (lf 4630683653) (lf 4630683653)) (node (lf 101716973625493) (lf 981902374967394390) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701915) (lf 7231817308207136849932) (lf 69825498701915) (lf 69825498701915)) (lf 3490135)) (node (node (lf 12013707411) (lf 9150593961442522431532) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 137997836353544) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 8781505945485701529622) (lf 62129454243913) (lf 62129454243913)) (lf 15033524320)) (node (node (lf 103364630364308) (lf 8265060179407863906358) (lf 103364630364308) (lf 103364630364308)) (node (lf 7047159881) (lf 1130507970409906202) (lf 7047159881) (lf 7047159881)) (node (lf 2056403) (lf 8191210153817619808312) (lf 2056403) (lf 2056403)) (lf 123154363039840)) (node (node (lf 837765199679471754) (lf 1008916276150272072) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1098997070630109380) (lf 134703731245130) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3195149) (lf 8486511165991677591580))) (node (node (node (lf 17716813828) (lf 15033417824) (lf 17716813828) (lf 17716813828)) (node (lf 105015642841255) (lf 1008926171754922074) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288929) (lf 7453250294686092181516) (lf 6510288929) (lf 6510288929)) (lf 3342697)) (node (node (lf 12147990677) (lf 819754096684089396) (lf 12147990677) (lf 12147990677)) (node (lf 5033730115) (lf 1130525561388253192) (lf 5033730115) (lf 5033730115)) (node (lf 16175177901) (lf 6493992588950267789338) (lf 16175177901) (lf 16175177901)) (lf 954862086109429812)) (node (node (lf 2617548835) (lf 9150593966940080570422) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 16845176864) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800631) (lf 972885278631592004) (lf 8523800631) (lf 8523800631)) (lf 117658213859356)) (node (node (lf 130304007577765) (lf 954875279644983372) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568621101266) (lf 675614717875765256) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3457325) (lf 109962706092076))) (node (node (node (lf 1207006484530044932) (lf 7822230229749414133804) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 171531867463732) (lf 1035951066711900256) (lf 171531867463732) (lf 171531867463732)) (node (lf 1876069) (lf 7969687075554907602964) (lf 1876069) (lf 1876069)) (lf 3375481)) (node (node (lf 12416376969) (lf 918833288486420532) (lf 12416376969) (lf 12416376969)) (node (lf 125908377182403) (lf 1103503963892465676) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957436039342) (lf 104458302767136) (lf 131957436039342) (lf 131957436039342)) (lf 1008908580441292858)) (node (node (lf 125906229436579) (lf 8855446063959214129210) (lf 125906229436579) (lf 125906229436579)) (node (lf 129756131000460) (lf 1130500274902138922) (lf 129756131000460) (lf 129756131000460)) (lf 13872496543862660726840) (lf 9150395794262824747036)) (node (node (lf 16040583343) (lf 1026932873683042380) (lf 16040583343) (lf 16040583343)) (node (lf 119311441764553) (lf 1071931485487415304) (lf 119311441764553) (lf 119311441764553)) (lf 3359035) (lf 136351522422836)))) (node (node (node (node (lf 1597579) (lf 126457259802696) (lf 1597579) (lf 1597579)) (node (lf 12550856883) (lf 1008922873220038740) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275530) (lf 666609717644263436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178833)) (node (node (lf 1433735) (lf 8265096202707324796972) (lf 1433735) (lf 1433735)) (node (lf 9224227824150619963546) (lf 1080990362862747750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407143526567) (lf 7010528442413815775254) (lf 131407143526567) (lf 131407143526567)) (lf 12214919222)) (node (node (lf 981886983818403978) (lf 9150611980239078457396) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1646665) (lf 1130514567211335702) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 999890383050162214) (lf 679987) (lf 679987)) (lf 117657073172566)) (node (node (lf 1035927981061849222) (lf 954873080621727816) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430134467) (lf 1130522266477199422) (lf 14430134467) (lf 14430134467)) (lf 1040481) (lf 918820094346887196))) (node (node (node (lf 13221568645) (lf 14228111444) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424645268) (lf 9150593984532266614870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025195727) (lf 828739301008474124) (lf 123710025195727) (lf 123710025195727)) (lf 3473755)) (node (node (lf 14161207443) (lf 1026915281496997932) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 1130494775062216712) (lf 12819292335) (lf 12819292335)) (node (lf 66527500738633) (lf 972859989864153110) (lf 66527500738633) (lf 66527500738633)) (lf 1138794)) (node (node (lf 270363) (lf 9150503894947532996662) (lf 270363) (lf 270363)) (node (lf 14497161412) (lf 134700510019610) (lf 14497161412) (lf 14497161412)) (node (lf 1728691) (lf 101162049650744) (lf 1728691) (lf 1728691)) (lf 136348770959466)) (node (node (lf 24741897609229) (lf 1035937872572366920) (lf 24741897609229) (lf 24741897609229)) (node (lf 1098997070629994644) (lf 138003205652568) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3440925) (lf 1008892086894460956))) (node (node (node (lf 17717329929) (lf 15301853284) (lf 17717329929) (lf 17717329929)) (node (lf 135802505322663) (lf 1035947769519194202) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843422) (lf 8191183108030599725068) (lf 1843422) (lf 1843422)) (lf 3457387)) (node (node (lf 14295670933) (lf 7822320306140008218676) (lf 14295670933) (lf 14295670933)) (node (lf 15235326147) (lf 1103463281961631756) (lf 15235326147) (lf 15235326147)) (node (lf 1080994217999302828) (lf 6494019610548032061466) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1080962875944468532)) (node (node (lf 12013838499) (lf 100064014712886) (lf 12013838499) (lf 12013838499)) (node (lf 981897982089117834) (lf 134701180829732) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712130791) (lf 122052770775110) (lf 16712130791) (lf 16712130791)) (lf 131951865233436)) (node (node (lf 8707709976289488486540) (lf 8265123241897275113548) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 747672309632122888) (lf 1777753) (lf 1777753)) (lf 3244337) (lf 136350985551916))) (node (node (node (lf 112711552868493) (lf 9150395803058917769260) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515703) (lf 1080987063388291168) (lf 1515703) (lf 1515703)) (node (lf 1603338648727339044) (lf 855765297221861396) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539321)) (node (node (lf 14563844233) (lf 9150539922645040398388) (lf 14563844233) (lf 14563844233)) (node (lf 125908377215173) (lf 134700106776596) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129856913457) (lf 6979895328) (lf 62129856913457) (lf 62129856913457)) (lf 102263910547514)) (node (node (lf 125906229436549) (lf 1035930177333149754) (lf 125906229436549) (lf 125906229436549)) (node (lf 6510190665) (lf 138000118366250) (lf 6510190665) (lf 6510190665)) (lf 1121531563521802424) (lf 8855256896282189807644)) (node (node (lf 20402012209) (lf 9150666036628746534988) (lf 20402012209) (lf 20402012209)) (node (lf 136904298930391) (lf 999873891047030792) (lf 136904298930391) (lf 136904298930391)) (lf 3506491) (lf 123157516910646))))) (node (node (node (node (node (lf 1161964990027153412) (lf 109963645616186) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 132503030833297) (lf 8855401042256591503444) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709622493385) (lf 6051198665889813790732) (lf 123709622493385) (lf 123709622493385)) (lf 3211591)) (node (node (lf 6346382602072256233604) (lf 837764095804915756) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711622837) (lf 1117015861346893920) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820260036) (lf 738671707447132180) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3441023)) (node (node (lf 118759605059732) (lf 8265123228703135580212) (lf 118759605059732) (lf 118759605059732)) (node (lf 8412670172896167502018) (lf 1103486372243030036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132507192107185) (lf 882795691616272420) (lf 132507192107185) (lf 132507192107185)) (lf 1008916277022687304)) (node (node (lf 8412526040113556504708) (lf 1080966173606936634) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 184725470445644) (lf 138000521019440) (lf 184725470445644) (lf 184725470445644)) (lf 2056429) (lf 7527172387765978988572))) (node (node (node (lf 1089541) (lf 116561923440716) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 1117009263874359380) (lf 1482805) (lf 1482805)) (node (lf 1126021967331868874) (lf 675616916899020812) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3391829)) (node (node (lf 11879456909) (lf 963864886713696300) (lf 11879456909) (lf 11879456909)) (node (lf 12685107357) (lf 1117024657439916144) (lf 12685107357) (lf 12685107357)) (node (lf 135255434215590) (lf 8781442895090918227990) (lf 135255434215590) (lf 135255434215590)) (lf 13691347020)) (node (node (lf 18143888236557) (lf 98964503085108) (lf 18143888236557) (lf 18143888236557)) (node (lf 7047028807) (lf 134700509429786) (lf 7047028807) (lf 7047028807)) (node (lf 2007251) (lf 8781505956480817807402) (lf 2007251) (lf 2007251)) (lf 1080983766665396314)) (node (node (lf 96218878664867) (lf 963880279876485192) (lf 96218878664867) (lf 96218878664867)) (node (lf 48933972369477) (lf 138001863475268) (lf 48933972369477) (lf 48933972369477)) (lf 3195139) (lf 8265105201110486532124))) (node (node (node (lf 13221666949) (lf 136354072559706) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 9150666042126304673878) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269340878) (lf 6272631652368769122316) (lf 123160269340878) (lf 123160269340878)) (lf 3391845)) (node (node (lf 10537312403) (lf 1080958477025542188) (lf 10537312403) (lf 10537312403)) (node (lf 12685090993) (lf 1103486371437723656) (lf 12685090993) (lf 12685090993)) (node (lf 1630363545429098570) (lf 855768595756744730) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 819749699509993516)) (node (node (lf 516123) (lf 8265105215404137693238) (lf 516123) (lf 516123)) (node (lf 58829979623499) (lf 138001460477984) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 104460584534078) (lf 2007221) (lf 2007221)) (lf 136348771008632)) (node (node (lf 1351106279510409228) (lf 1117002666804592712) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232641372183) (lf 630578716770140168) (lf 52232641372183) (lf 52232641372183)) (lf 3326241) (lf 1035913684658733084))) (node (node (node (lf 1269899) (lf 16643981418) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 1080983765792981082) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 8781532961585907662860) (lf 7181475939) (lf 7181475939)) (lf 3482023)) (node (node (lf 1252047979033059346) (lf 900818889976905780) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 46734412161093) (lf 137998104789004) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324327) (lf 8191120065332397817882) (lf 69826438324327) (lf 69826438324327)) (lf 1008906381149601846)) (node (node (lf 12013887651) (lf 918836585679126586) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 1130500274633703462) (lf 130305886871749) (lf 130305886871749)) (lf 16577650871) (lf 9150359765465805717532)) (node (node (lf 12819243183) (lf 1008918473831350348) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 882780298453483528) (lf 66526963769431) (lf 66526963769431)) (lf 3424565) (lf 117659824472116)))) (node (node (node (node (lf 1335429) (lf 136351925076026) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 8855419056655101018196) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 6789068428839538032652) (lf 16711885013) (lf 16711885013)) (lf 3342663)) (node (node (lf 7527046286980775231620) (lf 9150485875051465343020) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1414164371814629402) (lf 125352782151780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1099008066820014244) (lf 8191048005539336503318) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 900805696709787676)) (node (node (lf 50031738724379) (lf 8412724202890844700724) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670172895966150788) (lf 134700107366420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175186096) (lf 8781532974780047196196) (lf 16175186096) (lf 16175186096)) (lf 109960491941960)) (node (node (lf 161635054706722) (lf 9150503904843137646664) (lf 161635054706722) (lf 161635054706722)) (node (lf 6107603027) (lf 1130534360165761072) (lf 6107603027) (lf 6107603027)) (lf 1941693) (lf 9150485866255372320796))) (node (node (node (lf 4630585349) (lf 13691240524) (lf 4630585349) (lf 4630585349)) (node (lf 1387139475112755220) (lf 1117009264277127252) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9224371956382669815962) (lf 6493947545257412608012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3539285)) (node (node (lf 1543675923) (lf 8412724198492798189612) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 1130485978969063432) (lf 12685058221) (lf 12685058221)) (node (lf 66527500755045) (lf 7969849206241004863510) (lf 66527500755045) (lf 66527500755045)) (lf 14362435670)) (node (node (lf 1279038238836817932) (lf 7527172402059630149686) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 5973286981) (lf 1130496975293464602) (lf 5973286981) (lf 5973286981)) (node (lf 2023635) (lf 1071950177185366058) (lf 2023635) (lf 2023635)) (lf 1080987065200279648)) (node (node (lf 783720904639398026) (lf 1008916274808094792) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531270608053633044) (lf 138003608223814) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227913) (lf 9150566931048665137180))) (node (node (node (lf 1237127) (lf 15033253984) (lf 1237127) (lf 1237127)) (node (lf 105015777091735) (lf 1008926170412744794) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338137) (lf 8781388846397831544844) (lf 6510338137) (lf 6510338137)) (lf 3539301)) (node (node (lf 117108525670547) (lf 8412535051706494795828) (lf 117108525670547) (lf 117108525670547)) (node (lf 12617973936) (lf 137997836664840) (lf 12617973936) (lf 12617973936)) (node (lf 13355938164155175485482) (lf 84669374922778) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1116987274916986924)) (node (node (lf 778303) (lf 981884782781349942) (lf 778303) (lf 778303)) (node (lf 113813212455107) (lf 134705073340448) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147447) (lf 972885277557702724) (lf 8121147447) (lf 8121147447)) (lf 109961632350236)) (node (node (lf 103915460059277) (lf 1117002667207360584) (lf 103915460059277) (lf 103915460059277)) (node (lf 122610110881943) (lf 5682272789415183171592) (lf 122610110881943) (lf 122610110881943)) (lf 3309863) (lf 1080949680932519964))) (node (node (node (lf 42334217805837) (lf 16644030584) (lf 42334217805837) (lf 42334217805837)) (node (lf 66524279136309) (lf 8855464099248444571744) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369789603) (lf 7010456383720266088468) (lf 15369789603) (lf 15369789603)) (lf 3506547)) (node (node (lf 10134659209) (lf 8486421107193269551156) (lf 10134659209) (lf 10134659209)) (node (lf 112713432342723) (lf 1103486371706159116) (lf 112713432342723) (lf 112713432342723)) (node (lf 131957436235982) (lf 999900278654697504) (lf 131957436235982) (lf 131957436235982)) (lf 100064618856502)) (node (node (lf 55528894341157) (lf 981886980462428218) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713499443340) (lf 1103500667102363686) (lf 112713499443340) (lf 112713499443340)) (lf 8121032793) (lf 7822230220953321111580)) (node (node (lf 16040452267) (lf 8486529206778466173004) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 972852292208869384) (lf 66526426865737) (lf 66526426865737)) (lf 3359031) (lf 126455917625396)))) (node (node (node (node (lf 1597575) (lf 117661166649416) (lf 1597575) (lf 1597575)) (node (lf 12550840499) (lf 1008922871877861460) (lf 12550840499) (lf 12550840499)) (node (lf 16711885001) (lf 7453151215494289850380) (lf 16711885001) (lf 16711885001)) (lf 3457357)) (node (node (lf 1695889) (lf 8486421102795223040044) (lf 1695889) (lf 1695889)) (node (lf 102816351084699) (lf 1117019159479009382) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731273252903) (lf 972859988789952534) (lf 57731273252903) (lf 57731273252903)) (lf 1116978478823964700)) (node (node (lf 120409073868947) (lf 9150593965840568942644) (lf 120409073868947) (lf 120409073868947)) (node (lf 1468229558448218178) (lf 1130494776001740822) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 974899) (lf 8191210143922015158310) (lf 974899) (lf 974899)) (lf 1117009264881107028)) (node (node (lf 127005875298467) (lf 954873079279550536) (lf 127005875298467) (lf 127005875298467)) (node (lf 14295916739) (lf 1130511271360757822) (lf 14295916739) (lf 14295916739)) (lf 14093884494345342271550) (lf 8412634117704157593628))) (node (node (node (lf 9463472261) (lf 126458065109076) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759972) (lf 8412724221582542372950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 693631313126834188) (lf 69825498701911) (lf 69825498701911)) (lf 3359067)) (node (node (lf 14161191059) (lf 1008900882987483180) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705591) (lf 1103472077786349576) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755017) (lf 999881586957139990) (lf 66527500755017) (lf 66527500755017)) (lf 15301959780)) (node (node (lf 103364630364300) (lf 8412634131997808754742) (lf 103364630364300) (lf 103364630364300)) (node (lf 5973286921) (lf 137999044624410) (lf 5973286921) (lf 5973286921)) (node (lf 2056371) (lf 8781505964177399201848) (lf 2056371) (lf 2056371)) (lf 123154631475296)) (node (node (lf 1417261) (lf 1026930673317609544) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109332) (lf 1130534361910591562) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244301) (lf 1008892085552283676))) (node (node (node (lf 145140366778372) (lf 126459138850916) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015642841239) (lf 1026940570264436826) (lf 105015642841239) (lf 105015642841239)) (node (lf 794657) (lf 765688909446594572) (lf 794657) (lf 794657)) (lf 3359083)) (node (node (lf 14295474325) (lf 8264979113515059462196) (lf 14295474325) (lf 14295474325)) (node (lf 5033746499) (lf 134699302060040) (lf 5033746499) (lf 5033746499)) (node (lf 15906676941) (lf 6272640667264605274138) (lf 15906676941) (lf 15906676941)) (lf 963869285364187188)) (node (node (lf 2886000675) (lf 1008906380545622070) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 138004682096672) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7986798679) (lf 111057654333510) (lf 7986798679) (lf 7986798679)) (lf 123155772080156)) (node (node (lf 103915460010125) (lf 8412679180088710447180) (lf 103915460010125) (lf 103915460010125)) (node (lf 999917878962176150) (lf 693629111553441800) (lf 999917878962176150) (lf 999917878962176150)) (lf 3522861) (lf 123156845821996))) (node (node (node (lf 86321394720901) (lf 8264952087519248678956) (lf 86321394720901) (lf 86321394720901)) (node (lf 12416639157) (lf 8855473106447699329120) (lf 12416639157) (lf 12416639157)) (node (lf 57731139264581) (lf 693635713455046676) (lf 57731139264581) (lf 57731139264581)) (lf 3408249)) (node (node (lf 14563860617) (lf 8265096207105371308084) (lf 14563860617) (lf 14563860617)) (node (lf 117111747322053) (lf 134699570495500) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407076245678) (lf 972881979022753824) (lf 131407076245678) (lf 131407076245678)) (lf 102263910383674)) (node (node (lf 99517413499013) (lf 1008908579568877626) (lf 99517413499013) (lf 99517413499013)) (node (lf 14966972619) (lf 1130507971483648042) (lf 14966972619) (lf 14966972619)) (lf 136905775325369) (lf 810733703289798684)) (node (node (lf 1450033) (lf 9150621000632472748108) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 909801898499457032) (lf 136903762043093) (lf 136903762043093)) (lf 3391803) (lf 12080627764)))) (node (node (node (node (lf 1335443) (lf 13422641224) (lf 1335443) (lf 1335443)) (node (lf 12282388643) (lf 9150611997831264501844) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275482) (lf 8781316788803793485836) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244369)) (node (node (lf 1695879) (lf 9150539918246993887276) (lf 1695879) (lf 1695879)) (node (lf 9224218816401005428890) (lf 1117019159881777254) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135805726941351) (lf 765694407004733462) (lf 135805726941351) (lf 135805726941351)) (lf 12214951990)) (node (node (lf 8043618171440365453450) (lf 1026919679543509044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4899528773) (lf 1130525562327777302) (lf 4899528773) (lf 4899528773)) (node (lf 1666396739890462770) (lf 972868785957175334) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 117656804900950)) (node (node (lf 1035927981531652230) (lf 8265105225299742343240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134419) (lf 1130525565012131902) (lf 14430134419) (lf 14430134419)) (lf 991345) (lf 8265096193911231774748))) (node (node (node (lf 10000375941) (lf 123159664394326) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 1008923972731666518) (lf 1499191) (lf 1499191)) (node (lf 122610245099727) (lf 855760899175350284) (lf 122610245099727) (lf 122610245099727)) (lf 3490139)) (node (node (lf 12013756563) (lf 9150620983040286703660) (lf 12013756563) (lf 12013756563)) (node (lf 105015844192430) (lf 1103475376321282056) (lf 105015844192430) (lf 105015844192430)) (node (lf 66528037642313) (lf 999881587628425238) (lf 66528037642313) (lf 66528037642313)) (lf 16107266160)) (node (node (lf 270359) (lf 918834387998048310) (lf 270359) (lf 270359)) (node (lf 13490487432) (lf 1130534358689366042) (lf 13490487432) (lf 13490487432)) (node (lf 9224480056518695862450) (lf 1071957873766481976) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9329164394)) (node (node (lf 26941055082509) (lf 8855473093253559795784) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 1103512765085892696) (lf 1761367) (lf 1761367)) (lf 3490077) (lf 8855464061865049227292))) (node (node (node (lf 13490004101) (lf 131956831289446) (lf 13490004101) (lf 13490004101)) (node (lf 135802505322647) (lf 1080983764853407834) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101313240) (lf 8781478918390379118604) (lf 15101313240) (lf 15101313240)) (lf 3506539)) (node (node (lf 99516339626117) (lf 8265042163909842763828) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161633475) (lf 1130484879725854732) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 6789167515727921758234) (lf 1957999) (lf 1957999)) (lf 98965107228724)) (node (node (lf 15235063971) (lf 9150666024534118629430) (lf 15235063971) (lf 15235063971)) (node (lf 1679437) (lf 1103500666968145956) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 130849266532422) (lf 16712130775) (lf 16712130775)) (lf 136349911810076)) (node (node (lf 8707709974640019669132) (lf 9150566957436944203852) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348821) (lf 765686710423339016) (lf 53332287348821) (lf 53332287348821)) (lf 3309873) (lf 11543756844))) (node (node (node (lf 95118293049477) (lf 810742499382820908) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622839) (lf 1117015860944126048) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 882786895388737556) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3187075)) (node (node (lf 14564139157) (lf 954862085505450036) (lf 14564139157) (lf 14564139157)) (node (lf 125907571875973) (lf 137998641659924) (lf 125907571875973) (lf 125907571875973)) (node (lf 7584210993) (lf 118754235842592) (lf 7584210993) (lf 7584210993)) (lf 918844284475113544)) (node (node (lf 810742502000967812) (lf 1080966172667363386) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7583932489) (lf 1130514568553513002) (lf 7583932489) (lf 7583932489)) (lf 1121531563521802424) (lf 819740902544556060)) (node (node (lf 11879702701) (lf 1080976069211586636) (lf 11879702701) (lf 11879702701)) (node (lf 15101272279) (lf 1071931485487693832) (lf 15101272279) (lf 15101272279)) (lf 3522875) (lf 125356540198966))))))
set_option maxRecDepth 524288 in
private def p22496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xca41bb810d00a614cc29584ab0222259471385a892cb3a141bd852b0a6612ac5ab8585098a25e424c849316e516960a389650b4a2bfc7018b768b4b3a141bd858712ca14345ab85330a5612ac08885a509323a445b345a58b0a16944bd496592ca2bfc71649659d0a0dec5ab83770142026c299852b095604444b3896515ce39ac7164ae7827a2b9a4b2c58700da0d8c1b8896492cf16145bf8e2703621694102897a92cb16144b3896909ce259274cc05103ca028a5d9c37b17653a5e0f98e369d2b18741c44e9386f639d6299852b03d239d2748c5870b0a13fc286898709ce25fa735c1e31cd53a3e16c80a706e93a3627f81fc9d1707f46c68de49d130b5c743c329062d3a160a4813d16a13a0e6f285c91c1619fc24885d909e213e40fe4e8183721f6a703c0a71c0d165614585850b2939fe7258e39167d0d36262834c8b2b13142ca89829cfb00b402a4e7b81fe118273cc453071139de2c482ca9ceb129c27b4e738b0a39c60f382be9cdf07a427b4e6382b6398a736c15b03b9183e300860e9cd701942c281cb036139a602081cd02b605fa733c1e90a1139966f88e2896eb2dd41458b8495ff01a457f4e638b0a01a40e481b29c0b05647024e6180e2015c2d785b69cbf16844da4dd780a2375a72ec4eb1cb7161c2844e599b9e02cc09d4e5583c606d257fc5851ca91a0e6f18aff020517de34185f69c43019405381d31c41395e2cc89269cab05840f581b49ca707940cc4e5196122a92727c58901f60b226ebc1e51bad18e634186389c9b2cd46f18b1a9c9721a472582891c99189e34186269c9721a47258e4d8b32219a725c8690a4614ac2be84150b3a213a724c2110455391e108828e9c8b16644344e1b8b0a37940c68e1b165d390e2cf8aa29c8308441144e3f80ce16140d98e3d803e373a584c5a1150100ae03385830b0a00a40158af1161202cc099811e9c77084c15b828e9c732cbc2628b389c6f144427a47db8fb607dc7034e3586f6111258bc585049e0afa57fc0b31b9d1f6e0fb87db162d2bee57f8afb15be04945714afb8256049c57d4aff95fe2ca40948ae69c6708d40bf47db8fb607d42c28e3184fa0afa5a5cb4b027e2c72715c2111c5538be141817e9c5338a4589813d162938b65a2813d027e2cbc6f18b188fb72d5c0c585330a5612ac3ed45cb8ce6172a2d7c6730b5d2c5e7018b171bc62cb409e8b42962f380c58b813f168538ae1148db5051d17d634285f49c5304fc0a28b289c4f2db4712c499175516d634085b49c472cb424c8b369bd7147c6f586449c4301040434e1f89c629724bec065006e021a3e3c4e30f8d16962c2897d09c625e202cc0291c1601640c785ad000a169430283168b53387c70c85cf1c1616a4568860d1c2d387e2c28583165a2db4262897902222962705c5c90b9e16942d485ad0c1a382c02c46098ce6182270ec5cf0c82183270dc153036938660ab818e9c2f0b5c18b4e15803e06d2709c585031a37940a98b751c2307b40da4de380ce378a2efc5a90bbd383e7068b3b029a2c4a706c14502922c7a705c003062d3826273887a9c0b07c4028824d0331380e2c48e031c09381e2c482ce8fb71f6c3ef84e70fb138160f88585057d37b66f685c89c0709341674e01847e07e60fc8d8d031937fe33f85c89bfb09f41674df98b12161c2c281dd03c201a40f68df89bf707846fcc15b036937de33f86049beb16246ea4df381de04d26f8c5850b060476033811c9bdf16242c282bf03ce0b3a6f0c5370a56013c02882671bc137b633f85ac9bd71a143344de98b0a062603481889b0301ac6c046598d0619626f1c5850b06378a0c4c1ed036106060c0800f03112d5e5ab85850b0604f409f8b3f164a379e0338de29bcb055c0c64de3817204826f0c585013a0afa6efc7dd0b321f7a6eec5851bb7025415f4dd980a207c46ebc1590331375605482ce9ba70044011817e9ba323242cd88c49b9f16146e6c5831b97019c0904db59b6a17d20b1c16302ca14fa6e4c2ad1b41371e07582669b8b043c09645e58d0617926e0c5471b81370e2ab83130791370610a82389b7f15842a0827f0af936f60ae80249b770a9c06a8db88bdf1a142f74db98a82085c14382389b6f15141c983f901ae0eda6dac6850bc519ae1c783ac8c6f19ac28f46298cf218a22d5c5ab0c6e10726d9c2c50a1d36c620a84608bfb18fc32185fc9b5f18946d6c6850c6d36ae2a085789b53147c31d86790cd5369e1e486250c631a1431845bd8b7a179e33c85e69b4b082410080a29b470e4420f4da180f604da6cfc2ad0b2136760f581ae9b37135c180836c9b330f846cbc38d0755365600680210611364e14d8d8b1b2301a40ad81ed035d363e6c3832717dd36362e4867f0bb10a7e2c282a5053d362e2c2829e9b130aac2c84d87866a0c945f94d858cca16e26c1c2a3042e08da0afc09b013e00920aec15d02be14fa56ac06b15aa36061bb835c9aff157c2214d7d8a1214440f48d7b86f6028a2bfc55d0afd160620885809af315042c04d77809a02a40314d758c0a19fc30e4d73819205c40124d7182fa05d40124d6f89b614d42938d6d85661642323c6830c8d35ae29a852709b616426b4c3470841359e29c852f094e12840f98198940f281c50c83e31475281e1f383ed140d35961cb83990049358e21983910839) (ReplayFast.packedGroup 6 0x7c415f825b15fe25cc1ac831b06f62d5a090c02b00b216140f8896480b3160c2c2815300d60164090802106ba0ddc18d405982a601ac02c802b0326160c2c28b2d16620d2459781ed057e06d411f802303f20d721a4c05903262cc45968153166e0d245ab8e231c320ca47054349805616140fa8379057e13d411f84f91d15054e01585830b0a054c0338121003e38440a98de306922d5c1acce4b1c5a13145a543498056016418d837b1d3d0c6e6f1831b027e05345a8431b962a050c58f415380b200ac0c98585165a2cc418d80691bd207b40da81b7057e054c700431b83262ce4015858512e22cbc0fa82bf047e3a2c6f284f90b9e13c432084910c1a3a2459b40598056064c29b852b0b0a079c18d82bf058a099c6f18b2d1652050c59d8b371d262d5c4b884990652016218dc06b0056064c29b852b0b0a079c15f82c5047e099c6f18b2d166e0ca402e85ad0cfe172470d41959ce60b14133415589fe0e12015ce770326392c2c185850056055459a8e4d16ae019c0908021032a13145cd835d06ee05345cf419582aa25bc0f18b7682ab00ac2c18587078e055457f81e512e625c4035835906ba3a3c74c4155878e064c2c1858502aa0654035835d166e0084090419582aa00ac1e38e4b0b06161430880671bc604844b980ad03c60d2422483bf063625ec2628b6d163a055c12380e70b7219942e68e25032925ee6f1814b16310c6e0a58b2482ab00ac1e381930b0616141a48449077e0554035835d004600841688dcf167e2cb4711831b0c1a19042e78e55032638645974155878e160c1a48449077e1114015852b0a6a05546f18b8682ab064c59f8b2d167225c424c82d71cc60c6c595860d02aa19042e7818e92e716242c1858514bd25c60c98e7e878f064c1e389670142026c7258bb306ee29744b8461183262cda1e3c02b078e1614050809b0b06048400f81b51bc6392c1a483770b53052c5928b1d098a2c621e3c1931c962cfc1e38aff1c720ddc4b343c783262cfc1948e4b165a126402c8e3906ee0d2202cc1931cd6016457143498326259a015c1930b12160c2c281e906922cd40338df10242004c0598a5b0326393459a802b06f20dec5cd8b9f17320b5c1e3434992e60d240c985a912f607a430884f48b53160c2c3806700ca01ac57183710b522ce2308c0511b490d260f481930b12160c2c28611166a019c6f88121002602cc52d81931c9a2cd40158e4b06f20dec5cd8b9f06922e6252fc0671be2048400980b314b7296c051461192e6064c2c485830b0a18444bd8b3700ce37c40908e990166296a308c973032639d4308896694b7029c09d434986920f1e19483c700ae0c5452ccdf70b5925be0c985830b0a2cd45bb806712dd25ee73a897383260dec4b349718326160c2c28b3716fa25be70a812092cf052c0a78b1f1bc62cea2d2cb6916ae160c299852b09562e6424c8a58869b104c22c41938b4a064c4b7834d1c06259c5ab496f8b4a0d340c98e9f06f605245d7434d869a16960c985a50b0614cc295858712e614344b78e0316ae12ac52f8a5b16ce126470f8a5892df064c2c389730a1a25c419485a50b062b9c57f896f1d4a2d5c224844509fe297c1df844b12f52b9e0c9858712e614342d285330a5612ac0a38b57170a297e27f8a5a92e725c40c985871c6e064c4b88e970b06051c7528449088a0efc2258e9a92e3064c2d285830b0e2b9c57f8af11c0614344b781471d4a2d5c5bb837709fe2e6c2628a5e92df160c2c28b75171e25bc4b984e312e12bc657380a10b0a0dec7528b7f1c192b9e19481930b4a14cc295858715e21434255814716ae296c27f8ae71709296e2c18a6714be139c52d4ae796ce2b9c24c8e0a95e3028419481930b0a0dec0a48ea516e22e2c15f823f03f23a0c5c141f98142026c2c281b50362054c0db81f895cf02842c282bf047e026c7098b66869711441c44193832607941a54a5d898a2eaa308c3290b06112422283bf08962b9a2d4c3630e210d2e0a38e908327064c1a58ea11d09064e2d4834b0c222d5c0f38585057e08fc194813d1686126470581928c230dec742434b828e2da475285a50b060d2c22484451cea0efc2258b571732160c299852b06522bc424c84ab0c0a297452c867f09c63a521a5c5a506f60ddc5cc8b571736126416b8e890696181c3408610976f01ac1ac4af186522eda1a6c14717310d2e1a6834b16ee0d8c7358af095d72d947358aea976f0c5418c82d105ae260c7138bb69d4b051c0a48b9e9d472bc47358b76970f0ffc1ec49678b0e1434299852b12ce2e1a750c583088a112429b852b0b0a079c15f8461058a0f3c1334e9f8b0e38de0fa8e369d3b015c00183149d2f161c74b4ae783e62b9a74dc32915ce07d40f78b7716d2055c74d831505a20b5c4c18b9a9d371814306867f0c8218742e78389031e13e424884ee8b4b160c74285a5088a2dcc2244e91821a161409e8e29168e2dfe12d82be96e70ffc2304b4987f61182573c4f509ee13e44bdc49112f5260e2c1897f80d60d724bdc3191aea0e224b3c4ff0956219642f886509ce21b22d2c5a50b5304f45a445a5828e3a141bb80a1021a16142d485a51736259615f825b1c5116960888e8506f62d5c2d285870b0a13144c1896512f21394284897e92cb14cc29584a08b533a141bd8b570b4a)) (q (ReplayFast.packedGroup 6 0x159c1324b478c520eaa5a2c65709992d0e29c8489090e012416d830896730e4c1db4b3585521642599c2a90471174632a85d096630c042464b2f9b6a3922595c56701d60992594c3dd08b12c9632a8612963f04542144b1d88de009258dc63b0c520eb258cc46f08da009258ac2a50b212c4e204845895f7035c1db4af3836217ea578c5bf15db03140974aeb8bae0712573c20505952b8e07f813495b708142864ad984220a4256ac63f15a12b4e23384cc95a30e3c2104acf83da0a5415f4acd801a05fa564cbb712fe0b641ba4ac5829e05346504ac39a62052c6514ac18a8e150c0c24abd862e2ae652c8056956b00dc0444ab1887e0e6c2134aaf81720462555c097012a13d2554c0bf042e046252fc181056229760c08183043208e24bec2b1046d25ee134830892f318ec20e4973836207024b8c215046d25be15682c892cf013c0514965858e16424adc4d30b21253622a8382816302c4076493b80920c2249cc26906191ec60c78005062d1ebe12f82570a7d1a160fa8d7a84e309c46f2468184220a3233fc02900a919e61c686348ce712142c846718a82164231ac5a70bc51736169831684e317342f8827085bb18d4336426985ba0b6c29f41d783b2075a130c2610a6209a2337ce1d062d199e06c8d728ccb16146c94663808a38ca32ec3371b0d194e2c18ad48b0315042c041938a82064a31bc6790c6d18ce33c86328c9319e432446438ce6194a301c67f0cc517fe30185fe8bdb180c2f645d78c06175a2e0c6030b8118fe321863e8c6b190c31a462d8c8618b230cc6430c3116fe32185be8caf199c32e46518cce194230bc6670c2d192e333864a8b4f1a142d346558d0a195a300c6010ca9188e30086228be319942f840078d02001a28fc6710a3d19b6337851e8cd319b428f45a78cd2147a003c5a7000d1eb60288e528f330a8c6dc475180d236722bfc5410afd0d560358354811f0194047408b80ca022a244c543091108ee2a3823a833301440cc435780d60d5a1adc06b06b5068602881a0833b01440ce419b80a2066a0cfc051033d06d603481b4835f01a40d741b380d206ca14dc58505350ede2a283b68853160c214442b8b0610aa216c5830859109e2c1842681db013c076408980ca0222043c065010d0236032808c890f150c243448f8a86123a245c543091512362a1848c877b15141de43b98a8a0ee21dac54507690eee2a283ba80c7013403142398a8e08e211ec547047908de2a382368af715042bd457d8a8215f214ec58505390a662c282988237019c08d411980ce046208fc067023d10be2c1842e82430d1409046418aba36aa30ec5471b05184601d8d768c1b00ac56d460580562b4a2eac02b15a1173e0158ace8b9300ac56645b980562b122d4c02b158516960158ac08b2b00ac55e457980562ae2291c02b15690f1e0158aae86bb00ac555435980562aa21a4c02b15610c6e0158ac885c700ac56c41d783ae16420fcc5e90363199c2ea41958556076a0c9c4010abe15e2090c0590a6e14ac0908de30329048602c8e730b12148c29b852b0362099c0fc82e31cd604dc077812115f603dc2be81930636160c3d885990f5d0c6e1a3875085c707e429585370362099c171831b0b1204dc0778afb0f9616643e480f71b7d0b8e05480590a5614dc1338de10b120b8c6f9897c85c702a403280370b1214dc299853503a603bc031816b026a03a4012808905de0b8a18dc52b0b12160c2998587026e0c6c74984ab16ae39fc2628b65168a2bb45be812709321eb41a383710f310c6e2c4813703f214ac29b81b104ce161c7428b2916762b8c1b8845d08a60d8c3ca80ef15f507e60158ab1027a2ad20d8c2c500b1064e3e585990f9104862c3837080b31624165858905920164090805104fa38f4729412180b204845a3810d027e3932090c0590326019c2c485830b0a048473581e30361048602c81211c96378c2d441b1836a007c08f8e4f0275048602c810d0241064e01581411569016602c8b3502822ca202cc58900b20b2a0a3c1590305016602c802b159206c475240599d4a016401581b115a1016602c8ea5028e064c0d8c5890b0614ac29a82c901ea040423083d90885064e57f802b15b6165456041479d4a01640f2805100560dec27a84f709f212440a38ac917362d1c5cc8ba101520b5c19383170c0a19fc30e8389070a11541b08b9d172e00f419d806282a701a42c485870b0a37ec0d8405980b239da088c41308c1016602c81f902222cfc5968b39166a39ac29b85330a56161c2558b370932064c1358b13048e0dc40a941938a56044429984ab03f22cfc596802b15622ce459a80591cd614dc2c380f504c62ccc1b88241032507e60a381f9028a2c6a0fccb6902222d5c5cc84990a5614cc255802b159201640d18ea3173639ac2c4858706e203bc1b1813915f61e620c9ce6b0346054c0fc819315d5054e2c18153129907e624c8af303270d8c49d84e7127d054e4ad83471271044602c852b0b0a01a40f181b10a66081425384f080b314cc295858500b239fc0a38b9b16d22ddc5ab84c509562e642d28499022225e202cc059166a0486749896680b33a4c752402b8b0a00ac02c81f1057e096c09081531c520c6c1bb897282a70164701802a824300ac02c858503e20afc1268589059e048401580590b0a) (q (ReplayFast.packedGroup 6 0x643638695082a15f43668c3f013602642ae86cb09ee0afc36884e7056e32d469b82451a351a5616086c71c4a30fc04c80690d4e1a540d282bf0d320adc34b46a785821b1c36e8c3f0136026403386a70836043c15f84490dc61b3c0d2871d08721cfa367c06900ce337c66b824119c11a9e16086d30d9e069403580670d4e1c92369ce3700d6019c35346cf8d8e30fc04c8069057e1a5e6898c9d048a349200cce250d1a0064160809b013201a436786970da61d0c3a082bf0e8e13d4615873c8da71c4c03786d3034a1cf2369cc3f013201940348c51184a090c15f8c5288830aa411b442f80321ccc1608e1d085e1c6c2ce8720885f10bc15682c101320afc16444338aba15ea217c3bf0d1a0b0461f809b0132006c033842f08821b4c2ae81a1057e10cc37186e5056e38dc08786988dcb34d465882451a2d1b8e6748c8f048a3362369c2c10af510ce219872308721cda219c433086e1ca2363c0990d63006c0cc442f85820efc2bd809b00d6019c2978447085d1a3634686e90b3a1bc2346c0190dda0b0435886dd1c4a1a3436986c68dbb0ff463746d38de2043c20d809b00d2019c37184490872339c0d286ea8d630b0403580670dca1a9e216852f0d2310542be40199c4630fc74782c115c200647128cc71caa151471286a71c4a1a442c846a78b3e39543538727021e1ac40d2873a8d631cbc034806719be15cc2048ce48d4f134c353469185521a442cc859f00ca019c39d87430e2a01bc6198c7d18611a462cf806900ce069435886d304de337c08786910e861c9a369c6dd0e861b4a00ccae11c4a331c16080990032002c15f82c90552039461d46a78d4e308471381a50d61308604c80650036019c0378199184130ae15b8ca28d6301ac032806900de31541a386b0984330c46108245185530ce0878728985f0bb459cc66d164f18b41d54af989a21642396cc7b18da049c60742c185121b0c160872d15c31664368474389a631e2396c59f0d361d0a388c40707691bf623e86e18c9617a234dc2ab00ca01a41028e728d27083c11542c185121b0c16086fc8d13158c1ec466387e62ce2163c5990d890b0661f82890d8638940db8e8f0036311c37082c10cc62c9c34942c18e5e0b0416386e115c2134434d8af90d111a6e141869a8dc3069439646918d22043c38842c7858e069435e42c78582026400d8199036e0244035806500d2019c6168c8d19ae338c7178cd3037e3374162820b15c23384269824706c61b82160c06500d2019c1638cd50582398c0328067037a06e461742c185821a240878ced18662c9a66ac2a905820b1c34481b70016006c0bf8cd5021e2be46768c33851630ca676ce851caa1ac234dc69b02de1ada63cc06b00ca0dc2635c46708f9311e14486c31c4a3a2c6638c3b964e069404c82bf1c9e30ca593c06918d62c9c093812918f12c9e635806500d2302c0928c3a95f301940348c47024e33b2570c06b00ce16442938e2d085a1a24358806500ce043c5708af902562c9a747c09900d60afc02c4e8b9d0a395404d846108ba0fcc2244e279c4e1a5272ac06b00ce3952742c01900160a0c0724e83875a39fe1158e778bda18ba731cc2d037e337266ac06500d2019c6148cd30376335272ac395085938be005801b1c5d30fe04c8e25187e395415f801901da398c70e86c29ceb10c420f47338e6616743a34e6385121a5c0788c329cab30fc350801901da398c2028e549cc71a8400c80ed187e398a739c4d503b939ae32b85fa9cc7394c72ac6ed056e1d1a729c28918dd330e325847a98d701940348067185a330c0958c6a8e8716643a14e4f8dd60adc39f4e378e520adc3724e33813202441054e27821e1c9270fc28305911cb62d0872c987f006472980ed07fe389434986a11ca603cc07c8c3f01320afc70f472f8b42167c3974e1f821e393c16482a918fb38cc34f4c3f8032394c07683ff1c4e38da619c0651866387c63e8129187d30ce03280671865394e2308e4c998f166434c4c339866331a727c06500ce3314618812b18d939362d086b49c7318441674b358a8e2cd271bc5a10e4538ce137869a8d2716843494e2d8032002c2a3854501c9389e0358067073610b2712c2ad00ca019c09b4e238b321bc2637c55f0af91bf62cc86fc986731bc0958c329c3f04940938c10988b04a46224e1d8abe10142be4e1b83d605840cd4e1583ca384a413c835104e0ba440a416782ce05a429f4e1382b2066a708c4990631383605381cb0115380e14a81189c0312f425c89be9bf7167c2cc89cc9be70e6c58f4de588ce11fa6f0c32915720c62039c36300e536fe19483189b7301240124d9d88e2364e2b2853e9b0f080c15584db00fa07726c1c493062d35ee05c80ec9ae7085415882389a63158413d857c9a4f029c0454ca3834a138c6934ca18572087414c4bb3810a04ea3f9c7f30fea12e43f64baf850e08e25d5c46508f92e861c683df07592e7e06a8238973b03741418238973715842bd4b99873610a25cbc0b302312e3e1ca83b4971711ec5c3c6490cb52e162688510964b11bc0b9848886232c941b24307860e00441884b8380860da45bec2d906112dde2f6822896eb10ec22c4b718c2e0d925b6c395076d2da610b8d8a96cf189c323847b0a320eaa5b2c39507752d5e141823c96a303ac2b383da9697) (ReplayFast.packedGroup 6 0x3622123c3eb07da0f7c4d2402786a200241558026839f1e942cc87a280eb07840ad8184804f01ac01381e3169d009e0da80150145002603e842506a20d4c2c181a300d606dc1528117052e0a540d58591001206a401280270a8615041af81b706ea011c024803d05f607841038cd7039e1fcc12380750b6e16bc34586d90ea604ac559833900b51b662a081cf0a4a148406286d909421b5236cc5430a8230e43df46d5958a30cc3e6468b961a114c57e424795ea114c57241cf96a6114c5e040098a420d14004804f00a2039413583db0a820dd41728abd063a073c36a86d7048e03142d08716848f0144027804d173e1a2c5638abb048e2ab236bcb0d029e2c1a36acaef029e2bd20e7c5430a821b5436c89030db61b5c23384cd071a2d1c32d407d86a2072c0e7807d169d338650d85991439337e2cc87bc99bb245c66dc599123106a60d480a2969f01ac00982ca969b2d34226c44d08aa2d3a009c1ed1c06004c0514cd98a3a08aa66bc1ef09e92ee62a4854f11a9240e1f683df12052d365a68453177133561f583ed11c930ae0328c2a958b12bc7004ac3958a2b0a669c4d30a212e7e0148e60973b0ac45cf468d85121a32329c2a9173900ae015865298a7085c6294695855e1a5235fc0d50d7d1bae01b86ea999b0a2470e4ccb89aa134c6508ccb012e02340458cb100220d6a665c4d509a632845db8357196200440474ca19942022c663c00f002232de0d780a106ad32d624c871a885704542154cb18b1e32a608a8ca3885214f46c54ca1812a025c0d7802306ad32762ae84a0991f05bc0e24c8d880e116263ec115184131ee0ac819895d72bac3304c6f843a098a636c1f7059d314e1518298833b07940cf419182b20672000c0010321314629d84a6816302c4085471b80021c6a622c2ed1bc92f165e28c45199930de25d8c36988f0ca439b49c3937a270c27089c8937b139427189bc9887159423584a08e8f1d1c6c74c3b9b160724332465d8e8e19745fd474786521d1a61cc81b186f12fc42d481385da0bac4094c33895a12ec25c89c0985701340528684956b029455a4c2582b6060a610c39508512b3e15f82a11b151d460b08750849f093c5674ae1850e15ea3a4c7490eb205bc3a544f185662b82277c4ef014213c25fec1e503352fe60218086831f12640c74bd3871e0eaa5e6c2c50a212f2e211811a978f05fc2464bc58256049461c4bb3854e04d25c5c5b500e10b761c682dc800f055c0034b7f8a720eea5bec31f17d52dde0288563094d2d9e370848095c313542c84abd802e00242a2854306192ac674085a4824304842ea47358e62166439a4747866e0ce46ad474188d6122239fc5390a5a0f6239ec59d0e8912a62f2822e894b12a429684a48e77136c6c44739827e3002399c42702351c963928ccb0252310a392c12b024a30da351c6a30e4a1cca39bc33306723542399c339009e32e4397c13f19f91cae26d808506e91c9619486a38e4a04fc3514005813e005c00247298e522f345e1812717951ca63948bc702522f5a394c12b024a2f12393c16f090100162698356800300140008abc8e4b013c0268bd5064e2f4a351c04d17b60c9c5ec440585121014351472386be0c3a34ec2450d391c7e26884868e330aac10282ce8ddf158413f857a8dcf0ca41938bfc8d5b13642c846a38dde1ab40268bf91ab20ca402683410d451ab6356826d009e013408446ad809e394c14486e71a7632a41e286ac8c6b18d411446ef8e32027c02784470dde111238cc09f0abe111a382c5610af91bbe1cd83d88dcf027c6378446880b2e6c20286e70b3a1bba202c09f080a111c391857b0aba1c6438283130e491c1620b87048e331c7c2ce87188e4b1ce42ce872a8e0b1c342ce87048e4701440278d3b196e091468e472185662eca38ec46b094d0b762ab82dd1b851c6e705818e8e2b0a9414d471383e22dfa37dc097012a13da1aac2d906a91be60b181988deb0a9c2c846f18126024416c804700491bb61a88ab08dd7029403146e98cae131a372c6570c791b8e32a85e28dbb0a8465046d3868a131a23bc5e30bda169c33e84770ae91b46233846913dd1b3e2c282a10b211b362b3853e8d970bac362c46708f5145628a85171d051afe13c8d728d7b0ba425e847a8d770bac5b346b78b1e1ad609b8135007e022a357c46b090d1a9630c864c8d3f1224243804916f91a6e27184671716131a21ac4350839160632a84c6885f0acc26d808503b90bfe17882ff00490a2e021808e848710bc00c82c1187e026c04c85810d3e1aec15f84f70d8a090c15b84e51a6e091465a4243813210bc121801b03320afc03480671a2a336c1458d188b031a6c35f424380321a6c16086b7048615ec35f85810d85090e00c869b0d7e1adc121858189661aea121c6b7013210bc1608c3f01361b0c34f86bb0abe12d435782bf09ee1b1435282b709ca160465a82430d691ade21780190d360aac16080990d96157415f86bf0d86026c04c84b90d3e1adc3628695056e1af427a8c7d09c634da365c0190d361afc2cf82c10af61b0a363c4670d4f11f4350cb770c9d1a5e20b8d788d2b019403484d902f2077a346c40f0af910be00c869b0df2167c37d842f0b461bd200cc0190d41090e04d83bf086e111c6a682431a8910be20a82c11af10066160868d085e)))) (q (q (ReplayFast.packedGroup 6 0x1b3c2938428899b068c1a287d30999337e2d08cde8fa71b3c2938429022a16643b4879d1ad61f0a266c1a30d9e149c2908525085204543b884cd095e129c3b9412d8542044c65b8d1d198e32840d18585024603943e98d73018a04b47004b71918638740378b710bd1279e4f3859d13f5380615085850ce21b3c4608e0113f138764618e1d12b938b62f6822c825b03141a2812c9c4f388c2ce89351c3a224a711c89b127e38760b7820f0459382e4f5859d1401380e54a859d14e12c364f1859d13e904b60d186cf1c06149c5868ad30852198408685c10259380e15085850ce21b3c45d89f31c0301bc56e4d739ae619c44924d73868a19c46b94dc390fe167443b4db591ea16744754d87923e16744874d7390fa24746b788f28fa732840d183450fa603146c38599118635cc4fd4d8f8542087415c829a9b0f03140d185991b0e2b4c33085c11b1d36be0b78c449b1f1b3c2938b0d08520434096c1430259361e45e89f51ae701bc56e86ce8fa7395c3e9859911ea247c6b7c06f05da0c445694d6b88ce0bb4569816f170e11fa575c16f00de2bac5694cb7803e008465b4d5b8c320d9268eccc71a3a008c6acc2e105b22f1a68ec357168e057a68bc0410111344e370822c99c3193432785ed0c5a08b428e83ae973f137c2844b458c5a0ec259fcc4516771a941b24b3799c216742d08a2e965b167453f4b298cb618a459483b0962b11ec2b783b095cf1f442ce87ba8edb24b42ce8916822f0e8c08b8428899b1db43b882ed0999133e2c2821d1b390a9656984cf123d0a7e00482a5053d2b561bc84f6854b00244c3854315a90a7e1528585040a076c0ee809d03ae25fc294802102360a7a56ac351054a16140358d89040a361c29481db03ba0a6404182bb014600540c24a0f85562b9a4c3c585162925d625b885692d701ac6b283b5076e0b6406780248ea712e425d89c68e570b6420783b4823b0fc41f48a388013002408e82b3010a1cac6898dcb026d1cae15985850b2215043958d1d08ba34da08ecd170ea62d1408e8d5912ea35444b5859b0f4a284c4b6810f055619c42958533166e2cb459f84ab0932288a4b5cd51145a1e844b58a0f021e0aac3388b3b0b262cfa4bacd171ab211740d183451a320a545cf89748bfb17f41484975930e1b5456986610bfe25d42cd897714aa2b543de497592ea1ee45288ad5821e2b624c3c59d0b461f3c53389871526043c56a8ad29ab3345c5a28ada9a2f16141528d17022619c46a8cd510b3616645154d51945a167c5174d4d9a9a166c2ce8a189a9b28b42d18a1c9a2f0a942c281a302260d146a68d6b0ce2362400982fb0a42150c6a8859b0b321f3453280c5071e345c6ac4d519aa2167c53487d1152a0e3c0628ad30cb618a46accb29075935463e78aa714ce2a4c062838f15a6196c31483ad07ba0f8c1ea8a489a9b19c469dcd1d1a6f34942cd8d358b322a0a692cd1d150a167c5434d1d8b3a168c2d08aa6852b0a5468dc59d0b462a8a68ccd19122b24542cd89189a3316742d1892a9a2f18ac31286571b5a132c68ac5930839344e00f8021036a02844bf4ced871a18da00bc01719d91cae56d837912fe0b643954ced813e25fa673c56307a933961fe8ce38abe0f5266bc62d0c992d161bc81ef168930ce1bc8ada973f2d1c0da80a112fe2d3e17082d9090d2b5656a865e968f05a40ad8488968b06d4011897e960f0fb41f789b095fb14e429683d495df0994572c0b902352b4633b85e50c4e08ac563c51d07592b166b18daf17412aee2358c9c8803157c20083d4937f138c27389be955b105c19e4a7789c6139c53b499387ce0fc44c94435871e10d23a3c39f0a7d19763a3865c8db30e3c5688daf0755133623384cd08f50d4e2908590834f2d1431e4113840a144204ec3790a19002604e8008816302c4084409d955a0d441a9806b013a02141598721022604da04ec015013a06d2089c2b302262b140d381e315761b62562c1b50146056c55ec20303c12aee02281e095672b646da8e40899b2e1c2664aad822a35bc21444cf88d2139c26749bd818a2e8246bc2eb1b31002600484290b06149c6c44735937a271236cc1b5013a009236bc41108b11a6e13786928d1717b434945b7860605ec246400988ba002217dc2fb0b36166455042fb9c862a9214bc20f035318dc32d407d882a116203ac5990b3e24aa009c6d90b36167c4964009801201f42c181a9052e01ac1a885b700260d1417d8074835729cc2cc8a7080eb068c0868aaf0ea606ac03a868b0d361b56539859b14dd1a6e23384cd0cc217fc56c880a8d172a042cc8a7e80eb1a2c03a42fb8b0615046c442959502166c53e41ab91ae243c4898467099a19842ff8291041a084c466826b0ac233720d4c0090b060a942c8854119c2150c29285210a8206ac14a8117054a002403e835106a601ac1a2837505ca1cd40d480250de2012417d81e1040e335c5568ab30d36128470d469b8a861494290854109461b5c06287b30f7a1ee436a869a956729fc2cf8a7c955b243c4898919122a1fcc34d47358a821cd24d2c3eb07da1e3a481c3eb07da26e2013c1070676040a004c0090b6e009a3dfc8ff0b3223f203ac20500e91d4e0b081eb03691b6e2cc87ce8db324ac2cc892880eb0aac03a468b801a04622dbc095036a007c08c42978a86) (q (ReplayFast.packedGroup 6 0x135444a88bd0ec622e40628e4f0cb618a42cc859d117622bc36b888d05ce36641d883af11460f741c58ce2854b04b426a84d3038a1d2c1a2812d09aa332c26884d3038a132c1528311084a133c1768467047e01bc1b286150c26192432a8c4515a6131c0dc84df094a1fdc2c98c6318b20b64187800f0f59133e1a2831109a623d42cc887b11e5109648f859910f62472188c4d109aa0c4421284cf0eee1dcc3a4ce4f0cb619243a444cf85da01bc1b286130caa1fdc72787ee884b0c4426988f511de393c32d865f0c9218646da87750dae2bc446d431189a61344476891f12361dc4727806f0cbe186447042a5854a1f8409684d509a6045c002858b02cf15942c2806b1b1e1b742128cc702ce133c01242a5899604b426a84d3038a13441a282a51196233c46888d50ed60bb41888e4e899704b426a84d309a20d1443c887310fe0bb4265859910fa21ee2ae8871851215ea265c4d509a221e42338a2310f6131c32d864908f612c4257887110fa1b5c6e141c5838a32c2152c12d09aa0d1410e82a51b1e1b7415c811503461d44265865b0cbe192430c8b1d1ab61dd449185991241356e2b0827f04c51dd62348d5b05da11ec1b284af00de1dd26adc4d3170f23d42cc88f2963b134c26888ed123e1dc403788e186ca16646c382e7123a1b5c47042a589a613446c786dd022a068c15288ef123635bc3b9431180de0c42152c4e7054a23d448f87770cbe0bb40378d5a8ba3119c0b784c7170e17422acc20f0ab2169a576c48f09120c0c58e412d825a11742c28aed166d388e10782289c131b84117412d825a34762a186ce996f399c28841a98352393a57ace6f0a211f4e2b28266825b04b43e9845d15d62b9e66f8ae68ba3119c6f282e506ea1424288806d09be07dc26385d1038d04b60968af515d62a9453fc59d08ba29fa57ac599158f16843a2c45d15011cc6563822c825b044c0968af5196e11741a8806b15d61d142ce87311a391d163a28d1d9b4a334a5cfcb9f045d32de06283450b3216846548467196e15c60b7850909be131c32d85e70c9208bc2b8847c996f117445b4ca988ba29ca57acaf50b0a0a84338845d0ed92bd62cc85a108ba2462578c4b10d95288e704887e8dd3246427389108d4b0d94352847e8d370bb4037861a8bdf08b426f86e90bd1062e32d85e7045904b60968af10b0a1a6c0c587a50b3234720c5c69b031628a42c2859915da289a24ac3dd0679062e0898e550d3604b40898585068a062c7178495054217bc2338a2302de19c457a4b9f84da15ea57ac5850542288c5cf806f0dba2bc44a1820f0b2231b4263859315ea2d84020808e98db196c33085e70bae08a40e3826d18d92e7e33889d2944719c444f45ef8ce2287a24ac69b068a044c096818b0b0a2bb45174249962a071a0c5c5850b321b7415088ff114228844a2859108ce05bc107854f04de14a4290852504520a642f485e3056a192c32b85ef049211f4263818b092a137c2558a22962b07dc287469b825a2bc434d8b150f96166457587c8962b044c72a8113025a2bc434d8b150b0a0d146548cb70542388c71b846702de31145cf86449c6f19c43e04e238ce21e6a65bc58515da1d9a654caf10b321b743b4879d0f861dfc0b7820f04de2dc63508c44967f16643ba4b158eee16142cc8aed0ee92bc61538ca88d37044c72a8113025a1a6c5788585068a2c5459f8b7100de0a8465b82ed0c3532de3388a8c96e3161457688c0967f2bac4fc4b15818a16644fd8a8f0dba0bb45b84af1924e166457589248d37044c72a869a92b323242ce88b4917f232472788be8d37044c0968cb7162a2bc41a2869b018a161459f806f12b20a843388ca388ba380a59fc12d0b0a0d1459f846702de1b7415086cf0ce21484292893d041e08b42f486571c9e131c71b89f6967f161457689f288af115c0984401940227d44f68e2302de17a42f5864b0c5a37945d082eb13b610044c84b1595e20d14089812d196e1a6c58a806f12b22bac54a4b1595d62802578c113025a32dc1a2869b0b0a0a8433887dc95db0a84338461b818a0d9430a861b0c5217041d78aed07160434214469b8b322c54417806f0d3625660b782ed167d1a6e06286dd05422564651869b021a2bc42f54b158b32031445e889b0dba119c17688850d3617a42f5864b0c5a2c5265bc113196e39566ac83571ca70de42844d59804600446ac4e4f88d2139c2634cb7996e161415086710fe9390e037836499b7168466d4e3789be128265bc113068a3284233859910fe23d403782ed06ca184c5cfc655173e131a650c599123d071665082a7022a04da096c12d038a161465b87d31a3b0a8433887a2996f16643e987a4838b04b40898cb71a3a068c1a284cd1c6e07145758a26838b068c2c283451c862b4c33085d7054219c40e2489d9142167444e41c5913e274c0b7806f0389390e5758a1e9c6f0d1408981a3196e347409684cd1c5f23f4575c5410d9d13362668aeb1ad716645144aeb8b3227544508aeb144113362cc88fe825b044c65b8d1d034616141a282a1025a1f4c2668d6b0ce21f226b9c59d0f6d35ae3e982a10b0a35cc3388d6a8e931d2462247958f3a16743ca4e018f8616743d94d6b8f361f046b587669ae70a842c286710ee913363e9812d022632dc68e8751099a16643e547d3822a) (ReplayFast.packedGroup 6 0x10041768d071a16343c6808451093229ea200c4010186031409d879c8b03160406180c502761f0a22bcaad08ad1906212800909aa01f42698bb701420d6c01181af09a2190404e85990b3a1b747018e0b12b2294c4aa846705da05bc1c7820f0aaa186a324c199095519065db80a106b6008c0d78011030e0b6404e85d10dba19045438a0111920bb40b784511a15190623385a1116e29544f6895702de0e3c176820f0a9e186e6f58de48ba32a54124c5a114e5002622e80090ba21504124861b0ae235ca30dc5410ae21f2a30ac91311e20df447145ef950227ec1be89c88ba31174212800995d600222b8c5850de9133645b889106fa226a096cdad0caa04b222bc91911ea08ae1be88e680133474124807d00121174115444f967e1dda115cae7054e08aa152c59d136508ae2c28591045602741a282a5030210d44ac8e0302de0a7c5b044358b3210be2d08854854b0a944ac85d11c050a962cc85a114e6174445b429f88a2164c543409d99b61db2004c20500fa02745db829f001210ba124c07d054a115c12444259ca216645964249854a092403e8425099610d42ce845d109d10d61a28a63151e249c1c780c51c3a178c2f58dad0c5a10741d6844f0e89109612484250b3229fa212c249158e2a92124c07d054a115c03e82a508ba10d412484cd0b3a03140918345084a132c24a81811096119c0b78571071e142426f8379098e25fc32d865f004200442f386290c7e03941168b9f075a1074643820f0abe0f044a345719296142410785ee892b16744548881115e0e3c107855508ce19a431b86570c76345426344258b3a03144ac8e0314a6119c0b7838f084a0b9417589b30a12137c263865b0c5212541d644cd80fa048c152845d086a09240628345099a132c2b8858108ce05bc28484df06f2131c4bf865b0046008400885e7030e03941168c89041e11444ab4581868a29cc52b8ac5199a29022b8c345115a22dc5628ccd114d1336062834514d225647018a8702de2b142128a4b05ca0bac4e78403067910d6124807d054a117421a84579ab2394c4bf44358b42166445b80c5068a29cc2338570854b048c03e829f18662eda124c12300fa0714124829f0a1216141a284df06f225fc16f82e1054a119c263865b0cbe18fc22e876d0a82132c21a859d119a241c2aa838f083a18dc21c820d1202157c29f4435921a24646b18ccd12090a9615085850ce2347448e424980fa08ae7298bb6838b16643fb418b996e2b52096ce4f121210d4488407d831604b451485990b3a289c03e8a16825b04b426a84d3038a062c11587a50b3216743d1807d0f3d08ae115812d09aa062c1a28249054a119c22b816f099a01bc35282e90b02132c30d859d0c2a01f44ca461580de1b5c30989410bd2083c30a461b80de26744a2820f0c2617a430ac22904da1a5a309c1b10cae071c26381f709be143a2c0c99b069a2cda266c4d313aa274c2ce807d13a1115e26a889d00fa227a152c4d11442287c2ce807d14290926115818b025a134c26884d50b1e0d142cc89d514422284037846702de0a9436e8945041e09bc6368229098e17a426f81b104910a960d184cc845704b426a84d3038a062c2688ccb068a21d447488fb0ede23fc47c806f08ce166447e859d11ee1b5c18388dd05d20d9463186130b2616020c9c1a315a5062e09684d309aa0d140e2818b03261f2c2cc87c90b3a01f43db419389a6064c11582a50d3627ec4f3859900fa27e2152c4d309a227c4547806f0b32167430d8a8d14da0b9c36b89b68457135446185990b3a230403e88b08327249c2cc859d124a01f4489418b825a135426981c5068a0a94115818b032605bc1768c45084a191432a86150b3a393c22b807d10f61ed230ac45700fa1ef41be8791099f0a2434b445788ba2b9a0c9c12d09aa134c0e284d103261f0c700859900fa1f020d4ce7f0761064e0c582a5045604b426a834500de186c17381a90b32167422b84cb10f613440c986d71035064e268895114d626b4107855508d2393c0c9865b19da28da22bc4d1194506a609682a50456062c1a2806f0c360b9c06284d1137606a454a86d7032629cc5208ba10c5e170422b41a9825a13442d08ca8831708ac152812d09aa134c0e284d103161e5c3ce846702de16643ca879b0dae132c3c3877905d6083c2aa8de50c8a169c1c5838d19ca1e4a0c5c2a5045604b426a84d309a200142c58345018a133c0d4846702de1094175818b10f6166408b8e0b131e059c49e8459041e15541fd822d0cf227620c5c4d309aa185426586410dae24bc4c6820f0316393a320c59d13ca389c3718e4e8c2b166426989f71c16393c32d84590bce18a41ee8730835303141a28b0d0b3227cc2658937041e155430a81a90c8215741ee857b075a09b4345862e83531b440d489ee8c2b0e2c1c68ce513ad133e269882e884b03146708de486232d14326422b825a135426981c5054a08ac188859910f613543ee4311899e04b2115c4d109aa0d14188842504561d943a4876884570bb426a8345018a133c2cc861505da1354115865b1c9e1f62115c5e70c520ec41d783dd0a3a35e4136822a8c2b22fc5948958899f13543ef44cb843a1b7415c856104fe1d44131442589a6135444b889b1c9e196c2cc859d0c92226444986d715e2222a188c4d309a2))) (q (ReplayFast.packedGroup 6 0x35c23b1c28317391d2e1ce853e8e930d14172836c87cb0f941b28665001e008c184848a8e8b0bfc243473189c229ea395c9ed0c66295237acd3b054e161407046e986ee0d5a371c0c302691b5e1738d988da313ac6d246bd88d6122a353c4d10e811a6e268848e8ce709f415c82a7059118ce1c78d688c2b003c0118308899b150c2358d9287cb14ec2378364848f091c472891707d623f2123c24719aa0fc446e424791be0fbc47b42258012088e1bb8446819f08941238993019d06b6111829882d700540b581ad0145089626683e5044913365018a1b07d226521f2c3e307de267a1e6c06700360d92112c9b307c228f2067ca0907ca266a049c0931b76161415380930d36033c68c409381260a9c2a18585079a085c07186730475024e153868b044a085c07183bb066a08ec1cb83990125089606782250b0a0a9c34d8d18844b033c228822501c6004a112c68b054e0eec19a853d072e0e641e6823b012735c40be809304490f36067845100250896045813a8447088c1128024866b019c032813885bf028404b820a83c7078c0d7429f8a9a153c4a340e18a862be2067c227054e033c1ca8c7d022a10b41bb844702be13341da83bb079a038416f83650a760a7c6928227019e0e5408a842d18fa0ddc0af83bb01c20a9c22383b5079a0b7c1b2853b053e13342cd859d1a690a7e2688bc682bf0c0416c8356819f0a9c2a18585053e033c0af8af91a49057e14f80cf054e150c2c2859b0b3a16642c884d11505033e22184cd060a0bd422183931afe0fdc1db80cf05be057c22242df8a861614111846f0a7d0a7e16f82a70a8616142c884d1052a0a7c3248d24853f150c15385850b221344345859b0b3a16645288a8313d2132c1a389530aaa185417e829f136228ec21c83911ac2107419383350c651a8606b813a8d3713443384697857209f463744cd87260fdc1da42df8d160d6c16f82d909991a2e2a184d70ae1185620786148cf30b641ad429f87260a7a319c3c90c6618ea334c669097212fc4db4669951612f44e2465f8a92153c4ae46558a2e1a82326c56b0849185606b83bc8013002458980090c2a19262078619851235e230ac0170849174626a898688170f9c1f889a0802f102c00480170b260d6c16f872a881700241ca80170ba21cac1ab837908ae102c20786148817102c5b68d7901f60d02309c16f0fad0a7e1fb8ce2822f0794285401780122c4c04e81170ba22edc1bc81a1022e17441ad82d905be00242668016830f294c2ce8a68802f045c2e8835b002212540118187176e025c0458379002e380c7058ae712b201bc0b78c4b053e313a2e8c593001111ce2b284730a7d005e00b8009162602722a8c75105310d966c5829b03da06ba00bc11700122c4c2c9835b00462edc0508379034206bc36e82d905be004414b801706ca25ac1dd83dd018616642d085d113da295445b895702de083c137854f045215441748477136a0e441fa8a3e86cb164c14b8bb706f206841ad8023014206bc17080210542046c6c78d8b041a14c432485990b42174453d88b712ae119c257816f06c9170613787fe8b27151426986ce899b035c1dd436584de1a9a0b3c3e9146d045e08b87f5001231f41b28ae70a8a1b3c26884d302cd0d9608b80090a8a1b3c26a8365099a32344ac44cd8a8a1b3c26a84d309a21854204895886cb002408b85450d9e135466584d109a60e5421486130b82119c086834502de18646468e0b00de0d9472784c70b3a137c2c98a79189613340c38159094918660b784670a8a1b3c26984d1068a185430c806f0d4a16741748409136518662048e0a8b83151436784d309a217046468e028b8318542048e0286cb198432f85c10c320d92309c395068a23245008a9502de01bc23386a505ca0ba41da840d139d045e0048c7d022e184c320c5990eed184e08b80090a8a1b3c26883451942166423384d309aa23d443f806f0c26239c646809c8c270ba459d86bc822f002408b85450d9e134c2688c7d02ce337a08bc0090a8a1b3c26984d10b32045c0b3cc8d0812185208bc3950852151436784d309a2001426a810d022e0d142e884670c82059c2d089ed116e255c037816f041e09bc11486130bd1190623385450d9e134c26a85a113da22dc53d806f02de12bc3528bab05ca19341dd85bf018604ba30ac395076a2db416c8047061517be26886ae8b03158c29f45519c1237921b2c06f06ca04bc17280c3077513361ca8049008a0eea24ac4d11ab10026004883d0b3a1174419445789a21422228c54308031344367429789a22edc1ad837915b635620d0c4d515b504b6362807d964e1932004c45d0012135403e84d3176e02841ad8023002213440c382d905c20de43208c9d025a0a5c200845113ce167426582ed116229d40d0816f1a02343c24c8d0688a316745364401955a185214bcaad0bdd04b603e800909a60d6c1708bb706f2190464e84d50142008c0d7801109a2061c16c8ccb068a1004096859d052e132c556849502de11441768d0f0b26342a228c9e51316139c1758d0e852f16745268a6b09960e3c23485511c9e0a5c4a8412d825a19142ce8d871b8636d437482ed188a34a40de8c668803134c1ad82e1176e0de464e856b09aa0284011801109a2061c16c82df1996163c22b858109962ab40d084cd02de) (q (ReplayFast.packedGroup 6 0x27e15383cd00120a7c00a85ab09a61174224809f06ee0dc400484d300f7117403d8d7c8b570bec21585ab02d2186c2cd8a468c37119c1538553087235442cd88c50ec6004c0b785d312be1b746c782b903460434165841f03ee25cc31e45d38eea083c31d866d083e18b408686e3075916ae00a85938b3629921a1c413068510ae0048a4b145e2a9c1c6812d0222273a1fac5530aaa252200bc4d306e2005c1bb8ac886a30a14164429f9b620022096c2eb097604b214dc09708910056153811505360aec15383cd001204541b28da1002a028c1a8843d085506ae175898e82d30e3c1c88a0881271b946b4400982d2024c2e980090355088e036813a82d3002421285ab0c6a119c2e98169043a083429e80090c36166469b88b712ae164c0b7826f13da195417282e9076a26d41fa8223053d19563d682288c6b186c2d585d302d20874294820d0012166459b8d25116e255c112816f04de2dc44f6461b82d2085c004809c8b2f05bc6898de4834f3694167416982d20024212416982d236dc2d5859908ce174c0b4861b034e165c45b41a780121b746c781a3021a34dc51f81870b260e444f68347034e35a22cbc63502de16ac23385d302d2186c004829f853e166451f818712ae0e4420742958caa11f20b4c00902d210920b5c27d059105a62d586350ba60024153846702d605a42cc8b37030e15b445b8687071e05bc207829512ad05a60b585ab0ba605a42cc868682d7119c2d586350ba6002415386d50b322cdc69b81870b2e08941c7816b12ae12ae2a784aa8dab119c2d586350ba6002408a81691b1e088c14f838b0b322cdc25589568d0f28741f18a3e8c6b18d42cc86868c3705a430d447388e60092343c5d30ec6246231ac5d300121d8c48b46298046060a14ac2b90ace0a520b4c2a7079a045433283651b161d440b4461b872a088a2e9c5a10b5700242d5885282d70ae42e94169854e04546c58169004637cc1cd843f085a05ac6e483568ba7148414a45ab80121674437455189a60dd21cec39d1b39132e1768c4519ae2f4a255c20f04de169c59c84770cea08a423c8574888712bc426440f841e09bc31a429584fa1542112c4d30ae10026666840f0012132c04982a70b0a0a545368951146e29cc36a8a15071a19c44f18dbb121e089452683470872107431d877508d221ec53542958012024c15385850b3a168c549867113ea0df426789ba8013103c6668008845739dc1d740098456132c04984ab1b761e5422185d30012279c4588a171472244c52782ed02de10e426783070302342a004c4cb045612ac6dd87950ba618a40048935110223344a38941068e0bb40b78439072216ac6f24009899608ac2558dbb0f2a18a423385d308860a5400480930aaa133c0c08687041e184c36c838f0f36186a36cc9d114060d1c3da4687860e21dc47588f70f3e1f02314c467115228c4506894b120e1e4c2ad838d0ed5174e51f8a8114aa246450e83910ba50a5648a82951a9a1dc4233838f0ba6166c4f48a3b12a60d1c3c345d388ce28fc45b895713da156c0b7820f1bd631122cbc779150112ae11584cb054e161433882951a9a119c2558771071e36ec68c828905920b3c15a81f70c52166c4598a3b12a605bc2ad84390eea174c31d86870382107426285968c5328fc45b89570eee156c0b7820f0ba6147c0e385ed00da08b4061813a8957161415386711a9a0a5411581150db237241c5852f0a7214f41e686651b160d940d1875102d60d44215837b09561adc37a865b0c520a242be8773026908ae207822a8d1b05bc3ef422b999a167426582a70b0a36ec3e18671044a1f64267822b0fae1db4107868c8faf1674434468d8b3a119c3eb868d13b60df44d3468d871e119c2ce855b07be1a3459c834705d626423ecc9e1121a28d44a78a6314260bb4107855b07be0e342338b388faf167450589d5068e1a323e1c5a30b3a346468d8a49145a258410784670ab60f7c1c68b3905d6133c4e647c1871e0bb41a38de50c8a36b420e843100120bb41a381811a111ede3168bd28f6b10e468847ad8dc237923cfc16f0fd51e1e21c87868f370bb4175898a8f2f335c6f2468d8ab60e4434645ab8b56191203ec07d18891e562a080930d9e137466682248f27241c6d789dc8aa308742a88c6e8f0f1dd44bc477994aa27b40c98a1c8eef255c51f877712310206040813a8e630bac59c46b794ee1cc45424225854e04542a086cf0b0a089433886b708551dde1c88775841e156c31b468d9b52358a207c68d0a5e103a3b5c20f1bd5103e06b840f076d19c626986708deb119c2644223822a2c7c111842c8db304542168b1f06a2111a1b5c36b026d1b1e0b786c681e303c409a468b875e335c362463382de388a0c9c34705da2f4c36c862b021a195c0c98d8a8803335c240409381261bd21f2c2170ec5061e52a8599030d024e3b5809310660f9408a810d09961dac3458543054e0a2466682cf059235ec0f3840105120a543b88633071e18ec314820b0152040c084877381860f741d643e5899e1a2c04982a707ca1cae29888708c671dc439586330b3627a23b8ca550b3629423b7c2e71aa60d8c630476b8d161bd42a184cf08021daa3b6c93f06fa24ca115c59d045636d23b5c5a30b3a27fc1be89cc8ed3025c22346b7888e025c35b4765873a) (ReplayFast.packedGroup 6 0x1b9e24b881c8dcb11bc2bc46e38ace1d2a066c17d01991b7e0ac841e8db308546ce41c1834a0702352c5a90d4a0d6236ac2f5072e0eea366c06700d2362a2bcc4d109110a5e0358296826716a402c81330af112de25b88628d4b37a43ed81bb0b49176e0ad81b286370ab418d45d5842e08e22cac1a51565125600f8acc88a301242434007855a001c268854306bb164418dce59026d0a5e16c802483130d6c23682d9091900ae10281e0800f001c15684d10a86164429b8762800f11442a184d1055a001c2c885830a6600ac5988297031107b63fb85990fe906262a184d1055a1644299848d00862cc42ca854309a20ab42c886eb00b215e416285a9026607b401a86a5162e38a2015c54309a20ab42c886eb005609b402085230e3205fc35281888057150c26882ad0b221bac2dc802b058a2e12015c54309a20ab42c885830636016414b8085092a053c015400789a2001c15685430b2214cc24440078082001c13682ad0dd613442a185910b060d7438c82cf02fe008c0ac845d1b0204821aec54309a20ab42c88041000e09b41ae85959c0e1c64045435d8a86134415685910082001c13686eb010a05fc0ac835d0c0a033c4b78537083e37ba1aec537055a106420f80f19bde0b22003c00701e10b5602181fb861211b424441ed840a076c16581ed036903c626882ad0dd6150c2c885330b7215e42468b8300b20b142d4852301e2062609e83488267062455840f1970601646e786a51b2a02140d98ab0800f0ab437584d10a8603c42c881330b7239ec00340f18dd603c4099cb83055a13442a185910b722f3402c40f1855a1bac268854303f604cc2c885b90a5614d415680ff01e218141ec80ce83f71bac003403583ea0682003ce6900820ab426884f90a8616442c185c90b7216941ae80350d9a05fc0db8085040a0a5c2d480590baa381416a8595026a373c0fd80ad000e176a366c2ad026a1a9600f8dcc8d0f260c02c466d814e137231ec5430c7a150c2a4876485bb11a416e40cd8562033232fc0eb083e2d2c32ac1f1033518fe0fa84f68b5716ac464463d842a1b3231dc59d103103366b88219019918d62b285d3843e14fa066c0cd047116ae55281a51311165e3738d5c8b270c9c19c8be28a93159c3a344cb891214ec11b421b8812118210cc2190436009210fc21f0995137637d850c87d7223c45a83eb113d132e1108024895707cc0cd447788a633ca215c567073e088429f441f8ace371a207c08506e10fd606a823c87572d4420c436b816a02dc29f42bb8576028a1b2c9c50b3627221a7c37115920d3c6c0429f853e0fbc1f189a0853f265c1f48a04844b158c251422387ba11820c9cb67045105a62a4854d1491027e0b787dc80fb119c2634017897a12e44104005800a0024230840900110056351870a800b19cc04f83e5000a005c03e8d6b0cbe166449388c312ba298c0b7820f04de0e3c111400580120a9c2c280150a7a14a40028590813f005c03e807b8ad60bea00bc00900fa0a9c2c2859902d2005c29e820d0a52085c10e8591044a00141b5807b110a253c46a83ab127d01ee1fa838f013e0a7a00bc16900fa16643398009054e1d8c00a836b002e22144a788d5032605bc49f836509a60b94175845d06da103c49940178012389415383f503260e3c04f86df11ea134c03d8016881f0ddc5a4844887eb22b4486809f02de09bc1078655071a0bac51a8b4913550dae23388ff128a2284509816f04de083c363854f081e12f41c8899d1692282a0b4c07d0b3e16640b4867312c105a603e856b1aa2167c2cc82a70b0a05a429e8529042e164449584dd013e0dac1e6c38f14cd05a603e856b1aa2167c2cc8763002a24ac0b48a66853f0e3c23388d5053e23d200ac115002a0f321d5c16f09950a7e2a78c2e844708a42f584770f6d05a61c7809f88ce12aa03ec009054e161403e853d041a14a410b821d053e027c112859102d20014111886708ce211c1c783ab169206ac1b28b3902de23242aa888283570bb40d543ab871e119c1d58365167205bc1fa88c887570bb41758111131d088e479892511a6242c49682ed08ce0e3c2aa8b38800b04542168005075505a600482a7113e1c5c51389d311fa250c517816f08ce0eac508834702d22d244cd82e90b2e1a94061822282d328240b48786875738941538115163e10f430d81a6813f01f414f8529054e16142e982170856354417d80090b562d2404f83ab071e107c175812d06ca05bc462409f924a24a4485809f11c910ae10e8529041a14f415385850b2235441b582fb00120a9c233842b07ea164c0b485a70cda189431f83ad018604d40868e7508b90dae153811506d610b22e9c4dd0b2116ae21d8df280fb01f421ccb730011107e4e7859b13950eae2c98a6886cb1e5c5e9416b86722ada04fc38f025901f604f829f0b560d9403e8a4513f22a94530838d05da10e41d586251b5a107c08683cc80fb0a9c23386350ec605ac0c982ed115628cc03e890a82d70a9c4ef89d911e605a421c85530ba624f415c816a8c6b29a40c98a008c372b8c23043658012027c153811506c916ae04f829f1412289c4e98467079a043408a8a1102d20d1c6b4863b0c7a195c56981a30dba250c3ba876311f90f3600482a706cb0d946c58bb3026e003c7068e7b059d01f61c6816f00f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc62a8c2d068e043c37b478b978a22aa203c40708c10dce18083728eaf002c00d81848e6f134c284472b89b635b2160c5310a76128214ec32d0e6d090e36186ef053a0b042198242853b0264377806900ce0a743958ace83f307e40e047258e4a22a2391c53118a111e6603847918251bb63048316853b01a403382a105391b36034806705462da2360c4d715d91ac67108cd28d53135c243466f86022dfc3374089814e02220b9c46f02e619ba309c58d059d171e17686c48887166447343eb85322b5a123c24711f90ea6294858d0b1601a403286cd03ba00621c1c59912550a661948bb0848f0bb447940af815e039a092c599107904161ee8461020a091c09285470a823372092c3ed0a8e15043fa4105848e0ea41ee80c3024a041408584430b1a171c35486b1027622d46bd846105320fac390807900fe013c1ee85430a4216342a3852707aa0e0c5ad8acb1746074c0c282cb02b20cac3428b6b196a2ea21c1c5430b1a15142c58547061e008c0c28383058a093c0ed43eb8a86151c0c08b6285330f7408288b51af602e42c6813b0d52042c02785430d820b2c14c861307da0d041f542998a4214a42c685270f36072c14c8dcb087e0f52309c61310951b06162816d0b1a15042c5824f03b6002415f81f50a1a34ea358c247018a1ac41f685410ebd1ac606283dd08c21d5a2e3c0c307ba049413e810a87072d040a08b58862b146c11442478a82088c358412587ba049423086c0824b0f74061858d0752091c2218b5300be0c742a18545024a2e9422a8bb102a217142e386090c460c543918382824b048c095812507ba1184030805f01861e2c1368107009a110c2c68af7167a11540328087156a2b943d386ed0f360b3a3c5c44316a62e4c07a813f1641091e375813b08c215042a28547048e03144d287bb07de1e2a41ac5470a8600ec0c2815b030216342c586eb0c22077240ccdeb08f51fce2cd8a2e8f172654062878a8fdf0da4187455988ca156218ac2d106291e7e062878e8d831504358c545166d0fae2a385410a8a091c2a183eb02de287c4818a708d57166c54a46a98a5216343668c3e88870f742a08443119a21041f68461107d110e1ee86a90d820fbc1f684430d52150c2a085470d561e7c06287f30fda1ac425787ee8f3f150c3ac84b9095e1d74358875a8da303143ab46ab8fc603143a7444388c2150c40c884b0d56110a360c3dd0d52030c2a185410a8e1fd436186c1018a1d7c36884b30f3e14842c58527012e35f41ea479f8a821b04361858b196e162c3cf85108da315041ee86a90a8e1fd4062875f0d821b0c2a186ab104630dc368886a8d57030c29285210b1a149c1ec83d509421aac253479f8b1a296a358c58b0a1214945bb879f09d6018429285210a4e0f6425084a701d61ac2368c58b0a121b44288450b89da142a358c4ed0d611aae1bd81f30d5604ec05283408d57013c07586b08d53150c29285210a8215142c585270d5220d4355883b097212f42578839102a20dc25083d506f613b4051851101520d02466c54510611e9e2a285470f4e24040628a02852308440d28290919715146b646f983e21be2047c36b004900fe01f808e9183136424445498a9200920a4c145029232fa099c5890b0e076c09948bf828a04f45e848bd8726159c07583d8917715143bac5830b2100de01b87748d0f1a1c16c805891730e346d348b1856e084c14644f586f613d242fc8b110be04a466248b58b1a04d2458c12b10bd22be0ac825b03e20662456c8ad0252049462048ad986a04ac66448a991523052455cc1918ea049c64148a99902049c639485f987a049461844b38966216c43584ad10c1215e42d809f0fe912ce42f88590966215a42fc4af0972217a358c6b1014508d61548235059d13d60fa84f491470ab409b489d8b32210a44ccdf10691225e3318409021604141db827d017a03b244ac4d509a6223c037898e9127096c12882cc9123166c3e841eb807606140bf84d9090d05860b081eb033122360c08147042a09dc15480450471222e192894c832b13540ca48838b1e14420cfc1f3033d116621e84588d270314349488181d6042214ac51305290fde1fb8daa90ff065c0bf46df84320094064823884f709ec5cd442984f2085436f887085c314e4214842d05c21ba236cc5470db121ee154887690f309f4166487784ee25c237ac4670c96195c37a847c90eb160c59a487380920a5a438c2790cbd213e16b83148fff02e45e543c9871a0f22380c701086e1c323f0c2fd0e3d1cf639e86b28f8710343e147db80a2013c3ecc53b0a5a099a3ebc2110b4d1bd637a816d0346076a3e1c2fd171d1f065db84d315911ede0c281830f6b0abc348c21504f208e21fac2b107e916de26d85b68cdf135c59845d589b22c922b0c2a30ba912662b082810d21063e24c866f031d1eb6199802f00ad1e7e20183408f37080c0ff80a28f2f03147244795855e16423c9c047061116f66e285bd1c911e1e57a8508836b07840ef81ff03691de603c8abc86e7019403583728a93087c2a4477781d2099a3bac0a501151dce23682f5090d1dc652589cf07c228ba0fdc1fb091d1db61ff873e8ed7127c29f4765855a04ea3a5c38f075d1d1e2b284a68df71bec0ee45d38aca35942e94717872a0e646e5470b968e06d237dc4ed0369) (q (ReplayFast.packedGroup 6 0x14ac39d432d803e00340c1432b882e1c12089c4d502250c5e176847a85af0aa45ab42d3855221ec022869085a3085413c8b2a854f0acc09a4291804a03243db4251842a09e420f424f842a11ac31e86a683730b644bf405f80be316c62681b918ad090615082c883fb031420e41ef8a861ab20d7c85f06662fba001c0510005067e108816f052206946478129045906762a38794831f0bdc1de418d85fa0ee429c871e82c706944584157821a2b620aac0c70e41050e2cc885481f3136c20740b98a7614b413140ab855a0b2a02fc05f1a4606f4682405f837e06ec681405d83ca375c0ac8e15041622342f7804902fe016e154869080030004127402f812a0662001c15911a5000600080031811000660a802f1bee00041df805f17860ca42f08318800700bc6fb800300020efc02f8bc3033a12446df8c14805f16b402f8bc305a23052000cc15017203b411f805f17860ca40178c1104b6302402e85ad1bfe1784000402f82823012001cc0d00be000c0fb80aa80073054001805b1812017c5e185d90656307c0178c0b00d207bc051804f049d00be02d8c0900be2f0c00183290e3612442ec8c1f065600bc31f8c10805f016c604815700be2f0c194805b181206340a58c0100b6302411f8241005d016e02d81f3183e0944001405b80a2000c60e8243014630540aa834a800730340018c1c805f063c6074003800612440b18003092e3052001c02f0d7200bc02d856500a21c8c0278267182a017c0018bc280b700bc0288c09009e300402d869d181d016e01782c5009e0b4c608402f81f2050c252814301f2090c74c8c150582017c5e1832d048602e456f8add00b6301c6eb81590aca234c609835f005e2ae20a1c14302c70674604415b82c6066a02dc05f00b62f0a0a1c05f17863054196871a81f3090c02f8bc303d2028c1bc8c17182a3a2430785b306720f4402fc19f00be050c606405f833e056c2488c1500be307c60e8243009a0c9c28181af03e6028c1bc80f9182e187c16b86ec833f30740548c0d0a06305419383a518020f4c2ee86210bbe07f20adcc15183a30140ad8c09033e02a4606847907a61ce20cfcc15183a056c604849700be307c1218c05009a067c0d78c0d03d211540518c17064e0dec16b8c1b062e35d473c41af9812090c02681af0656028a0d7cc1d182a125c02f8c1f03de302c70c8d8d03f9067e60e81430a0630320a1c05f183e090c602804d03d2028c1bd81431835056e02f8c1f180a236c0cf405f983a017c2498c1480bf305460e832700be20741538c19182a30740aa8c0d064e13ec602833b18260d7c0d786091836187c0ad8360854f305460e832709f6301445a861f0c120c5c18c82d7078a305c1538c0080bf305460e8155181a02a419384fb09be090c60284a51d32017c2748c130676306445a861f0c120c5c18c82d707820e2460b44e9982a137c252805f183a090c0aa8c0d01523a6419384fb180a0d7c0d786091836187c1bb836186c2305a02fcc1d02aa3034054805f00c511e619384970bba187c30485cb0f6111561bc81e90ffd0a9e6028143027a306c1538c0287a7301422a86f886bf0c7c2e640f9980a0dec60d88d108a603e2195cc1506560d2e60f837b07a6306a0cec34b03390b4e0a58c00817302e412742518656305205cc0b906bd093624e876a835f30540d78493183906be60a82d3063a0c5c304861f11ba39e20adc06b06ee301419f87ff03ce050460840f98bba3072029c15b039206ba001c23f05a216b46ff80031802014c604824d02963042029c32d092e0002001c05305a216b46fb8003065a094407c8c0906821b9a168c32900b9000e001824f874a3002001cbc306521244743800300ae16cc3118e89182e0b4418c80f91832301444583c1049d0e9609f8c0487130ddc60d434b91b6301202fcc1d007600f435e803d182600ec23c805f0662206a02dc02d0672016c2d986230b5a180c6fb834b183e13ec24983891bc23a2460b8377183610dc274434b805a0ce402d85b30c460dec60d8501069509a602882590a7e09a405e8d650749237627d8c1c91b704fc0a08c0104b630423ffc04d0152028a153c7ff084604ec1538de6831b06346f6805c91a709a46dc48d1864e307237cc0f71831178624b8c1c8bbb140c1c445d9865232d21e9c14318090f4602e8bc286bf300c09e8c04865730740aac1551d19093e1af824e82ab124c19384ff0bba17642f086090c06188c6c1831909d205541c482d105ae10dc1af8c17049f1ba460d418f980a04f40a181411806306c6088d7b01ea03e41df8bc318323054195818f0c1216bc74e418f9af60f441e98adf15ba17740c786f91811063e6bd824f1816305407a8bc301f2306419583bf00ce013c0c78c1f0d0a0b1460681fd09f22aaa0c7c18f1c22000c55c418f82ae063a467cb2f1c8d217e18f832917d11cb642f872c916f168445b48cd8a86151c0ac8184916b11541928388870b010c2a1854507091fbe02380e4870b0b643f7436186c20e12455c0650eae077a1e1c3c3020922a670d8e1503bd10761c78b1b08391c3e2ce8760817f02fc08c47078e0e1674387483986522df241bc0a90f7700f403147a78d3e0c1a121c2c7048516061c98580866b038c15883348f370e341f183ac86e7135c1b946f7834a01ac032806900ce) (ReplayFast.packedGroup 6 0x51c0c287b7055e08cc13c86bf1cca13a205ec56502b2310c2508147030a11c415784c8815f02bc6eb8dd902b200ec0c28283059902be039833b02b201346b3819903e602846ec8dd7006202f455d82fd08ea0cec3448491063a02bc0a481bb089604a40a58503039904a622584fb025207362ee861f0c8615bc2604129825232520ddc50f088e1c6c2818ac282931a2428781490a0613ec0a5cd330296329a0a4ca490b32291a057cabb05fa143c19d8689015e118438d4129878a052c67a40bd817a33dc0a58c96817b04fc0a08cae815f140c27d813f194d01ce12181590076013445780ef01ea01cc6eb82cc815b0d342168448815305640a38185055e08e2039c7b701d20bfa02ec8cd02b21edc0838483090a0be435682ff04a6030429f85830cf20162028ce05004d00c6305803b02b209340f98c7b0f6e09340f98c7b02b212ac24e8491093e0174054831d0c1602b4057803b119a0134178848505f202f40348aff0d5a0bfc21580510e8a09a46348cbb1922385c30385b50062309c0e68036806300c40948072817b056412684ab09220174054831d0c1602b405780bd00ce01940a48c691976329464f8c91184e385c01881bb02522e2c303414983e6224c63d40bd890a0bc412681f318f60564255849d00ba02a4056803b119a013435682ff029222bc05e80590c69052617f82f1095612740f98b23085601443a28c9102920c661bd8448849b017405480ad0c160cec01d88cd02b20134287824d0e76386c0cd86550132028434387b70502120c17e82ff085603a465e8cbb194a330464f84c509fe2a8452183e31449093602e80ad1bb20b346ec80f51932050465940a98c16056401d82d9015209340b081990142039c0a38185055e0d5c1b4836703b9039e16c80e6849b0b64305815900761cec0cd80a10f6e039e17c835681530b6401d804d02b20a5c03588cd03e60de463d8e97043e093417c873880bb182c6eb80a900ba074413e8027115e0b22057ccb9115e33f40a08d46815b04fc0568dd9029633e2056c23f0c160cec18e815900760134057819b0caa026405087b705e20be417f8357015a039c0a58d4681cf16ec07383c5063116ee2dd860f06320f14427814b1a910c660a58d4a815f04fc19d831d09221cbc05785bb0c1e0c641e28cfe815f1cec24e823f0c160cec01d88cd02b201340a287b70e8e02bc1e28bbd0e8a33aa3a3cb1118ee1d16178806705fe030431a473b8e76182e305813f0e89133605b80c9099a06123a2c7450c1600ec4668159009a1d1c0778cb304ba09543b680b30ed51db659188d300ce1dae09e8c908e8f050430547459bae376407d82cc8c1703ec3058dd71bb20b32305c33b19fe33f40778c99078a03ec01d88cd02b201343058bfd0caa0b32305c23f16aa0c7424885650632182c6c2814501ce333c056806711a60bfc11981848e77310c39cc15900761eda391c2ab059d1c6e5038a83148e0f7c515470586261c921aac8bf17ae04fc5e742938526326c09e8c928527051409f8cd080a30144012819b03320e8c266424d86f212ac1aa83a3049902fe14980be805f00bc031408f809a00e404746f98d1a1fda376c59b149513a629f8239016e234a272c4e509d11b7e2888371014e0db218bc2ed06220c5a201c3771b9e00844c1436d86e22fe41b640938722043c049439f8b1e1a9c0e8851086bf10241da40b5881a063a00fc40301d6041c36f801f073e02d41af865e8dcf1e941f7879081cb008400880e48dbf03ac08388810072039236cc8d90f0a03144b646b99b2a1fba1f9c3f316e9056e29d815a8d5b14ec11087448d4b21bc2ce885287af0e6c5cc8aaf07ad0ec61d88e7703e11a7673b822c8d231684345c59f147502ee05d80ec8c7b046421646218b4627f206dc5a10b3228fa065c0cb01b600921afc56306bd182619388388b0315142c041338b0a04ca195c2ad0ef1001623a800485030a0419546039bf21a922f0c4d306d9065610281948abf0fe445e402b89aa00aa19bc2ab036900ae155802a865f12f44ba4325808a36f20d7c1af064a217a0d7c1af065e0cdc5f341af835e353a1fbc55f07ed177e26a88ca8ae3002426d85708bb3066c70a846f09110f4e26a820507a600aa2aec55d15761c743a081f318f516b62d688d68b9b136c4c345cb89aa36222d9c5450b2116b6661862a8afb14241bd878689cf03141d844e589ca2a6c2738aa089cb138c2728a9689d32a7c55384e11549132613c86df01b237020f8c2110459056e132826703e2056a142c2a9050a131e11b85310af9024e1a38093098d128e15c821d1655124e214887a88f705bc32385e5062b0c5423e44798172128a1e9c181030a135473641f586f6228c03382ad02760f4c27a81a71cf60dec0fa88a3055a0f4c27a8067034e38d408a8e3088e721ac22ac59910d9107e2cd886e883b15ac69d43d391460f4c20e8e3487a7013c1bd841d08921db45bb83d2883b01440fa837b022a0afc13e87db0e8e18fa1e9c37b0c7d064e108819286a30aa41a841b986ee06e21e8c3d107a620aa207c01f00461854360830c87a7209c1e882e710350f46409882687830a0c22043bf850615821dcc2ed0d150a362648e6b05190e9610a86d908e50e2615584d51175046e059811a86c3068c36e897686bf100c1ec434b8a42))) (q (ReplayFast.packedGroup 6 0x117216dc05903dd0b161028cd2832f15ac1d080070816150c12185650bde1a9c024819700420bcc16d82d91ba60a2c38e8c430676009c275858900b2180c16281a6832f17bc353804908d6159426885430486129c206821f032e1cdc66986df00ba13ac71087c0822f066c2558116881b134438f893b09110c762a1824305fa0c7438f40cb88de032a205c599096e2092202c73709a6101436f42698b0a09a20c5c73709a6062c36f440589be1b4a1fcc0230022060a1e9c00d01150f162cc885c87770ab4350432f98420ddc15b424d865e0934197881a874310d408882488733102c4d7434584861cdc66984eb05810ade1ca863d016610b2152c4eb09410a6e15583d284931664124428d8242180a13cc83107ce20ca12cc58b0a21094e0ed839903b9092641284bd10b9047e059811e843b087415c8aef1b1d090615c824083d315940f381e908f108861108776835b10f422e4195871a031434e83ac83230abc10a87b504f20a6c11b40a7857606b201ac3670742273c4988035054a258c4e789b904361e3c10982b7133606444728249032a223c053822d0bc617d434081a5138d06560ca826d0e31065612989a90556160c26a85910a4e06444728213056e1a4c2f185f51c761a0408681a3085a06541a2816d04b2271a0c8c2531352160c10982b7166a064444a888f138e069423388b1051a17ec26f81b1162a070a129c2130aaa043c1c78e3b0bf218dc23389c6806b0e844e782a506ce0e844dc89cf12c60e9414188e504da0ab449882b7006a094c086861a806b283c01a82be8767134c43a43a583d639c44b743a38b32397a1d0c599104904de1598085026d0e7e2ce89b086d706941b543998082061212cc2290bd2195c12c81a086d70d1c1c8810f0bfa10820e6c5df001105de15783bb039a0e641cb817702e200921b4c2110d8d0d9e410859f1045094e4b180a71c5508c66e588a2814f029c47241498566094a073c2310291029e0b7888e811b029c0464015802a039a05bc015016d017600a805c864b005419240cb802a032a127c015049d0a4600a829086830054207433b802a0e9218ec01511a50bfe00a887285fb005458c41ad802a06b214bc015052d033600a80cc8577005415d4219802a086210fc015043d069e00a81a685eb005436042f1802a0bfa166c0150d090b0600a8da4854f00546be429b802a199a140c0151ae1028e00a80a2804b0054012426989e200120cec4db0339096626f807c84ab0ab4338425389b602140ef424d895e20720d5c99b035626e2124c79f133508ee0bc84d9099507ce26b8b3483d70ab416741cd83e608ea027c2eb08ca16b2026c06f038d005602680150b421acc0f5804d002a1664351870c809b333414481cd009e013420b8108839b0a24027804d039a105408441cd8d461acc3808404802b073400a84130e7907360e6801483e714f41dd41eb882607360268340832313540ce418d9046216c258886081bb0a0c06e82d7031a10341548dc10ca60fe40c841bb8552387a0c8c0bb059e1844081418d81ba194c29e83b68293012452e40a181420afa094cc470c122fca083c40d0319039e2a2836b07660c92063c46f02b21222060ccf1027e32aa05ec599049102be3348a8d0ea62a82047c0eb020d005e047801718722162047c86b186e208a018ca83160e2862017c27d02c1009e01d802702b218440178031046a016a018c0270076056401786ef0061014627380c50d3900c6026803b02b22334013802f00c6024404a8e13017a127430880971d2e061402881290aca00c44bd824b04aa0b32018c0e7009a00ec0ac88cd004e00bc0318091012a384c05e849d0c22025c74b818500a204a42b280c702fe00c437582f3043e0094047863500ba02bc39080c1029204043c5874e8293041c14d845d0831039e01d8159004e18440bf8723009a00ec0ac88cd004e00bc0318091012a384c05e849d0c22025c74b818500a204a42b280c7090a05fc01886eb01f63814125810111a614fc4bd80c10e421c543c580e702921d7425f875e829332f409f8cfe82530bd42e940e7873e1bea018c0270c2200ec0318097017a3a5c04a8e13093a056401788cd006205fc0c28051090a3622063c25901d60174134403187ba1594048804d042a09e402e80af0a7e15fc01840bd82b200ec013802f00c602547098091009a02f2018cd65019e0a6c22f4027804e00c419e40a999de31740938ce8806303f40ac80a9004e0564018828300a102de6b283ba815f1b8c2a440ad8b362a42018c02702b200ec0288031042a06640f982c0815319540c88bfd10f101ce2cc859f13fd01762c1853f07460e8401240518076061423581ea806302a411c858f0d5d009e0ac804d0062090c0288191050212ac5fe850f09660bfc01d8483119a19540cd80a101ce01cc19d805d0d0e10ac140850f004e02dc0568d3a804f09f4013405d81660172028c07304860cec0ac803b009a02bc09482f105f20bfc0a4817f03762ad406381cd00a201720e6c0c7054d06ee01d8159009a090c05780bd0252127446681bb0e8a0c6c6f841bb809a00ec0ac80af048602f409482f1043e0bfc2b2807300c20cec0dd8265020e1a1470784cc837709f4057414b87c60fb441f414985521322094c04d0076090c05780bd093a159403988cd02b2) (q (ReplayFast.packedGroup 6 0x151c0a240bf802e0b8c1368547044e08fc169821503ca15941398053127217c436e85b1017e06ec0ea810903821c4c25241d585c608542a382d30aca016c0798267028e05160ea8d88817f033c20c8d550f5a2fea05dc22704ea17c42d8826d0882187415481bb017e02ec1aa80550cfe00b461481451845070e11e80391baa018a0b1c2a9011209b40f4857b0a6208dc11c8045086613bc6bc8213019203fc1678e2103ce058c23c80c70392014c0e1832717ea13ec43241c9841a0bfa0b1c1e7008a13bc11384790392364410581f302c61bc4106c2d902ea0c320e4c22702f207240f9830d05b2058a0f9c20d03e507a61548e3903d1017602e811a85bb05141e34285847202ec081412985520b3a054c9c30151031e063812880ab09d42f885b100a908362d885f104e9011e0238049047907ce33f8333067231920f4c28501fa08f20b1c3390652058a0e1cbf717be13145ff41639abe355c2628d2a82c3172418f85ce825b164c5f283291a79030617583110d9502a64df89cc811302a4109816306ce06ec1548283059e070410980c1025a05843f983e114961eac27184ab172a03640f9808913b2317c106806f1149058614182a9059e06ec10980c1025a07040fb8b911a8607cc27187f30fa2292c25580c3041a0132096cd51025a0f8437640c183760aa414182cf0382084c3e68a4714562a9c255838d07c2154c0618b9103d20eb431586250c9606c42fa80c102c22a420e0c4f508bd058e054821306ce02a40b183dd042604b444883dd042606ec1548283059e07dc25580c301fa16e40f987f3041a1bb4026c38d075a18ac0d881c10c3a05b42cd8a01009a23220e0c3ad0c5606c42cd8a01119216ac03781c2825b35440e0812d0d5507061c686ec82c70f7410981bb05520a0c16789cb0f9a291c51584ab071a030c07e83ad0b7218ac312864b036217d4553855305ba0304548816109ea11720b0c2a905060b3c55381f7041a23140b0887b048205b40e0898482c32314141895f02c6261430e81610949083615481ee81830bac0608de5041a05b41e042dd948e272c27284ef15360c4c69f421385520a0c1678499082a131c30884ac815302a469d40c188ce1cc2054c0a9050635e2054c6ef050610cc05480c10f72166c3de40c189de02a414182130f3203f407980c1088e0d42109c3dd05060b7410984471a8a0e043c484370f21111e27087c684271ea410984370f9d02a6141843309de02a435b8283055215ec298823901e60d46679813f195902a614180a90f3203f407985a30183127c22340a9895e0d4416e84ef05060aa405f857b0a620f0411c80fd01e60b3c71080c10152164c4e18476895f0b7414182a915c214c41e0823901fa03cc07f82cf017e388406080a90b26273421b89a2888f16744e642dd86a2028422342138efa1e343d487c50f021e8410982dc80cb0194035836e83d313940f444ad850602c2255c561047a02fc710872c893f164c060449d939216744d7404f809e12ec25a8a88809f168c51c8a1714ea013c536448585d6100446b437394fa167455143178e6a2722180c2cf1ce20b220b9c4ad08ca0c5a018cb070062266205bc58303dd021e33783730602135c36a8375008202dc0b98087012e25fc6cd407d8c8e1964362874900f90e6e21d839b19cd0a76554829c80d3135403488aa88e30444003442194420f8c520440f88ce2062205c30116c90a0612b828105e90e9e1d386c487e708a428b8574849b11ac2c041619bb2058462941e989de350a0f2c1e503d10636126818c8683006c1a042f584ae0bd21abc0bd1c05095e23684208177095c05d4291852206121a6c1e50bb10d06007834085330ce414c40df842a21c2066c0cd01bd0cbe041804706e90ade15b8357172e0cba187c047061d0d162b585991aa20f8c52440318ad600c219ec59906630cc44d383e313390cc61f483ef14150c166968d4104e2347a059c7650166228a17bc1d31a4d07f61a381fc839b16140e6423b855e08ea178c2f10e3d0a962be834c817f02fc14ecb97047108664ab83ed1289037e158897d047a037c10c42498a3211fa053c2a1014d08962cc88d483530bdc19e4015802a16640ccc5a1022221520bfc0c50351005600a840a82bf0adc5b6411f8b32258200ac2c502260052063c29d064e0cc45f34015886a09240cb801509a2066435340158d4e0d142a284d10d9e176c2f7856b000e11ac2078197002a1424275815f018e065c21585990fee1d844088869105e21243ef84711085031e2a286cf072a125431e40158a8a134436785ef060a1dcc353824308d6158c33183f3018e0a9400a811f09da14dc5678686818f1a9c268846b044a031c0bf4483821a01b44514345858a044c0cb824909a21a9c1a2819982ea066438e852b166911e631d882488e3083c1b544558ad62cda206c211032906666eb850b03310d1612486a708d6374c1a2840c80a30844028442d8fee16743f5442b8b32201207fc0ff0591108617986a884f3386c13c44178082011409d44138bda3362207c3010d510e862b58d5085b7096c0814197832e0b162cf845484f3066c0f281da8297052c13c403187e200c2103c1c1036218aa0cbc435022210d410d8435032e0b1420583a109a211ac34f8b850742310c3538243040e074416d833b859a) (ReplayFast.packedGroup 6 0x167c4f440418562035414182d7059e04ec02082f680cb102c0434055819205d402a405d8296214c42083df1075015617e82f080a718844f54023804606aa027c3e10f4500e601b813a8047008c01c8a1e808b0ffc21d83d680730b9c17589f280470ba417589d280170a0c005401b807235da005c05d00361afc005401b80160a0c00d802302f20fd2011c023199a002c1f2801b0016037406a8721015d006e14182a9059e05cc005828300360334008802105520a0406a83f505ee04ea00dc00b0ec6006c154823301ce14c410b82830af6022200dc00b05060fd2005c00b16e6008a005c023199a006c141800b008a1c642c282a90a6e08dc2ed85a502c60d6444c8523024e0b8c0cb87c90ece06943c1404580360aa4141800b0a6e08dc2c18535004607a40bc816301ba0b44075860302120b7c22283aa806b160c2c380590d0e02ea00dc2a9050603c4005c023199a002c43d803502f205c400d80230ace0854169854701ba24e40328429042a151c1ce8290806b008c005887b0852002c01182d310f634ec01a8243049d00d60a38250803b0a0c1674019886a1a92005c28305520b3c06e800b1a760a0c15480190ac20b0405082c88033037469d801b0016032414184d310ea08141048019008a388414084d307f230940278509018e0dbc01a8379014d006601182a90c3a08f4220853d0a62014c16480a10889002e005801d0d9a006434a830d0111006e0118ccd0035014e02983da8037006c69d405381e60f5200dc023199a0a0c011854700a6081402a887b00b60b4c10a8567013625ec00d856710f62204249824f017d006e00d81830bde037a04dc567042a151c1c980d102ba04a40c1809b09a209343c3405585060aa4164828300a6008c0708e710ac208040e482170552046c1418053040a39c42b0808d044e0154079865d01b1015606c812d00aa0054429837d105901560a6843500a903860298209040a05cc06e828305520b2415d80e1015f02bc01a411b887e046c61d413f827a04fc1a48de3078d07a600b82e283cb0b3428641d58e4a1ca419188ad000207540938c7083ab31fc1918c8080cf0084186402380460a0c03382a91c7208f2011c0d50045072643d861d057d019e01180d500cd008e06e8022838719e402c8df91bba345a0b9c6cd0031058e71082ce815302a418b404d809a264207fc2c50163107c4354089818e00d2026c599131d008e154828301120a0c01182a90a8e013443d84410c3a14c4570853b0af200d429b895b015f0c1c063404d809a019e14182a9050a0b22026c23301920114141802305521c6411a82c900ce042405880af009a35e423080ce809b097c6bc82270c0a01340c68175063902be100820908c2096c25284eb12ce19743834067804608d415482830e3208cc061816d00ce05cc28380af0cca058c011821303ee0a0c38c80fe82c7008c11a82a905060b2438c80c902e6141c0b18045018e07240908b3482e7008c03382830e32084c022850909a2013c06380d882c7082411980450a8e375c70a814704ba13442f781c90dbe25ec3c98e5d003a3a62033c0f3083211e40118235050610cc70a8e2104120aa41648719019201140b180670ad613e4113812d018e013c0e4847508ae0b3402a814d02e609d42f986230c02130c24b8bd917da2f245f8836308a60e1a0b9c32717b905365ed813f17a9015602a80290672165c0a68c2682c7008c14184330dde0aa416487190466011433280a10c7e031c22b804e828b39144334129808a057429f832508da060a07fc81f0faa205c40a88071046081c3cd40d9904a166441140c18e121bfc37986c90d1e1bdc38140af9be22cd202ec2a90111008e14180230552070c02e8022808f0a7c5228a2707c2271a011c023008e0a0c69880b08047008c17d4047808e0f042988283004615ec17d40478046011c17d404f8c520c32023c04f05520a0c0608047082a1bbc2bd852f0a622ebc06480ff03920b3c18081e7041619943b48732809f03040118179060e02bc0278364815f02bc171819c809f0a0c0bc8023082a10cc02740c180460bec0118415018e1272027c04f06e502fe141805b042a2234079826681770dd45db40918b3e1664463408983860176141814480a70a0c094404d847e364412d830480470b14044826d0552008c11e84410a760364026823b0916132c26b828b00a602ea026c08904da008c154823d01b20134029c06305523752026c0890046058c154826d12e2187401a823d0186005c25683dd018220ea011c163011209b41548023047605d40be80bf059e06ec71c81e7050a364410582330192024404b82fd009a13cc02980f308c1014e154826d050a151c2728053159e15a402e405384da0aa4120829d052501360b1808904da008c11d82a9059e06ec0f3820b012238e414280c90502030c0fb805301620f74435883b108201343af40bf82c634ea029c23b03ca082c5558c428047058c00b808904da0aa41138145017e0b3c0dd8e1503ce0a1402980c3008a008c256823f09ca13bc69782711a41008e0b1801702e6060c011830d0383031c1b3417387ba0b8c0ce8307018e272c4cd89c1137205cc4c74145855238e205fc08904da0aa405f82ce8183030442d40bf82c6005c04480bf1bae06ec0f3814504162aac252414585c6)))) (q (q (ReplayFast.packedGroup 6 0x2a043c5a1010d01be037800700e6044c0c0406f8142001c03781808143166405f8599014210bc00380c7058a06041558205071213542d9853503860d7a063c00702da031c41e40a1800e06042b581130025014617683ae800f10d41628007078a001c050801d04da086c064871916e6030408883d10b321d84408868d0662014441e40c981920282067c5c10fd9028600e826d0142037a05fc7f704de2012050c61d014d007e1f7811a803b001c00f801d00df1664050401d886a00742cc801f0b3e01bc436401d8b32007c00e80bf10220b143b082ab09aa00ac2d98389156a22640878848817f15142e882c4803b02fc2cc801d105e1d8441e8869018a171c1dc84130c9d031e11382ed0902193c2f68e23018e034411740bf803e1664003859f02262a4a051ce25035a028a00ec1c5003e0aac00e40a18226028442e401d850606ec00e81e70391026e0d084df0de901be71284d5141e117419582cd0341007e003809b10f6065c05f8599003e039c346806f113611ec33b85a113da033c32785ed045208bc28b80c30aea0444075406f8b3202fc073809b10f6007c0cb856b01e622dc2d08d3b00de07344bb8369150101be07380bf0136065c2cc868d01e622dc2d087bd00de042432785d70bda323c7208360821315ac34680f798d61092079c09b10f602fc2cc821b003d03ae1ee83b7072e0ef4185803d112d039e04d80c990f6071200fc1970fee1a3400f80c9019e193c2f68e410ce625a2067cc6b13f5032600f87f70d1a065c06484550b420bb40c9867312ed032600f87f70d1a065c067847b0cee032432785ed0452145c070c2230ae9033e0cb88a105da064c3398888803f1fdc0cb80cf13aa1e7408d83ef07c6264400f89da819f065c34680c70bd2192c064c48105da20f2063ce41045e1b64060c27d048102fe2cc800710b9026e00a8435017e001c10d8599107a1f7c42e882f100a1fdc176809b0dc21c9a05cc2ed0901026e3ef885d0c661fda04cc3ff08b5024e296822105f9023e08e839880bf0e443eb40458a5a14ec2a18263011e03a404c4007808a017c161800701921072047c5390a66056a02fc0070181013636e8d8f1c360132022c0070ad601143538d3a808b001c2b5804504fa34ec26885790dca045c05c40318b3e0d12003c007023e0b1200fc27d003d006e0af8b6d171e0b6415b4007800e00c4022801b0abe0532018c21b0037001c1ee80450ad6006c06780eb0e7e167c2bc80308037001c022805f067a09f400d408d87a602ca025c2ad0d69001e2b5804b000e0b12025c0e70095006e075808f07fe006c084404b81c2012a026cae504c1012e02f80450096136415581ff02ba077c45488c10e1614b434b404b809615ac69d81630096049c049805f011a01142b584d10dca0804246819b0a761f6432f8aaf0832337c3c580ef035e0e8a025c04500be024c093804d057a012c2b58e3305be1ffc0e0404d8592163c247404b824e024c063816300be0234022854309a21b94100848d033614ec296846d0442099c08c809b06b6013407980f7009501362b5845f08621664085878b01de06bc026899d135627240fe88e682171e443ce876f0f49024e049856b1a76049c04980c70d72017c022856b04121eec085810301d61062049c2c5024e185406386b902c6017c04680450402066c04982c304c22abc22e8461079e16644318761104a1c144214093808a16642a184d10eea023c2bc84630a12137c3b08811108621a441780931091058e02f80450dba078c30a846f0915039e35382c480bf2e14073805e807303f401c415d85aa123a060cb85083902ce059823080bf01140ae805f091d012e0258025018216640ea869880bf011402f82ad1bf9017e022805f04fa1c8a02fc04500be05762c78dfc80bf00542cc86150a861b3c0d9828b00be1f7a04dc7750542026a047c3ff011d05362cc812d8b420e8c1f48a3e82530ab43ba412784fa0112078c1131a75011602282c4816f0acc05b4045808a0ab4064c4d10a8616442998578808b10ac02280c704de0712022c04501c20492022c0c907da0fbc02280f10b3224cc08f81428237031409340c98192011407886a7002a046c172869a824f145456885748237046c33b85750a2e152c0bf877a8237189c273874c8193031c11280458236031c66d80c702361904063811b0a9e03c426880150a86049c2ba86770c4e047c3f287e30dae0b9c3f380c90d9e0112093c0c707de047c221411b8236153c00a81270aea19dc2f2869319bd049e1f68142823703c40708015023616642a785750cee179434987608237046c08f85990dcd047e35384d10549046e1f183dd041e153c34985e30b321a9c26885790a12118c2d3838f0f0e0dec22c8afd146903c62cf811f01c20e84063859f0706167c2cc8aa30b3e107436d80150b32153c34985ed0cfa15d41ee80c50bd618b43cd820f01e2046c54e8a6708d20e3c28f411b87ba2dd452440f18d7a0b9407883cd07362922078c0c504561a4a073c21b0839038610d843481bf0714137842a81a303143bf40cd8b42167c34883e9136103265e984e70fd1031e43d80bf814e085c1e040bb87de2f4a057c9d300de227a053c28305520b3c73881ba814312e4436409982ca0bf404c819a8137046417040898ebe20b403787dc810f) (q (ReplayFast.packedGroup 6 0x10f43c386a70bde012410d8308812b13445a780948163150c268812900b102b61ca8b42812b000c374845c80b3016422e408388a2122203cc10108b5016622b8b730631000e230845d0e8613442a1805908ae02546698cb7050e0dec2bb84f70e3a1d04357855d1c0a092c06484950d0e000a02cc47108ba13442a180ad0d4e033c3ba859100f214d4299853700b2020c0dc80b0819f02b4353818b0b12150c2e540ad88ba1d0c26880cf06e20ddc05640cf89a2388428840c983a201640f740c18df22172058c4d306e219b41b640ad8582334a033c2b3010a019c0a440a9899e002a051c7dd10ce203c42b85950fe9027e15581ee806f2ad42788036812b134422b837b08661e1a049cb11161e1642035c1f91c8100160078005019d019e09c81a302ad016629985b7004a136412b88c1090e0be402c8e210dd62e142d482e30a06019c19385ce80b3162402c8063106e02540a981dc80b3160c299852b05c601644bf85cf06f20c9c28484a10152183202cc059051a3764702800f0b710096012806b01f10246071817680570ab401584170535020e2a1848d0b0e14fa040c0c910f901360c0885716c5010e15c827d009900d600880430b0a1bac03180971bb600d2033c06706cd01a613f824080cf0a246bc89cd082a0e7a02ac59d1085011e232849a808b0cc43b84041801a019a007c00f04da2e6c16386c2801f0204023800f00d201040be8055008a01bc040c00b001d01a643d800e808f003c13682151665011613d800e8083003c0058111001e011c13d8356801f01a4088809f0556011426c80690a861dd413682c9059e080c0ff80c1001e02446cf80a30dd6074c0c4868302420d2412d82dc801f027c155804509b201a413682c9059e086c020856508d6003c3a084870c221c7435c82da801f0aac16782030182003c0f78063008704fc291404189b2150c15582cf04060b2410d834d0082010c2ea809300c623040e9808116861ae43d38103051a1eba040c34b01010116034826d013e1c6424c80470105010e2ea84d90086123c243865502f60112012c25702aa0092051c2b309b602141ae408390ba0f14056404389b2121c236804281030bcc0408303014501a604f826d0e320352021c4d9090e123c296817b00d101062ea82ab09b205ec247848904f2010c2968041036900962ea802502f60bd2007c4d9001e05ec04183368147009407482210caa099204fc0df014602c4268809f01c2082407540e189ba0382058c2c50161037e0588047078902c606f80e7013e02c2073c0b10146037c07380eb88ba134415340e181c221e2073c0df0162134410484dc81631bbc05840e183ca117206fc04704da2e6c42d40cb89a21f8408387730195028e07081430b42038204fc5650bde1a9c38e804910fd02061798303043d012e14b8370808f011c05080e6808f1bbc04086c301021bbc3fa86ef010209b402387190161011e07386ef010209b402580a302222dcc04f80c108ea086c023846701d61014011847f0c8a193c2fa85d70bda037a075c65b0cc2179c2eb85ff01bd028e37780810161012e06081eb12de0ab40fb82b50146117410481a7059a10f439b804a808f011c4c087c9148a103451340df81be1d7a073c08101c31bbc35240df8fba203c0cf8866809b01342b2821c81ab1bbc69d40d3818a20ea064c89f018a1d9a05fc59d1079023604685a30b362152051c2ad00263744051816f042202fc0f880c30eca04d4036810d038e2bcc14740bf8bd2178c0d885f5038e120c72340a39312166c4c240818146002c08880a310f6016c06e80810ae6065c0b680c30ad616840c38b370cd618ac32580f68103028c040847510f62234128805b032e15ac05f83b31a7502fe0b680c301ba16642b585a1166e28fc4f6879b05da1002051c081086a044410d8b73032e16643fb868d104a20f424288428123028c059408d818e21b2040c113058901a6110802480830ae4637401f803e0014034804080fb021418d819c80d311d400f8005055a035414183f500d21c8452f4005802a037c002843480f314ac1a9406981a60202002c01f00d2001404284db08ba0d3c04288a309b6108c1b840058446001403c800500e901e6046867708f60242002c01f00d2118422e83dd00fa01e404686770c8e179423d8005017e31ac7208886817f1664346408d8b3215d42a780eb110901f60428a0f03ea068203cc01f00d211841ee8bb90aea19dc323845d09a638943f8807d0d8a137c172850d01921782034c0690589012e025808d1b9501a621a80bf040a007c055801d08ea0ab40348417053601e419d81a0817f11d40c0801c803f007c2cc81990015007e2cc80bf002a007a037c1111a75007e2cc842f01421664217821b003e01bc2b580e7166e166407980e119bd039e66d801f824a039c03785990ec2166400f80e1841e153c2338693023617a42f1864b074e169a037c06f01c2136c08485451c963622084c5990fe22c242cc8a290f96088c08d40f38efe086408d894481c3193410d80e081d705bc14a40e18c9a1664073895d1186153c23d867701c1007e4a2801f022224ca073c5991772088c47f85750cee1aec08888e681a30aac26d809b840a026a064c377058101be23a806e818f1674428406f80de10d205dc2eb017501be03780a18222) (ReplayFast.packedGroup 6 0x2dc02680b300fe1bac02c80350612058202cc00f04fa0162015c05d00561bac2e4407987c202c2033c06710b601b623083dd00c203fa033c26d001e0e92017c07d005d018e26d804e806f3904724816d00cd005600a803680c30054134405d802a13c202bc01512b5014600a8964809f00546c4404d802a1b3a025c01503ad012600a857080870854169887b04ee051c3e9402f802a0aac26d802f0e421cac0428137065e38f40c281b4805b0ba4016403b86fe02c201cc2eb016100be00a85cc804f0bb41248050804300840138846805b101c05840278c32105405e8844804316644244015805a012400a83dd0095005600a80390b16143402b8015177e00e45c48bbb09fa021a00ac015004200b4024858b0b1a03ec08080f501262eec59083c317810056016858b002a150c01c80270a4a14842a08511094e12ca010c02d0092162c2c680150a86151c0c0803b158200e403180f5014a1d5c01380430a4214a4166826b00410056024802d0202005402480390a8616342a0858b0a8e013c5af804d10ae00bc0ed404d96de2eec29285210a822eb4253804c809f0124016804b8a42149c07a846107b20172021c02d007216342c5804b00861bac0f0404b906a00b2021c02d0dd600b402480fb01ea040405880150b1a15042a2813b0086012c0308b4115d22d7c095804f0209018600a85430a82151c42b404b80722c0458281bf0001010e05885210a8215142a38527113e020458583e107b2229200ac04b00da0052010c02d00c200e42c683a90085005600a8021016201e4024802d02022eea03cc3e902090086024802d0a8a01e4058810101f62c2c230802080f3012c036c02d0072163403082430085015e02b8048809701240168101009601b4226854510660f8c01c85210b16149c28883d50d1501b601c85430b162e245a685111776140c0cb801f14dd015e080802c8097012403c802c809300e4309403d913a2102016c02d00720962016c03d005a149429084a6807b00e42a1854109662e342828472805b00e42a1858d0a82162c2a3802d0966386c01e8b6303b60b1442b403d8072150c2c6858b0a8e056401e402d80da00b42a185470302012a016c06d15ae01b45d8806d092200e42c6858b07d602c419f804903c22d8c1c2802d00ae2ed452c8e8880db1404036404980922332036c54108e5013624b8860807b094c0c04039807a00e404185430a82005c10280150fb900f6026808317622b5c37586110079013604182990161010619480b08073150c2a381b7030200e40db80830162010457b86eb07d5010604180b10a8615042a3801510ae2ba4375816a807306dc01c80410a86151c025cb63011e0132020c0830a8614942908541031a1d44253403d8162150c2a2858b15ae0c7c5d2830700820d0401e804a8073020c01c80cd016220dc1948abf037a2ada01cc0cd019601b42c58375010602c41908323036e150c2c685410a8a008c00380d3037a2d7c01c8ab681a716345c08039157d03365ae81bd16f5032e5ad81bd16f101762a0854500b9020e04181110a82032c42940838106065c007827d1725032e2ce854110dd01362a185410a8e0132060c08f10ad020e088801f0a8615041ab402187de008202ac5e50b420152008c1130dde333414484cf0af6002c2968579092a03b43248113099e002c144857b0a5a15e424a84d1090e14ac0418011061209543f78b850182040a008c0111ba61dcc12b81fa8183184441b848e811f166406040318b3225b2010c3f11065006e2b5801b1a76006c2cf8197001e086c5b98169006215d200dc43500360ffc2308434803716840cb800f0b32008451f854d003615d2010c0e7001e065c0658599004215d42a688a7011e0284482408f82de023a065c0030b3229042a6857508420fa4203881a817b167442440b5863e02c2002c005100502b606987f480cf030c0334095801e007a047c197001e15d41f985130df9019606c87ea80c739b40f040598b7237d4031405584521faa029c5570ab62002022c055107d010e16682ca8043008410d801a8043006c2b585990222011200dc14b0036007c05e8e4d01b60f9c2cf85990042032c542402181b60fa4056401b8b3204b41ee81a90ad6109407085a10fd6003c01080c301ae001c0b6822f0bd2192c00a8c6b0086168407087eb001e008406180d7000e05b411785e90c960054635859f07ba006c405805300b2393406540598f66025452640538f720254528404380861f0c05e402187ba038c02c80e107ba00542d0856d0fd6202c1088053031e0ef403283b7011e0b9401080de80a701642d0880b01d2014c0708599000e04b4083818080a703842d087eb0422167c1ee8b6d0ad6033451d87b914fa294445980b506d6014a074c5a10b32167c54280e784fa1c6202cc3dd15f60ab402c40e38dba0ae407180090776072c43c40e396da010a070c0dd0295037e0b3881a81b3392440540c98fe200546354091866a0242063c59b010f21b406480c680a7021c02940d584fa128a067c0fb1c7103266d8847281630364058841508f102c630c80d8815b37ec00183a2812b043c2de8141119d016638b813480430e2c2074003822201642688003015a025405885430eea032401080110ee618f40fd82a30ba2374a064c05909a2000c0568095084e))) (q (ReplayFast.packedGroup 6 0x1d6c21b80670791002e00086250c6218ac328838d0012000c2ad84cf002618641ee859d10c6019c1e582450b46021c008885d0036011a004c0010006001c6d88013002a18641ee884d001620cc42a838d075a18942ac884b0022031a001c001000e36c430c83dd0006005c004800b10661ff41c6800f00d2009a004c001002e133c0098005002a18641ee800700121fe440288010e9a014c21b8067117226f2004c001001201a40078005002a00342ce87610f2e2042006c007017d00260008005000e133c2f5862d001a02fc00080150c320f74004400d800236c400640178002001c6668005002a18641ee875510621fec062800f00d2202472485eb0c5a0eb400084cf002a18641ee851d02fe0b9400b80b51915005e00084cf0c3203f4010401388660002005c00b000a005400386d1106500266cb89bd00721d62002c0090032004c00e8017000a021a004c00100121bbc0004009855a36c4004401d80021bbc00082ad1b6201241804019800236c437782ad022600260048300802b00040018db10859004e2678000801b004404640078c920002002c06f007620a2001c0a90003000410d80188003006407f80030026003400382a10b0a015c00f80050002039418783428003004c15080ff0b0a015c001800d003e044c0c080c1009e002c00e8029006a0bb4000828b1909001607f800b0006001400982a10b0a015c0068113002a03ec0124013802603fc1568003003e044c002826d004604d40868042804739ec00240138222001e07f8003003e044c00281810182002c00384d31cf62c0c02b80511105001e07f8003003e044c0c080c10016008c1838c85007e00d4624400581fe00b4019801901fe044c00f80c1009e0014009802b003a07b400583b1000e0fec01c402d87ba001e2308018800b007c0f680ff0226007401e80190006002c0608007000a044403c40078006044c6ef81eb001a001c0fb802b00d60512002c38d03da00c41d681950c5e083c2f68005045d009e1d68e7700c900860108be1008234e2010c0b500e22f8a009c43901fe004c269804c802703fc00c80d50026012c01480031bbe002c027802102de009c107802f05da0152013c04f02de002c0108027045a073c01b85eb0b7e04c409e812e804f0bb41168ce10bd618b40134025806a0002009c013003f028400c40138b0a008400f844f0f7e0a84009809d0016015c0258b87005a1d2c3158617004a390a010c21b004100961a3814480430fdc00c400d801a0024036804e801b005c078400b8436003400580250042030c02d83bf014d012e02e80988017086c006800b1b6200860258030801b00346d880fe801b0ab4061876508ba003416780ab1c4a11840108077059a36ca010c2ad01861d9400b813508ba0034055802100ae022c04b805f07ba000c0308059009e0ff4031405f855a030c3b28017026a117400682cf0156008402b808b04fa376a010c0030b0e373c71f8403065a04cc615850c801b3894160837b1cb60ab409a846107ba389416080210412000c00b876500ae022c006805f00c21054027403380060062016cb870006013c016803280e30ccc058406f870202c2033c3130161018e20d844880bf106c6e54021887a008202ec43b0041016608a8020800b003c002405599c21d2c23f862f0a3638b2003c00700cd013e003885a8097001c0564043800e028a01bc007015d00d600380888067001c1234023800e008a018c0070ebd00be00389428057001c4074029800e20b200fc00710f90076003883a803712c405840078b42001c0a183c500060b12003c0950062037400f8197003619dc323802b003a001c0b68028803b007c00d86770c8e065c018802f056600cc01a848105ca024406484a9018600740ec813a806b05b400e4033805e00cc29a88cb00610076015801c8067007c01880dd005600c400e8035032e006c33b864702da120417282e901621c4423e851b00a900a62f280288063007c0198031003619dc3238197005600bc2b58035017205b400380171a7500d6018802b00e500ce1d08031822600ba015c02b0b0a010a015c02b005e136c2c1804e805700cc00f801b0cee18e42fb85e50cea00bc0108031006e00d401584670b321f2c0878da3029e391a01ac0350b32007c2af8842806b007c00d86770c4e00d4058802101760492018c80d003e00c40cb801b0cee191c36282e500960ed42d084091015012e29a80428063007c00d86770c4e00d40588021017600c2021c063005d00d601a801f003619ec0cb802f0ad604440688424806b15ac0374033806600bc00f84db006a31e40c84035803e065c00d86770c8e00bc01982af10ee05b4635807b055e21dc35f86b100160bbc2a84033803e006c33d8197005e136c3f88033013601d2019c2ab005f166401788c3005e007c00d86770c8e065c23a84350066002c43d805b02da2eac24082e51532010c07783428067007c0178197001e006c33b847b0fe100be00f801b0cee191c0cb847518d605b443d808e8057153402f4029862a0322012c4110c31005e10d8111004a00bc1e880250222086c0178307001636c422581b7055a048c015801719f605442e285c30b5e16d401a876518ca01c401980291a1a033c5f54035974e1bac0258beb1cfa3432012c1110162086c26c809f004a) (q (ReplayFast.packedGroup 1 0xa240008ccd1b6201140038009017e00240028015000626f4387400380020024001855b099e004c00280150c320f74312862f0c6217b400586930ec2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22496 : (runProg 6 (evenMask 217) (s22496,get4 s22496 0) p22496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h3 h15 h20 h40 h64 h76 h80 h84 h96 h99 h104 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u12 := (R u76 Z546 76)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22496 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5097 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z1217 96),(R Z5752 u127 127),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2276,Z6884,Z2276,Z2276⟩,Z3613⟩,⟨⟨Z291,Z5215,Z291,Z291⟩,⟨(R u76 Z1430 76),(R (R Z5849 u117 117) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7075 u80 80) u99 99),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u76 Z592 76),Z5383,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨(R u64 (R u40 Z2895 40) 64),Z7493,(R u64 (R u40 Z2895 40) 64),(R u64 (R u40 Z2895 40) 64)⟩,Z4478⟩,⟨⟨(R Z912 u84 84),(R Z5582 u117 117),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u40 Z2047 40),Z6478,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R (R Z3123 u116 116) u128 128),Z4976⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5135 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1277 121),(R Z5778 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6901,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3694⟩,⟨⟨(R u71 Z332 71),(R Z5276 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5869 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R Z2660 u99 99) u116 116),Z7239,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z651 u79 79),Z5410,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1820,(R Z6226 u116 116),Z1820,Z1820⟩,⟨(R u121 Z2949 121),(R Z7632 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4620 u127 127)⟩,⟨⟨Z969,(R Z5676 u117 117),Z969,Z969⟩,⟨(R u121 Z2126 121),(R Z6596 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u64 (R u62 Z3276 62) 64),Z5018⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5163 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1346,(R Z5806 u127 127),Z1346,Z1346⟩,⟨(R Z2449 u79 79),(R Z6938 u80 80),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3756⟩,⟨⟨(R u65 Z431 65),(R Z5308 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1633 96),Z5984,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2687,(R Z7292 u116 116),Z2687,Z2687⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u15 (R u7 Z713 7) 15),Z5466,(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z6294 u80 80),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7764 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4724⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5700,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2194,(R Z6702 u116 116),Z2194,Z2194⟩,Z3458,Z5045⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5185 u20 20) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1388,(R Z5833 u117 117),Z1388,Z1388⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z7012,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3809⟩,⟨⟨Z484,Z5357,Z484,Z484⟩,⟨(R u65 Z1704 65),Z6038,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,Z7334,Z2826,Z2826⟩,Z4328⟩,⟨⟨(R u65 Z849 65),(R Z5507 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1925 40),Z6390,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z3048 121),(R Z7840 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨Z1128,(R Z5731 u127 127),Z1128,Z1128⟩,⟨Z2244,Z6840,Z2244,Z2244⟩,Z3551,(R (R Z5073 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5106 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1228 96),Z5759,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u76 Z2281 76),Z6888,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩,⟨⟨Z295,(R Z5234 u127 127),Z295,Z295⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5853 u117 117),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2608 u116 116),Z7092,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z5392,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1760,Z6136,Z1760,Z1760⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7540,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4500 u117 117)⟩,⟨⟨(R Z916 u84 84),(R Z5586 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u40 (R (R Z2055 u8 8) u39 39) 40),Z6518,(R u40 (R (R Z2055 u8 8) u39 39) 40),(R u40 (R (R Z2055 u8 8) u39 39) 40)⟩,(R u126 Z3199 126),Z4993⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5141 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5785 u117 117) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2344 u110 110),Z6918,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3710⟩,⟨⟨(R u71 Z366 71),Z5285,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5956,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R Z2664 u99 99) u116 116),Z7254,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z657,Z5415,Z657,Z657⟩,⟨(R u40 Z1825 40),(R Z6236 u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2953 121),Z7666,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4648 u127 127)⟩,⟨⟨Z1051,Z5685,Z1051,Z1051⟩,⟨Z2151,Z6626,Z2151,Z2151⟩,Z3326,Z5026⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1363,(R Z5815 u127 127),Z1363,Z1363⟩,⟨(R (R Z2453 u79 79) u127 127),Z6951,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3778⟩,⟨⟨(R u76 Z469 76),(R Z5312 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5996,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7299 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4208⟩,⟨⟨(R u15 (R u7 Z720 7) 15),Z5479,(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨Z1888,(R (R Z6324 u80 80) u99 99),Z1888,Z1888⟩,⟨(R u57 Z3019 57),(R Z7785 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z1103,(R (R Z5704 u117 117) u127 127),Z1103,Z1103⟩,⟨Z2210,(R Z6724 u99 99),Z2210,Z2210⟩,Z3498,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1392,(R Z5837 u127 127),Z1392,Z1392⟩,⟨(R u57 Z2518 57),(R Z7051 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3833⟩,⟨⟨(R u76 Z522 76),Z5363,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1724,Z6046,Z1724,Z1724⟩,⟨(R (R Z2850 u23 23) u39 39),Z7359,(R (R Z2850 u23 23) u39 39),(R (R Z2850 u23 23) u39 39)⟩,Z4344⟩,⟨⟨(R u65 Z856 65),(R Z5541 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,Z6416,Z1957,Z1957⟩,(R Z3069 u127 127),(R Z4936 u127 127)⟩,⟨⟨(R u71 Z1165 71),Z5735,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2250,Z6859,Z2250,Z2250⟩,Z3568,(R (R Z5080 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),Z5766,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z6892,Z2285,Z2285⟩,Z3663⟩,⟨⟨(R u71 Z318 71),(R Z5257 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5860,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2613,(R Z7186 u116 116),Z2613,Z2613⟩,Z4080⟩,⟨⟨(R u15 Z615 15),Z5398,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1764,(R Z6164 u116 116),Z1764,Z1764⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7554,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z4524⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z5662 u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u57 Z2095 57),Z6556,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5148 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1316,Z5789,Z1316,Z1316⟩,⟨Z2401,Z6922,Z2401,Z2401⟩,Z3716⟩,⟨⟨(R u65 Z415 65),(R Z5294 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1545 126),Z5968,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2669,Z7262,Z2669,Z2669⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5452,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u40 Z1830 40),Z6252,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 Z2957 121),Z7702,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4666⟩,⟨⟨(R Z1073 u117 117),Z5690,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6646 u99 99) u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3355,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5175 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1375,Z5820,Z1375,Z1375⟩,⟨(R u64 (R u40 Z2462 40) 64),Z6972,(R u64 (R u40 Z2462 40) 64),(R u64 (R u40 Z2462 40) 64)⟩,Z3789⟩,⟨⟨Z476,Z5322,Z476,Z476⟩,⟨Z1659,Z6008,Z1659,Z1659⟩,⟨(R u126 Z2809 126),(R Z7306 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4252 u127 127)⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u32 32),Z5488,(R (R (R Z784 u8 8) u12 12) u32 32),(R (R (R Z784 u8 8) u12 12) u32 32)⟩,⟨Z1899,(R Z6340 u80 80),Z1899,Z1899⟩,⟨(R u57 Z3029 57),(R (R Z7801 u99 99) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z1113,Z5710,Z1113,Z1113⟩,⟨Z2228,(R Z6749 u80 80),Z2228,Z2228⟩,Z3527,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5196,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5841,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u121 Z2547 121),Z7060,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3841⟩,⟨⟨(R u76 Z575 76),(R Z5369 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1741,Z6068,Z1741,Z1741⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7451 u80 80) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4368 u127 127)⟩,⟨⟨Z895,Z5563,Z895,Z895⟩,⟨(R (R Z1974 u104 104) u110 110),Z6440,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u64 Z3089 64),Z4946⟩,⟨⟨(R u71 Z1172 71),(R Z5739 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,(R Z6866 u99 99),Z2259,Z2259⟩,Z3585,(R (R (R Z5084 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5131 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1270 121),Z5771,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2289,Z6897,Z2289,Z2289⟩,Z3677⟩,⟨⟨(R u71 Z325 71),Z5266,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1495,(R (R Z5865 u117 117) u127 127),Z1495,Z1495⟩,⟨Z2632,(R (R Z7200 u80 80) u116 116),Z2632,Z2632⟩,(R Z4120 u127 127)⟩,⟨⟨(R Z646 u79 79),(R Z5402 u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1790 u3 3) u39 39),Z6188,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u57 Z2945 57),(R Z7603 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4594⟩,⟨⟨(R Z964 u84 84),Z5669,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2119 121),(R Z6576 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3265 62) 64),Z5007⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5154 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1337,(R Z5798 u117 117),Z1337,Z1337⟩,⟨Z2413,Z6928,Z2413,Z2413⟩,Z3735⟩,⟨⟨(R u65 Z424 65),Z5298,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1580 96),Z5976,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2677,(R (R Z7276 u99 99) u116 116),Z2677,Z2677⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R Z703 u110 110),Z5459,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u40 Z1837 40),Z6272,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2961 121),(R Z7741 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4706 u127 127)⟩,⟨⟨Z1077,Z5696,Z1077,Z1077⟩,⟨Z2186,Z6690,Z2186,Z2186⟩,Z3427,Z5039⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z5180 u20 20) u84 84),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1381,(R Z5828 u117 117),Z1381,Z1381⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6989,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3803⟩,⟨⟨(R u76 Z480 76),(R Z5339 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1692 65),(R Z6024 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),Z7329,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4290⟩,⟨⟨(R u65 Z840 65),(R Z5498 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1921 u117 117),Z6366,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3033 57),(R Z7827 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z1121,Z5723,Z1121,Z1121⟩,⟨(R Z2239 u99 99),(R (R Z6786 u80 80) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3545,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,Z5202,Z287,Z287⟩,⟨(R u76 Z1423 76),Z5845,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2576,(R Z7070 u80 80),Z2576,Z2576⟩,Z3861⟩,⟨⟨(R u76 Z582 76),Z5376,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1750,Z6106,Z1750,Z1750⟩,⟨Z2878,(R (R Z7459 u80 80) u116 116),Z2878,Z2878⟩,Z4412⟩,⟨⟨Z908,(R Z5577 u117 117),Z908,Z908⟩,⟨(R u71 Z2019 71),Z6462,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3118 u116 116) u128 128),Z4955⟩,⟨⟨(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R Z5748 u117 117),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R u76 Z2272 76),Z6878,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3593,(R (R Z5092 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5100 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1222 96),Z5754,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u76 Z2277 76),Z6885,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3620⟩,⟨⟨Z292,Z5220,Z292,Z292⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5850,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2596,(R Z7078 u80 80),Z2596,Z2596⟩,Z3875⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5388,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1757,Z6116,Z1757,Z1757⟩,⟨(R u40 Z2897 40),(R Z7510 u116 116),(R u40 Z2897 40),(R u40 Z2897 40)⟩,Z4484⟩,⟨⟨(R Z913 u84 84),(R (R Z5583 u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6484,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,(R u126 (R u121 Z3156 121) 126),Z4977⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5136 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),(R Z5782 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6903,Z2336,Z2336⟩,Z3696⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5279,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u126 Z1533 126),(R (R Z5870 u117 117) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2661 u116 116),Z7245,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z652,(R Z5411 u127 127),Z652,Z652⟩,⟨Z1822,(R Z6228 u116 116),Z1822,Z1822⟩,⟨(R u121 Z2950 121),(R Z7641 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4624⟩,⟨⟨Z1023,Z5677,Z1023,Z1023⟩,⟨(R u121 Z2128 121),(R Z6602 u99 99),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 (R u62 Z3278 62) 64),Z5019⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1347,(R Z5811 u117 117),Z1347,Z1347⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6939 u80 80) u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3763⟩,⟨⟨Z440,(R (R Z5309 u117 117) u127 127),Z440,Z440⟩,⟨(R u96 Z1634 96),Z5988,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2688 u20 20),(R Z7295 u80 80),(R Z2688 u20 20),(R Z2688 u20 20)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u15 (R u7 Z714 7) 15),Z5471,(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6300 u80 80),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7765,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4728 u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5701 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2196,Z6713,Z2196,Z2196⟩,Z3470,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1389,(R (R Z5834 u117 117) u127 127),Z1389,Z1389⟩,⟨Z2507,Z7013,Z2507,Z2507⟩,Z3818⟩,⟨⟨Z485,(R Z5359 u117 117),Z485,Z485⟩,⟨(R Z1706 u99 99),Z6040,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2827,Z7337,Z2827,Z2827⟩,Z4336⟩,⟨⟨(R u65 Z851 65),Z5530,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1928 40),(R Z6394 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u121 Z3058 121),Z4931⟩,⟨⟨(R u71 Z1158 71),Z5732,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R Z6841 u99 99),Z2245,Z2245⟩,Z3563,(R (R Z5076 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5108 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1231 u84 84),(R Z5760 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2282,Z6889,Z2282,Z2282⟩,Z3647⟩,⟨⟨Z296,Z5247,Z296,Z296⟩,⟨Z1461,(R Z5857 u117 117),Z1461,Z1461⟩,⟨(R Z2610 u116 116),(R Z7130 u99 99),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4062⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5395,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1761,Z6154,Z1761,Z1761⟩,⟨(R (R Z2926 u116 116) u128 128),Z7543,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4506⟩,⟨⟨Z917,Z5656,Z917,Z917⟩,⟨Z2083,Z6524,Z2083,Z2083⟩,(R u126 Z3204 126),Z4995⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5142 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5786,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2345 u110 110),Z6919,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3712⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5290,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5960,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R Z2665 u99 99),(R Z7255 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5416 u127 127),Z663,Z663⟩,⟨Z1827,Z6240,Z1827,Z1827⟩,⟨(R u121 Z2954 121),(R (R Z7671 u99 99) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4654⟩,⟨⟨Z1054,(R Z5686 u127 127),Z1054,Z1054⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6632 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3341,Z5027⟩⟩,⟨⟨⟨Z87,(R (R Z5172 u20 20) u84 84),Z87,Z87⟩,⟨Z1369,(R Z5816 u127 127),Z1369,Z1369⟩,⟨Z2454,Z6956,Z2454,Z2454⟩,Z3780⟩,⟨⟨(R u76 Z470 76),Z5316,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5998,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7300 u80 80) u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4236⟩,⟨⟨(R u15 (R u7 Z722 7) 15),Z5481,(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z6328 u80 80),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u57 Z3020 57),(R Z7792 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z1105,Z5705,Z1105,Z1105⟩,⟨Z2213,Z6732,Z2213,Z2213⟩,Z3501,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5190 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1393,Z5838,Z1393,Z1393⟩,⟨(R u121 Z2535 121),Z7056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3837⟩,⟨⟨(R u76 Z529 76),Z5366,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1726,Z6052,Z1726,Z1726⟩,⟨Z2857,(R Z7393 u116 116),Z2857,Z2857⟩,(R Z4356 u117 117)⟩,⟨⟨Z859,Z5548,Z859,Z859⟩,⟨Z1960,Z6418,Z1960,Z1960⟩,Z3071,Z4937⟩,⟨⟨(R u71 Z1167 71),Z5736,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2253,(R Z6861 u116 116),Z2253,Z2253⟩,Z3569,(R (R Z5081 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5127 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1248 57),(R Z5767 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2286 76),Z6893,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3671⟩,⟨⟨(R u71 Z319 71),Z5261,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1485,(R Z5861 u127 127),Z1485,Z1485⟩,⟨Z2619,Z7187,Z2619,Z2619⟩,Z4096⟩,⟨⟨Z632,(R Z5399 u117 117),Z632,Z632⟩,⟨Z1773,Z6172,Z1773,Z1773⟩,⟨(R u57 Z2939 57),Z7569,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4548⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5663,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R u121 Z2112 121),(R Z6562 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3219 64),Z5003⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5150 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,Z5794,Z1322,Z1322⟩,⟨Z2402,Z6923,Z2402,Z2402⟩,Z3719⟩,⟨⟨(R u65 Z418 65),Z5295,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),(R Z5970 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2671,(R Z7263 u116 116),Z2671,Z2671⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z683,(R Z5453 u127 127),Z683,Z683⟩,⟨(R u40 Z1831 40),Z6256,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2958 121),Z7704,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4668⟩,⟨⟨(R Z1074 u117 117),Z5691,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2171,(R Z6652 u99 99),Z2171,Z2171⟩,Z3359,Z5036⟩⟩,⟨⟨⟨Z141,(R (R Z5176 u20 20) u84 84),Z141,Z141⟩,⟨Z1376,Z5821,Z1376,Z1376⟩,⟨(R u40 Z2463 40),Z6973,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3795⟩,⟨⟨(R u76 Z477 76),Z5325,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1663 1),Z6016,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2812 126),Z7308,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4272⟩,⟨⟨Z811,Z5491,Z811,Z811⟩,⟨Z1902,(R (R Z6342 u80 80) u116 116),Z1902,Z1902⟩,⟨(R u57 Z3030 57),Z7804,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z1114,Z5715,Z1114,Z1114⟩,⟨Z2234,(R Z6757 u99 99),Z2234,Z2234⟩,Z3530,(R (R Z5057 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),Z5197,(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1417 u12 12) u32 32),(R Z5842 u127 127),(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u121 Z2548 121),(R Z7061 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩,⟨⟨(R u76 Z576 76),Z5371,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1744,(R Z6076 u99 99),Z1744,Z1744⟩,⟨(R Z2874 u117 117),(R Z7452 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4376⟩,⟨⟨Z897,(R Z5565 u127 127),Z897,Z897⟩,⟨(R Z1975 u110 110),(R Z6444 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u64 Z3090 64),Z4947⟩,⟨⟨(R u71 Z1174 71),Z5741,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,(R (R Z6867 u99 99) u116 116),Z2269,Z2269⟩,Z3587,(R (R Z5085 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5132 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1271 121),Z5772,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2295,Z6898,Z2295,Z2295⟩,Z3679⟩,⟨⟨(R u71 Z326 71),(R Z5267 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1496,Z5866,Z1496,Z1496⟩,⟨Z2637,(R Z7201 u80 80),Z2637,Z2637⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R Z647 u79 79),Z5403,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R Z1791 u3 3) u39 39),Z6200,(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u57 Z2946 57),Z7604,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4596⟩,⟨⟨(R Z966 u84 84),Z5670,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2121 121),Z6580,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 (R u62 Z3266 62) 64),Z5010⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5155 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1339,Z5799,Z1339,Z1339⟩,⟨Z2428,(R Z6934 u80 80),Z2428,Z2428⟩,Z3737⟩,⟨⟨(R u65 Z427 65),Z5301,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1581 96),Z5978,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2678,(R Z7281 u116 116),Z2678,Z2678⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5460 u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1859,Z6284,Z1859,Z1859⟩,⟨(R u121 Z2962 121),(R Z7751 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4712 u117 117)⟩,⟨⟨Z1079,(R Z5697 u127 127),Z1079,Z1079⟩,⟨(R Z2187 u110 110),(R Z6694 u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3430,Z5040⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5181 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1384,Z5829,Z1384,Z1384⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6990 u116 116),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3805⟩,⟨⟨(R u76 Z481 76),Z5352,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1694 65),Z6028,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2818 126),(R Z7330 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4298 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5499 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1922 u117 117),Z6370,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3034 57),(R (R Z7828 u99 99) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4916 u20 20) u84 84)⟩,⟨⟨Z1124,(R Z5724 u127 127),Z1124,Z1124⟩,⟨(R Z2241 u99 99),(R (R Z6791 u80 80) u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3546,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨Z288,Z5203,Z288,Z288⟩,⟨Z1424,(R Z5846 u127 127),Z1424,Z1424⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7072 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3862⟩,⟨⟨(R u76 Z586 76),(R Z5378 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1751,Z6108,Z1751,Z1751⟩,⟨(R u40 Z2884 40),(R (R Z7466 u80 80) u116 116),(R u40 Z2884 40),(R u40 Z2884 40)⟩,Z4416⟩,⟨⟨Z909,Z5578,Z909,Z909⟩,⟨(R u71 Z2023 71),(R Z6466 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3119 u116 116) u128 128),Z4961⟩,⟨⟨(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R Z5749 u117 117) u127 127),(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,⟨Z2273,(R Z6879 u116 116),Z2273,Z2273⟩,Z3594,(R (R Z5093 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u96 Z1223 96),(R Z5757 u117 117),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u76 Z2278 76),(R Z6886 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3642⟩,⟨⟨Z293,(R Z5221 u127 127),Z293,Z293⟩,⟨(R u96 Z1433 96),(R Z5851 u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2605,Z7087,Z2605,Z2605⟩,Z3881⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5389 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1758,Z6126,Z1758,Z1758⟩,⟨(R u64 (R u40 Z2898 40) 64),(R Z7520 u116 116),(R u64 (R u40 Z2898 40) 64),(R u64 (R u40 Z2898 40) 64)⟩,Z4486⟩,⟨⟨(R Z914 u84 84),Z5584,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u40 (R (R Z2053 u8 8) u39 39) 40),Z6500,(R u40 (R (R Z2053 u8 8) u39 39) 40),(R u40 (R (R Z2053 u8 8) u39 39) 40)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1280 121),(R Z5783 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2339,Z6905,Z2339,Z2339⟩,Z3707⟩,⟨⟨(R u71 Z361 71),Z5283,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1535 126),(R (R Z5871 u117 117) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7246 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R (R Z4144 u20 20) u84 84)⟩,⟨⟨Z653,(R Z5413 u117 117),Z653,Z653⟩,⟨(R u40 Z1823 40),Z6232,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2951 121),Z7643,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4636 u117 117)⟩,⟨⟨Z1032,Z5678,Z1032,Z1032⟩,⟨Z2131,(R Z6622 u116 116),Z2131,Z2131⟩,Z3318,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5165 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1349,(R Z5812 u117 117),Z1349,Z1349⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6942 u80 80),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3775⟩,⟨⟨Z459,Z5310,Z459,Z459⟩,⟨(R u96 Z1637 96),Z5992,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2735,(R Z7297 u80 80),Z2735,Z2735⟩,(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z5472 u127 127),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨Z1871,(R Z6304 u80 80),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7767,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4730 u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5702 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,Z3471,Z5048⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1390,Z5835,Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R Z7014 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3823⟩,⟨⟨Z491,Z5361,Z491,Z491⟩,⟨Z1712,(R Z6042 u80 80),Z1712,Z1712⟩,⟨Z2830,Z7339,Z2830,Z2830⟩,Z4340⟩,⟨⟨(R u65 Z853 65),Z5537,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6404,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z3059 121),Z4932⟩,⟨⟨(R u71 Z1161 71),Z5733,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,(R Z6846 u116 116),Z2247,Z2247⟩,Z3564,(R (R Z5077 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z5761,Z1235,Z1235⟩,⟨(R u76 Z2283 76),Z6890,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3649⟩,⟨⟨Z297,Z5252,Z297,Z297⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5858 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2611,Z7176,Z2611,Z2611⟩,Z4064⟩,⟨⟨Z599,(R Z5396 u127 127),Z599,Z599⟩,⟨Z1762,Z6158,Z1762,Z1762⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7544 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4510 u127 127)⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5658,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2086 57),(R Z6526 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3206 126),Z4999⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5146 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5787 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2346 u110 110),Z6920,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3713⟩,⟨⟨Z387,(R Z5291 u127 127),Z387,Z387⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5962,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2667,Z7256,Z2667,Z2667⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5417 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1828,Z6244,Z1828,Z1828⟩,⟨(R u121 Z2955 121),(R Z7683 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4660 u117 117)⟩,⟨⟨Z1060,Z5687,Z1060,Z1060⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6638 u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3351,Z5031⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5173 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1372,Z5817,Z1372,Z1372⟩,⟨(R u40 Z2459 40),(R Z6957 u116 116),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3782⟩,⟨⟨Z472,Z5320,Z472,Z472⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6000,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7303 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u15 (R u7 Z723 7) 15),Z5483,(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z6334 u80 80),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u57 Z3021 57),Z7795,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z5706 u127 127),Z1108,Z1108⟩,⟨Z2221,(R Z6733 u80 80),Z2221,Z2221⟩,Z3503,Z5054⟩⟩,⟨⟨⟨Z247,(R (R (R Z5191 u20 20) u84 84) u127 127),Z247,Z247⟩,⟨Z1394,(R Z5839 u117 117),Z1394,Z1394⟩,⟨(R u121 Z2541 121),Z7058,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3839⟩,⟨⟨(R Z545 u79 79),Z5367,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1729,Z6056,Z1729,Z1729⟩,⟨Z2858,(R Z7399 u80 80),Z2858,Z2858⟩,Z4364⟩,⟨⟨Z864,(R Z5550 u127 127),Z864,Z864⟩,⟨(R (R Z1971 u104 104) u110 110),Z6428,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u64 Z3077 64),Z4941⟩,⟨⟨(R u71 Z1169 71),(R Z5737 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,(R Z6863 u99 99),Z2254,Z2254⟩,Z3570,(R (R Z5082 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5128 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1265 121),Z5768,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u76 Z2287 76),(R Z6894 u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3674⟩,⟨⟨(R u71 Z321 71),Z5262,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1487,(R Z5862 u127 127),Z1487,Z1487⟩,⟨Z2620,(R Z7191 u80 80),Z2620,Z2620⟩,(R Z4108 u117 117)⟩,⟨⟨Z635,Z5400,Z635,Z635⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z6176 u80 80),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u57 Z2940 57),(R Z7576 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4552 u127 127)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5665,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u121 Z2115 121),Z6568,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 Z3220 64),Z5005⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5151 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1328,(R Z5795 u127 127),Z1328,Z1328⟩,⟨Z2404,Z6924,Z2404,Z2404⟩,Z3722⟩,⟨⟨(R u65 Z421 65),Z5296,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z5972 u80 80),Z1553,Z1553⟩,⟨Z2672,Z7264,Z2672,Z2672⟩,(R (R Z4164 u20 20) u84 84)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5457,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u40 Z1835 40),Z6260,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u121 Z2959 121),Z7738,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4670 u127 127)⟩,⟨⟨(R Z1075 u117 117),(R Z5692 u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2183 u110 110),(R Z6666 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3373,Z5037⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R Z5177 u20 20) u84 84) u127 127),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1378,(R Z5822 u127 127),Z1378,Z1378⟩,⟨(R u40 Z2472 40),Z6976,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3800⟩,⟨⟨(R u76 Z478 76),(R Z5326 u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u1 Z1666 1),Z6020,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2813 126),Z7309,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4274⟩,⟨⟨(R u1 Z814 1),Z5492,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z6344 u80 80) u116 116),Z1919,Z1919⟩,⟨(R u57 Z3031 57),(R Z7813 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨Z1115,(R Z5716 u127 127),Z1115,Z1115⟩,⟨(R Z2236 u99 99),(R Z6762 u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3531,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z5198,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5843 u117 117),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2560,Z7064,Z2560,Z2560⟩,Z3858⟩,⟨⟨(R u76 Z580 76),(R Z5372 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1746,Z6090,Z1746,Z1746⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7454 u80 80) u99 99),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4396⟩,⟨⟨Z899,Z5569,Z899,Z899⟩,⟨(R (R Z1976 u104 104) u110 110),Z6452,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R Z3095 u58 58),Z4950⟩,⟨⟨(R u71 Z1175 71),(R Z5742 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2270,(R Z6868 u99 99),Z2270,Z2270⟩,Z3589,(R (R Z5086 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5133 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1274 121),(R Z5773 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6899 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3689⟩,⟨⟨(R u71 Z328 71),Z5270,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1497,(R Z5867 u127 127),Z1497,Z1497⟩,⟨Z2652,Z7229,Z2652,Z2652⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R Z649 u79 79),Z5406,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R Z7615 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4608 u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z5671 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 Z2123 121),Z6588,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 (R u62 Z3267 62) 64),(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1340,Z5800,Z1340,Z1340⟩,⟨Z2429,(R Z6936 u80 80),Z2429,Z2429⟩,Z3738⟩,⟨⟨(R u65 Z428 65),(R Z5302 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1584 96),Z5980,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2680,(R Z7288 u116 116),Z2680,Z2680⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u15 (R u7 Z707 7) 15),Z5462,(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z6286 u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2963 121),(R (R Z7752 u99 99) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4716 u117 117)⟩,⟨⟨Z1082,(R Z5698 u117 117),Z1082,Z1082⟩,⟨(R Z2188 u110 110),(R Z6696 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3454,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R Z5182 u20 20) u84 84) u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1385,(R Z5831 u127 127),Z1385,Z1385⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z6998,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3806⟩,⟨⟨(R u76 Z482 76),Z5353,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1695 65),Z6030,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2821 u117 117),Z7332,(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4304⟩,⟨⟨(R u65 Z845 65),(R (R Z5505 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1923 u117 117),(R Z6374 u99 99),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3046 121),(R (R Z7830 u99 99) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨Z1126,Z5725,Z1126,Z1126⟩,⟨Z2242,(R Z6811 u99 99),Z2242,Z2242⟩,Z3547,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨Z289,Z5206,Z289,Z289⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z5847 u117 117),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7073 u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3864⟩,⟨⟨(R u76 Z587 76),Z5380,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1752,(R Z6110 u80 80),Z1752,Z1752⟩,⟨Z2885,(R (R (R Z7472 u80 80) u99 99) u116 116),Z2885,Z2885⟩,(R Z4420 u127 127)⟩,⟨⟨Z910,(R Z5580 u127 127),Z910,Z910⟩,⟨(R u40 Z2041 40),(R Z6468 u99 99),(R u40 Z2041 40),(R u40 Z2041 40)⟩,(R Z3120 u128 128),Z4963⟩,⟨⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),Z5750,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32)⟩,⟨Z2274,(R Z6881 u116 116),Z2274,Z2274⟩,Z3595,(R (R Z5095 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5103 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1224,Z5758,Z1224,Z1224⟩,⟨Z2279,Z6887,Z2279,Z2279⟩,Z3644⟩,⟨⟨Z294,(R Z5231 u117 117),Z294,Z294⟩,⟨(R u76 Z1436 76),(R Z5852 u127 127),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R Z2607 u116 116),(R Z7088 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3883⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5390,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1759,Z6134,Z1759,Z1759⟩,⟨Z2908,(R Z7539 u99 99),Z2908,Z2908⟩,Z4488⟩,⟨⟨Z915,(R Z5585 u127 127),Z915,Z915⟩,⟨(R u40 (R (R Z2054 u8 8) u39 39) 40),(R Z6508 u99 99),(R u40 (R (R Z2054 u8 8) u39 39) 40),(R u40 (R (R Z2054 u8 8) u39 39) 40)⟩,(R u126 Z3197 126),Z4991⟩⟩,⟨⟨⟨Z35,(R (R Z5138 u20 20) u84 84),Z35,Z35⟩,⟨Z1288,(R Z5784 u117 117),Z1288,Z1288⟩,⟨(R Z2342 u110 110),(R Z6915 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3708⟩,⟨⟨(R u71 Z363 71),(R Z5284 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1536 126),(R Z5872 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2663 u99 99) u116 116),Z7247,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z654,(R (R Z5414 u117 117) u127 127),Z654,Z654⟩,⟨(R u40 Z1824 40),(R Z6234 u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2952 121),Z7659,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4640⟩,⟨⟨Z1050,(R Z5679 u127 127),Z1050,Z1050⟩,⟨Z2138,(R Z6624 u116 116),Z2138,Z2138⟩,Z3319,Z5022⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5170 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,Z5814,Z1358,Z1358⟩,⟨(R (R Z2452 u79 79) u127 127),Z6947,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3776⟩,⟨⟨(R u76 Z467 76),(R Z5311 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u96 Z1643 96),Z5994,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7298 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4196⟩,⟨⟨(R u15 (R u7 Z719 7) 15),Z5474,(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨Z1879,(R Z6316 u80 80),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7780 u99 99) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4732 u127 127)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5703 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2207,(R Z6716 u80 80),Z2207,Z2207⟩,Z3475,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1391,(R Z5836 u127 127),Z1391,Z1391⟩,⟨(R u57 Z2512 57),Z7015,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3830⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5362 u127 127),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1723,(R Z6044 u80 80),Z1723,Z1723⟩,⟨Z2836,Z7340,Z2836,Z2836⟩,Z4342⟩,⟨⟨(R u65 Z854 65),(R Z5538 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,Z6408,Z1956,Z1956⟩,(R u121 Z3060 121),Z4935⟩,⟨⟨(R u71 Z1163 71),(R Z5734 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z6856 u99 99),Z2248,Z2248⟩,Z3566,(R (R Z5079 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5113 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),Z5765,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z6891,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3651⟩,⟨⟨Z298,Z5256,Z298,Z298⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5859 u117 117) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2612 u116 116),Z7185,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4076⟩,⟨⟨Z609,Z5397,Z609,Z609⟩,⟨Z1763,(R Z6162 u116 116),Z1763,Z1763⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7545,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4512 u127 127)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5661,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u57 Z2089 57),Z6532,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3208 126),Z5000⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5788 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2347,Z6921,Z2347,Z2347⟩,Z3715⟩,⟨⟨(R u1 Z389 1),Z5292,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1544 126),Z5964,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2668,Z7261,Z2668,Z2668⟩,(R (R Z4156 u20 20) u84 84)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5443,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u40 Z1829 40),Z6248,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u121 Z2956 121),(R Z7687 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4664⟩,⟨⟨(R Z1072 u117 117),(R Z5689 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6644 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3353,Z5034⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1373,(R Z5819 u117 117),Z1373,Z1373⟩,⟨(R u64 Z2460 64),Z6958,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3783⟩,⟨⟨Z473,Z5321,Z473,Z473⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z6004 u99 99),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R Z2745 u61 61),(R (R Z7305 u80 80) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4248⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5487 u127 127),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨Z1898,(R Z6338 u80 80),Z1898,Z1898⟩,⟨(R u57 Z3022 57),(R Z7799 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z1110,(R Z5707 u127 127),Z1110,Z1110⟩,⟨Z2222,Z6748,Z2222,Z2222⟩,Z3505,(R Z5055 u127 127)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5192 u20 20) u84 84) u127 127),Z267,Z267⟩,⟨Z1398,Z5840,Z1398,Z1398⟩,⟨(R u121 Z2542 121),Z7059,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3840⟩,⟨⟨(R u76 Z574 76),Z5368,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1739,Z6066,Z1739,Z1739⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7450 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4366 u127 127)⟩,⟨⟨Z882,(R Z5562 u117 117),Z882,Z882⟩,⟨(R (R Z1972 u104 104) u110 110),Z6434,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u64 Z3088 64),Z4942⟩,⟨⟨(R u71 Z1171 71),Z5738,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z6865 u99 99),Z2256,Z2256⟩,Z3572,(R (R Z5083 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5129 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1268 121),(R Z5770 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2288 76),Z6895,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3675⟩,⟨⟨(R u71 Z322 71),Z5263,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1490,(R Z5864 u117 117),Z1490,Z1490⟩,⟨Z2623,(R Z7198 u80 80),Z2623,Z2623⟩,Z4116⟩,⟨⟨Z644,Z5401,Z644,Z644⟩,⟨(R (R Z1788 u3 3) u39 39),Z6184,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u57 Z2941 57),Z7602,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4582⟩,⟨⟨Z958,(R Z5668 u117 117),Z958,Z958⟩,⟨(R u121 Z2117 121),Z6572,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3237 u61 61),Z5006⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5152 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1336,Z5796,Z1336,Z1336⟩,⟨Z2407,(R Z6925 u99 99),Z2407,Z2407⟩,Z3733⟩,⟨⟨(R u65 Z422 65),(R Z5297 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1566,Z5974,Z1566,Z1566⟩,⟨Z2674,(R Z7275 u99 99),Z2674,Z2674⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5458,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u40 Z1836 40),(R Z6268 u99 99),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2960 121),Z7740,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4672 u127 127)⟩,⟨⟨Z1076,(R Z5694 u117 117),Z1076,Z1076⟩,⟨(R Z2185 u110 110),Z6672,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3375,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5178 u20 20) u84 84),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1379,(R Z5827 u127 127),Z1379,Z1379⟩,⟨(R u64 (R u40 Z2474 40) 64),(R Z6980 u116 116),(R u64 (R u40 Z2474 40) 64),(R u64 (R u40 Z2474 40) 64)⟩,Z3801⟩,⟨⟨(R u76 Z479 76),Z5333,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1672 1),(R Z6022 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2815 126),Z7320,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4278⟩,⟨⟨(R u1 Z823 1),(R Z5493 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),(R Z6348 u80 80),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3032 57),(R (R Z7821 u99 99) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨Z1119,Z5719,Z1119,Z1119⟩,⟨(R Z2237 u99 99),(R Z6764 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3534,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨Z284,Z5201,Z284,Z284⟩,⟨(R u96 Z1421 96),Z5844,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2563,(R Z7066 u116 116),Z2563,Z2563⟩,Z3859⟩,⟨⟨(R u76 Z581 76),Z5375,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1749,(R Z6094 u116 116),Z1749,Z1749⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7457 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4408 u117 117)⟩,⟨⟨Z907,(R Z5571 u127 127),Z907,Z907⟩,⟨(R u71 Z2018 71),Z6460,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3107,(R Z4951 u127 127)⟩,⟨⟨Z1182,Z5745,Z1182,Z1182⟩,⟨Z2271,(R Z6872 u116 116),Z2271,Z2271⟩,Z3591,(R (R (R Z5087 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1276 121),Z5777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6900,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u71 Z329 71),Z5275,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1498,(R Z5868 u127 127),Z1498,Z1498⟩,⟨Z2657,(R Z7236 u116 116),Z2657,Z2657⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z650,(R Z5407 u127 127),Z650,Z650⟩,⟨(R u40 Z1819 40),Z6224,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7628 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4618 u127 127)⟩,⟨⟨(R Z968 u84 84),Z5673,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2125 121),Z6592,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R u62 Z3275 62) 64),Z5014⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5158 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R Z5801 u127 127),Z1341,Z1341⟩,⟨Z2438,(R Z6937 u80 80),Z2438,Z2438⟩,Z3739⟩,⟨⟨(R u65 Z430 65),Z5305,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1605 u79 79) u127 127),Z5982,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2683,(R Z7290 u116 116),Z2683,Z2683⟩,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R Z5463 u127 127),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6292,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2964 121),(R Z7753 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4720 u117 117) u127 127)⟩,⟨⟨Z1088,Z5699,Z1088,Z1088⟩,⟨Z2189,Z6698,Z2189,Z2189⟩,Z3456,Z5044⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5184 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1386,(R Z5832 u117 117),Z1386,Z1386⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7000,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3808⟩,⟨⟨Z483,Z5356,Z483,Z483⟩,⟨(R u65 Z1703 65),Z6032,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z7333,Z2825,Z2825⟩,(R Z4310 u127 127)⟩,⟨⟨(R u65 Z847 65),Z5506,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1924,Z6386,Z1924,Z1924⟩,⟨(R u121 Z3047 121),(R (R Z7832 u99 99) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z1127,Z5730,Z1127,Z1127⟩,⟨Z2243,(R Z6827 u116 116),Z2243,Z2243⟩,Z3550,(R (R (R Z5072 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨Z290,(R Z5207 u127 127),Z290,Z290⟩,⟨(R u96 Z1427 96),(R Z5848 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7074 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u76 Z588 76),(R Z5381 u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1754,(R Z6112 u80 80),Z1754,Z1754⟩,⟨(R u40 Z2888 40),(R (R Z7484 u80 80) u116 116),(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4472⟩,⟨⟨(R Z911 u84 84),(R Z5581 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u40 Z2042 40),Z6472,(R u40 Z2042 40),(R u40 Z2042 40)⟩,(R Z3121 u116 116),(R Z4965 u127 127)⟩,⟨⟨(R u96 Z1210 96),(R Z5751 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u76 Z2275 76),(R Z6883 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3596,(R (R Z5096 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22496 ok22496)
