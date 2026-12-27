import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s39148 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3440955) (lf 882793498230161434) (lf 155653)) (node (lf 56628540137507) (lf 1035944471588290644) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893181639) (lf 8043645207327418089526) (lf 13893181639) (lf 13893181639)) (node (lf 1859747) (lf 1103486373450989606) (lf 1859747) (lf 1859747))) (node (node (lf 79791760533807327459983364) (lf 3506533) (lf 891813892429758502) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 1035927976698888216) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849485) (lf 981901273039798330) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 7231799291609604079624) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 119852807421963) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322663) (lf 100059450884136) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 8486457146985404858440) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 7305577262904345001996) (lf 25233924214) (lf 25233924214))) (node (node (lf 1279072873453092876) (lf 954863185889493046) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115557171377) (lf 8412535047308448284716) (lf 106115557171377) (lf 106115557171377)) (node (lf 761941) (lf 9372063007504822370404) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 1071944682177413140) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3342661) (lf 936838893184614436) (lf 1335431)) (node (lf 26940786647049) (lf 1026943869403299936) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399367) (lf 8412634131997808754742) (lf 14027399367) (lf 14027399367)) (node (lf 61029808136231) (lf 1103496269726875696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3424627) (lf 1071957878195994672) (lf 1663115)) (node (lf 35737416572945) (lf 981890277923356696) (lf 35737416572945) (lf 35737416572945)) (node (lf 6375989323) (lf 1144039658134208570) (lf 6375989323) (lf 6375989323)) (node (lf 16040730801) (lf 936836692550746120) (lf 16040730801) (lf 16040730801))) (node (node (lf 14161207443) (lf 100064618266664) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 123151745237032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827015) (lf 9371981927318366765128) (lf 1827015) (lf 1827015)) (node (lf 2007229) (lf 882793497290637324) (lf 2007229) (lf 2007229))) (node (node (lf 12819095703) (lf 116557292929082) (lf 12819095703) (lf 12819095703)) (node (lf 5570617411) (lf 8265006130714777223212) (lf 5570617411) (lf 5570617411)) (node (lf 12913153249393756454942) (lf 1103503963624030216) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3408153) (lf 7305703368091958116372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 122058140024926) (lf 4630618117)) (node (lf 26941055131685) (lf 1144050653250650123) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 8486511180285328752694) (lf 50033081294923) (lf 50033081294923)) (node (lf 135805189808295) (lf 1103496271069052996) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 3473789) (lf 936857586492899398) (lf 647199)) (node (lf 483379) (lf 1144026463994478616) (lf 483379) (lf 483379)) (node (lf 44535523156041) (lf 9150503900445091135552) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023669) (lf 828759097586614280) (lf 2023669) (lf 2023669))) (node (node (lf 14228299908) (lf 123151745089547) (lf 14228299908) (lf 14228299908)) (node (lf 69823216705591) (lf 1035937872303685672) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843401) (lf 9371972922318135263308) (lf 1843401) (lf 1843401)) (node (lf 1148553160883421374) (lf 7674611223571009454092) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 11476967587) (lf 1008911878707740736) (lf 11476967587) (lf 11476967587)) (node (lf 55531042054213) (lf 9150503889449974857772) (lf 55531042054213) (lf 55531042054213)) (node (lf 9371954918371161129118) (lf 936830094608564244) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227941) (lf 8781541973183208931348) (lf 3227941) (lf 3227941)))) (node (node (node (lf 73735) (lf 3490139) (lf 855785095276511268) (lf 73735)) (node (lf 103915728511141) (lf 900814488306286616) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 1144019866924613690) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973761194) (lf 7674476113383164837896) (lf 15973761194) (lf 15973761194))) (node (node (lf 7600842271574581133446) (lf 2684551179) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 65425170161687) (lf 1035953265466703896) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027399313) (lf 9371954901322555981888) (lf 14027399313) (lf 14027399313)) (node (lf 8121147495) (lf 8191237149027105013768) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959676955) (lf 954857684640038923) (lf 3959676955) (lf 3959676955)) (node (lf 9371810785588483047582) (lf 1035947767908483112) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610245001371) (lf 9371981933915436531796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 7305586274501646270484) (lf 3260675) (lf 3260675))) (node (node (lf 6778363941) (lf 1144024265575612488) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311429) (lf 9150611975841031946284) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890896033) (lf 134703329050692) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522861) (lf 828759098526138390) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 286731) (lf 3277119) (lf 6493992588950267789338) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1117009265149542484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 9371810780636921724982) (lf 15503843527) (lf 15503843527)) (node (lf 1603340847750594628) (lf 1103496269055787046) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 900799099506311300) (lf 3457383) (lf 1071957877524906022) (lf 900799099506311300)) (node (lf 11879702699) (lf 109955995090968) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 1117009263874179130) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 828747002958528520) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 123154631229464) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 954863182198259752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1531270608053633044) (lf 8412697192288196706376) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2039993) (lf 8781316788803793485836) (lf 2039993) (lf 2039993))) (node (node (lf 4228112411) (lf 1008906381418037302) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 900814488306401324) (lf 141300197695665) (lf 141300197695665)) (node (lf 14832853197) (lf 134700912934920) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 7305649324896429572116) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3260743) (lf 882796797167697958) (lf 1597579)) (node (lf 1333091880732491784) (lf 1117015861950873696) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13490512009) (lf 8043735279319965663286) (lf 13490512009) (lf 13490512009)) (node (lf 13208400238163494748198) (lf 104465953677374) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5167751181) (lf 3408249) (lf 7674737344151785357360) (lf 5167751181)) (node (lf 11215908654132681310224) (lf 1144019866924613656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7449862223) (lf 7822320312737077985344) (lf 7449862223) (lf 7449862223)) (node (lf 140753461969072) (lf 6272631650169745866760) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1220629) (lf 9328607272) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 900825483422728232) (lf 12953559213) (lf 12953559213)) (node (lf 1630359) (lf 8412670172889455689804) (lf 1630359) (lf 1630359)) (node (lf 69826438225983) (lf 6272631652368769122316) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 105563922088080) (lf 123151745237003) (lf 105563922088080) (lf 105563922088080)) (node (lf 14161584323) (lf 7822320301741961707564) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 738667312957390860) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 891813891221798932) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 1071964474192019524) (lf 9463472261)) (node (lf 26941055082509) (lf 3892641816) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175256455500821782538) (lf 9371972910223507357750) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 2040039) (lf 1103503967784779846) (lf 2040039) (lf 2040039))) (node (node (lf 1302673) (lf 3383707) (lf 999913478834339920) (lf 1302673)) (node (lf 12282388643) (lf 1035944469373550616) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 8412670166292385923136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 855785093397463048) (lf 2023651) (lf 2023651))) (node (node (lf 84022336846697872777953286) (lf 126452897726504) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 96114251522628260181950494) (lf 981896874993221672) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16711950549) (lf 8265123246295321624660) (lf 16711950549) (lf 16711950549)) (node (lf 17249067201) (lf 855785093665898508) (lf 17249067201) (lf 17249067201))) (node (node (lf 12013854883) (lf 1116998269764829248) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 8412670155297269645356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 1103478675795738646) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 720660612841160726) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3318163) (lf 936849888569327652) (lf 1122439)) (node (lf 846773498580123812) (lf 1008900880973791256) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 1008916274136809530) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 6051198663690790535176) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 3892510731) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091763) (lf 1144050653250650136) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107603027) (lf 9371981922920320254016) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7674755336560062316552) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738740763) (lf 1026915282369413164) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369022) (lf 1117015860944044072) (lf 21475369022) (lf 21475369022)) (node (lf 999920078253801626) (lf 9150593986731289870426) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3350935) (lf 6493947549655459119124) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565637) (lf 1008918473160097803) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412634141899923931268) (lf 864791188308705334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345375905) (lf 1103473179177041956) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309873) (lf 891813891356016662) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3408193) (lf 828755800259641370) (lf 548899)) (node (lf 819750800901554310) (lf 1008926172627337306) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 1603340847750348836) (lf 101166479269930) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 1138699) (lf 3162479) (lf 7674737338654227218470) (lf 1138699)) (node (lf 11745452199) (lf 123151745237016) (lf 11745452199) (lf 11745452199)) (node (lf 990904631520952460) (lf 1035947767908483130) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718383) (lf 738678308946083848) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570224147) (lf 126453166161944) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 1035927976698888232) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295916693) (lf 8412724213885960978504) (lf 14295916693) (lf 14295916693)) (node (lf 1007725) (lf 7674521151578461880332) (lf 1007725) (lf 1007725))) (node (node (lf 6375858207) (lf 1116992772206690358) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 1008900880973905964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1008927827197329612) (lf 1103478674856214536) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3293455) (lf 7231871355800711905300) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 882802294725836848) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 1117018059967332363) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646789) (lf 9150539923744552026166) (lf 1646789) (lf 1646789)) (node (lf 16040911047) (lf 134705074077790) (lf 16040911047) (lf 16040911047))) (node (node (lf 774698310208405636) (lf 3506553) (lf 936853188446388286) (lf 774698310208405636)) (node (lf 12953460911) (lf 1008916274136809496) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 8486403099391829803072) (lf 16040730831) (lf 16040730831)) (node (lf 974899) (lf 7453223270889304653832) (lf 974899) (lf 974899))) (node (node (lf 5704458261) (lf 109955994943499) (lf 5704458261) (lf 5704458261)) (node (lf 35738356244527) (lf 1008911876090232872) (lf 35738356244527) (lf 35738356244527)) (node (lf 16577716423) (lf 8265123241897275113548) (lf 16577716423) (lf 16577716423)) (node (lf 140204310388959) (lf 8781388846397831544844) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1008911880453079184) (lf 126453166161978) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235342531) (lf 8486403088396713525292) (lf 15235342531) (lf 15235342531)) (node (lf 140202833862863) (lf 1103490769752735756) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375389) (lf 7305766418486741418004) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 7305658340891777351716) (lf 10000375941)) (node (lf 11068532859376786292772) (lf 116553870016536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410282221763) (lf 900825483422728250) (lf 120410282221763) (lf 120410282221763)) (node (lf 16711983305) (lf 1103512765488545886) (lf 16711983305) (lf 16711983305))) (node (node (lf 1433739) (lf 3539327) (lf 1433739) (lf 1433739)) (node (lf 20669939748) (lf 1026940568519524376) (lf 20669939748) (lf 20669939748)) (node (lf 14027448525) (lf 8265123235300205346880) (lf 14027448525) (lf 14027448525)) (node (lf 1859763) (lf 936849886690279432) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 94561892663303) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 140200686117039) (lf 1144026463994478632) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909840411) (lf 9371927890719907987540) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105569) (lf 936849886958714892) (lf 2105569) (lf 2105569))) (node (node (lf 8338730055520019054755) (lf 954873081225707592) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 8265123224305089069100) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212113) (lf 1103496267982045206) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457321) (lf 792721505414152214) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3440993) (lf 7674737337554715590692) (lf 1122313)) (node (lf 846773498580074636) (lf 100059450884120) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344237589254090412032012) (lf 1144024264971190330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 7231790284410349322248) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 109960223064088) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 900814488306286632) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698586323) (lf 8265060189303468556360) (lf 14698586323) (lf 14698586323)) (node (lf 17114783975) (lf 720657313635139596) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871821664394) (lf 1144008871808172039) (lf 86871821664394) (lf 86871821664394)) (node (lf 106115691421873) (lf 1144050653250650152) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321755) (lf 9150621008329054142554) (lf 6510321755) (lf 6510321755)) (node (lf 3383707) (lf 792721505279934484) (lf 3383707) (lf 3383707))) (node (node (lf 125355399856260) (lf 1117004865827602443) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 981884780365168694) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 1103486373316771876) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 7453367393773962166294) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 999900282681540634) (lf 1204357)) (node (lf 8486322024707295297670) (lf 1117012562409111563) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142137864) (lf 9371846809433940754486) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15369543845) (lf 1103486374122078256) (lf 15369543845) (lf 15369543845))) (node (node (lf 614411) (lf 3342703) (lf 855785096081817648) (lf 614411)) (node (lf 16040452263) (lf 139646432919576) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 1035951066443415610) (lf 5436465223) (lf 5436465223)) (node (lf 1958097) (lf 855771899257929736) (lf 1958097) (lf 1958097))) (node (node (lf 12013707411) (lf 139647037456408) (lf 12013707411) (lf 12013707411)) (node (lf 16644513974) (lf 109955995090984) (lf 16644513974) (lf 16644513974)) (node (lf 9003002017000365523092) (lf 8486529204579442917448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105589) (lf 747685508469276684) (lf 2105589) (lf 2105589))) (node (node (lf 14966595743) (lf 109960223064122) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 7379562415175108132908) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 1103489669972656136) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227927) (lf 8781397857995132813332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 107764488863812) (lf 2483101701)) (node (lf 11611234467) (lf 1117019159478976523) (lf 11611234467) (lf 11611234467)) (node (lf 14027399305) (lf 8486484158687564480566) (lf 14027399305) (lf 14027399305)) (node (lf 131407143526599) (lf 1103496270666399806) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828891447050372) (lf 3375485) (lf 936856486981271620) (lf 918828891447050372)) (node (lf 12953460881) (lf 1144024264971190296) (lf 12953460881) (lf 12953460881)) (node (lf 14966972615) (lf 8043699256020504772672) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7305658325498614562824) (lf 811091) (lf 811091))) (node (node (lf 116558232961156) (lf 116553870016523) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211743) (lf 954873077803057192) (lf 35738356211743) (lf 35738356211743)) (node (lf 1108007568218308758) (lf 8412724216084984234060) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1153061708850118878) (lf 7453232280287582666764) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2885984291) (lf 900825487650652224) (lf 2885984291) (lf 2885984291)) (node (lf 1613893) (lf 8043699245025388494892) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 134702523645972) (lf 14967070879) (lf 14967070879)) (node (lf 3522845) (lf 8781532965983954173972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 828759099465662500) (lf 13221666949)) (node (lf 97318390292621) (lf 126450682626072) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1008911876090232890) (lf 14698504387) (lf 14698504387)) (node (lf 16040878251) (lf 6272523563778688778248) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695879) (lf 9328607239) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 1026943867054456856) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 9371927879724791709760) (lf 14027432137) (lf 14027432137)) (node (lf 2007269) (lf 7305766411889671651336) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 900814488306286603) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144030826654) (lf 1117009263874179112) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 104576584816600607743361050) (lf 9371954912317672259668) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3187075) (lf 8781559983183671934988) (lf 3187075) (lf 3187075))) (node (node (lf 3020234789) (lf 1035937874518523976) (lf 3020234789) (lf 3020234789)) (node (lf 112713432342661) (lf 9371927868729675431980) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345490641) (lf 134701584220202) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326251) (lf 936836693490270230) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852274697) (lf 3375461) (lf 7305703377987562766374) (lf 40133852274697)) (node (lf 4228259887) (lf 954863182198259736) (lf 4228259887) (lf 4228259887)) (node (lf 121510062301387) (lf 1026932871938015290) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958119) (lf 8191020976244990836744) (lf 1958119) (lf 1958119))) (node (node (lf 10805715081) (lf 116557292929048) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841255) (lf 1008900880973791272) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728707) (lf 9371864833728054919240) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 6493920523659648335884) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111373) (lf 900819990092513334) (lf 1812111373) (lf 1812111373)) (node (lf 141300197744825) (lf 7527091331768779194412) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321749) (lf 9371972933313251541088) (lf 6510321749) (lf 6510321749)) (node (lf 3260681) (lf 891800697082265620) (lf 3260681) (lf 3260681))) (node (node (lf 30239321546787) (lf 981901276328181844) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 1144014369366425654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892579) (lf 1103496268921569316) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 747685509408800794) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286725) (lf 3473723) (lf 891800697484918810) (lf 286725)) (node (lf 56628540203047) (lf 1035944469373550603) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 8265006136212335362102) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1103489671985922086) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 3539301) (lf 909828290939273254) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 1116992771199516696) (lf 4228243495) (lf 4228243495)) (node (lf 121510062301381) (lf 1008922871206674490) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 7305586267904576503816) (lf 16040911023) (lf 16040911023))) (node (node (lf 14027202705) (lf 123151744958471) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322647) (lf 864791188308672552) (lf 135802505322647) (lf 135802505322647)) (node (lf 46734814781461) (lf 9150539933640156676168) (lf 46734814781461) (lf 46734814781461)) (node (lf 25233924214) (lf 7453151215494289850380) (lf 25233924214) (lf 25233924214))) (node (node (lf 156136825323532) (lf 981884783653765174) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115557171361) (lf 9150404810258172526636) (lf 106115557171361) (lf 106115557171361)) (node (lf 761933) (lf 9372063008604333998182) (lf 761933) (lf 761933)) (node (lf 3244301) (lf 6125057704176870785044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3162439) (lf 792724804620124198) (lf 1597575)) (node (lf 1333091880732508196) (lf 1026943869671735392) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14027399367) (lf 8486421108292781178934) (lf 14027399367) (lf 14027399367)) (node (lf 65427854647335) (lf 1103503966308384816) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155085) (lf 3506547) (lf 7305766433879904206896) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 1008911876090232856) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449731147) (lf 1117019159478976570) (lf 7449731147) (lf 7449731147)) (node (lf 2105553) (lf 999887087334047752) (lf 2105553) (lf 2105553))) (node (node (lf 12013756563) (lf 100059182333963) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 125351036928040) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 9372062992111659581512) (lf 2023647) (lf 2023647)) (node (lf 1810621) (lf 891800696545394700) (lf 1810621) (lf 1810621))) (node (node (lf 14966841503) (lf 116553870163979) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 9150449846254446313516) (lf 6644359235) (lf 6644359235)) (node (lf 12913288357932668928030) (lf 1103512759717183496) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3424537) (lf 7674638249566820237332) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 891820489096872004) (lf 2483200005)) (node (lf 26941055131661) (lf 1144050654123114616) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 9150593966940080570422) (lf 50032947060803) (lf 50032947060803)) (node (lf 9076870067985174806694) (lf 1103503967650562116) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 3506557) (lf 999907981276201030) (lf 81605370723245044590002182)) (node (lf 417827) (lf 981901273039798296) (lf 417827) (lf 417827)) (node (lf 53331750412361) (lf 9371864829330008408128) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 7305703361494888349704) (lf 2007267) (lf 2007267))) (node (node (lf 1237015) (lf 125353386082344) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 1117002666804314152) (lf 69823216705583) (lf 69823216705583)) (node (lf 2040033) (lf 9150621000632472748108) (lf 2040033) (lf 2040033)) (node (lf 17249067257) (lf 828759097855049740) (lf 17249067257) (lf 17249067257))) (node (node (lf 12013838499) (lf 1008911876090232843) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 9371864818334892130348) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 134700913049622) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7674755343157132083220) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3539291) (lf 882806693040783396) (lf 188423)) (node (lf 97318390243469) (lf 918828887084204056) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 918844280247222330) (lf 42336231399437) (lf 42336231399437)) (node (lf 15973564586) (lf 5534689829625983565832) (lf 15973564586) (lf 15973564586))) (node (node (lf 1187857) (lf 94560952975371) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 1117018059967332376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101206673) (lf 9150611986836148224064) (lf 15101206673) (lf 15101206673)) (node (lf 8121147447) (lf 8781532959386884407304) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107160603) (lf 954857688331354156) (lf 6107160603) (lf 6107160603)) (node (lf 1144019320927797406) (lf 1117012562409111592) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 120410684874907) (lf 9372062998708729348180) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293443) (lf 7674521155976508391444) (lf 3293443) (lf 3293443))) (node (node (lf 6778298373) (lf 954875276826345483) (lf 6778298373) (lf 6778298373)) (node (lf 125908377182341) (lf 9371972904725949218860) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821457) (lf 134703463268422) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 7305703369191469744150) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3309887) (lf 828752501724708890) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1144030862041055243) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486430125394151096454) (lf 7527172402059630149686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1603340847750594596) (lf 1103503965637296166) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 900799099506311300) (lf 3178861) (lf 7231979452087373643814) (lf 900799099506311300)) (node (lf 11879702695) (lf 112155286781976) (lf 11879702695) (lf 11879702695)) (node (lf 990906280989769924) (lf 1144030862041055290) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040911055) (lf 7231817306008113594376) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812111379) (lf 125353386082328) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 981884780365135912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200348022960848916) (lf 8486484168583169130568) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1040507) (lf 720658413146783756) (lf 1040507) (lf 1040507))) (node (node (lf 6375596059) (lf 1026920779927552054) (lf 6375596059) (lf 6375596059)) (node (lf 141300197630113) (lf 918828887084318764) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305045) (lf 87970058035208) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 7674584206371291693076) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3293511) (lf 891803996422455334) (lf 1335443)) (node (lf 1400875) (lf 1117015860944044043) (lf 1400875) (lf 1400875)) (node (lf 13490512009) (lf 8265096208204882935862) (lf 13490512009) (lf 13490512009)) (node (lf 13208400242012120989734) (lf 134703329247300) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 8191246178216592326704) (lf 81000834017446539126980612)) (node (lf 11215908654132547092496) (lf 918844280247222296) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448523) (lf 8043681241621995257920) (lf 14027448523) (lf 14027448523)) (node (lf 1007735) (lf 828752500516749320) (lf 1007735) (lf 1007735))) (node (node (lf 172051) (lf 105562176487464) (lf 172051) (lf 172051)) (node (lf 12886450348) (lf 918839882200645672) (lf 12886450348) (lf 12886450348)) (node (lf 2023575) (lf 8486457149184428113996) (lf 2023575) (lf 2023575)) (node (lf 14093884496544902529118) (lf 828752500785184780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123156108132496) (lf 125351036928011) (lf 123156108132496) (lf 123156108132496)) (node (lf 15235326147) (lf 8043681230626878980140) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862875) (lf 1103478675124649996) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244315) (lf 936849887495585812) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 936857584882286662) (lf 10000343173)) (node (lf 59926672416805) (lf 105557411561496) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175256455500754599946) (lf 9150620988537844842550) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1892553) (lf 1103512763877933126) (lf 1892553) (lf 1892553))) (node (node (lf 1433745) (lf 3408255) (lf 1071971072872398928) (lf 1433745)) (node (lf 12282388627) (lf 1117009263874179096) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 8486457142587358347328) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 882806691161735176) (lf 2023635) (lf 2023635))) (node (node (lf 10256524826167014998022) (lf 126453166161960) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691372719) (lf 1008918473160097832) (lf 106115691372719) (lf 106115691372719)) (node (lf 136354475966664) (lf 8412697198885266473044) (lf 136354475966664) (lf 136354475966664)) (node (lf 2105593) (lf 882806691430170636) (lf 2105593) (lf 2105593))) (node (node (lf 15235080355) (lf 918844280247222279) (lf 15235080355) (lf 15235080355)) (node (lf 97926681115943859833552900) (lf 8486457131592242069548) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818512) (lf 134702523662358) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 828747003898052630) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3342687) (lf 1071957877390688292) (lf 1237127)) (node (lf 792728653582860428) (lf 1026915279751708696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 59928820162573) (lf 1026930672914726970) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 6124985639985762959368) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473609) (lf 9328607256) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 819749693805658152) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586627) (lf 9372062987713613070400) (lf 6107586627) (lf 6107586627)) (node (lf 17114800375) (lf 8781650052977196253192) (lf 17114800375) (lf 17114800375))) (node (node (lf 50031738707987) (lf 1035922481624170540) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 1117018059967332392) (lf 175926223028272) (lf 175926223028272)) (node (lf 990912328639266970) (lf 9371954915616207143002) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3449251) (lf 738678309751390228) (lf 3449251) (lf 3449251))) (node (node (lf 94569074278532) (lf 1008918476045942860) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670170696942895236) (lf 900819985864540214) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 1103475378200330276) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375413) (lf 936849887629803542) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 855785094605422618) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1026940568519524363) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 8412616117599299239990) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789637) (lf 1103512761998884906) (lf 15369789637) (lf 15369789637))) (node (node (lf 106507) (lf 3244399) (lf 8191246172719034187814) (lf 106507)) (node (lf 12819226795) (lf 125351036928024) (lf 12819226795) (lf 12819226795)) (node (lf 990906280989720716) (lf 1117012562409111610) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 140203773452495) (lf 747685508200841224) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5570256915) (lf 136348502523928) (lf 5570256915) (lf 5570256915)) (node (lf 12886417590) (lf 1116992771199516712) (lf 12886417590) (lf 12886417590)) (node (lf 14832804037) (lf 8486511190180933402696) (lf 14832804037) (lf 14832804037)) (node (lf 1007709) (lf 6051225687487578062860) (lf 1007709) (lf 1007709))) (node (node (lf 10805829787) (lf 1116992772475125814) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595480224) (lf 1026915279751823404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1826911) (lf 134702523547656) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 7305658332095684329492) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1089541) (lf 3195211) (lf 891809493980594224) (lf 1089541)) (node (lf 10994466657705893576714) (lf 1117018061242564708) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13490495625) (lf 9371900852629469298742) (lf 13490495625) (lf 13490495625)) (node (lf 16040911015) (lf 134706147819630) (lf 16040911015) (lf 16040911015))) (node (node (lf 918813498284261508) (lf 3539321) (lf 1071961177267748926) (lf 918813498284261508)) (node (lf 106114751766673) (lf 1026930672914726936) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 9150485886046581620800) (lf 13893198023) (lf 13893198023)) (node (lf 1007715) (lf 7674584199774221926408) (lf 1007715) (lf 1007715))) (node (node (lf 172037) (lf 109960491499560) (lf 172037) (lf 172037)) (node (lf 35738356244511) (lf 1116998268757737512) (lf 35738356244511) (lf 35738356244511)) (node (lf 14966907031) (lf 8412697194487219961932) (lf 14966907031) (lf 14966907031)) (node (lf 140204310388927) (lf 828753600296828940) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123158188531856) (lf 136348502523962) (lf 123158188531856) (lf 123158188531856)) (node (lf 14161633475) (lf 9150485875051465343020) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862815) (lf 1103492968776024076) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 7305793440084505690132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 7453232293481722200100) (lf 11074117765)) (node (lf 11068532857727317475340) (lf 119852807553048) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13758980291) (lf 918839882200645690) (lf 13758980291) (lf 13758980291)) (node (lf 2040009) (lf 5460866824533992112136) (lf 2040009) (lf 2040009))) (node (node (lf 1695883) (lf 9059893259) (lf 1695883) (lf 1695883)) (node (lf 20669939732) (lf 1035947767908483096) (lf 20669939732) (lf 20669939732)) (node (lf 14027448521) (lf 8412697187890150195264) (lf 14027448521) (lf 14027448521)) (node (lf 1728691) (lf 999900281473581064) (lf 1728691) (lf 1728691))) (node (node (lf 12282159251) (lf 94561892663307) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117023) (lf 981901273039798312) (lf 140200686117023) (lf 140200686117023)) (node (lf 104576584825608357357961290) (lf 8412724220483030745172) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105537) (lf 7231979437793722482700) (lf 2105537) (lf 2105537))) (node (node (lf 1351717) (lf 981894678989979720) (lf 1351717) (lf 1351717)) (node (lf 125908377182403) (lf 8412697176895033917484) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321425) (lf 1103512760656707606) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 101165808402454) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852209157) (lf 3490145) (lf 828755801064947750) (lf 40133852209157)) (node (lf 1433647) (lf 864791188308672536) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 954875276826345530) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648378493358686254) (lf 7305577260705321746440) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10805715085) (lf 109955994812427) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 918828887084204072) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916739) (lf 8412634141893413404744) (lf 14295916739) (lf 14295916739)) (node (lf 2089207) (lf 6051198665889813790732) (lf 2089207) (lf 2089207))) (node (node (lf 119857371897994) (lf 100059450884107) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115691421857) (lf 819749694074175532) (lf 106115691421857) (lf 106115691421857)) (node (lf 6241869909) (lf 9371981937213971415130) (lf 6241869909) (lf 6241869909)) (node (lf 3178761) (lf 101165808386068) (lf 3178761) (lf 3178761))) (node (node (lf 1026915284114751620) (lf 1117004867103031372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 1008906378532044854) (lf 56629748359235) (lf 56629748359235)) (node (lf 1876195) (lf 1103489671851704356) (lf 1876195) (lf 1876195)) (node (lf 3506485) (lf 7674728322658879438870) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 747687708834709540) (lf 1335429)) (node (lf 26940786663461) (lf 1117012563684425818) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 7822338321638029361206) (lf 114912455614661) (lf 114912455614661)) (node (lf 1099004218327990436) (lf 1103489672657010736) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155211) (lf 3482023) (lf 882806693846089776) (lf 1155211)) (node (lf 16040583343) (lf 900825483422728216) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 1117015860944044090) (lf 6376005711) (lf 6376005711)) (node (lf 1958065) (lf 882793497022201864) (lf 1958065) (lf 1958065))) (node (node (lf 14161191059) (lf 94567060045864) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 112155286781992) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827027) (lf 9150611991234194735176) (lf 1827027) (lf 1827027)) (node (lf 2105565) (lf 765699906978791436) (lf 2105565) (lf 2105565))) (node (node (lf 10671579287) (lf 112155286781959) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 7527136367765052981292) (lf 4765294659) (lf 4765294659)) (node (lf 69825498701903) (lf 1103490769484300296) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 7231889370199221420052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3391821) (lf 108864000491590) (lf 4630585349)) (node (lf 11745452195) (lf 1117019160754192486) (lf 11745452195) (lf 11745452195)) (node (lf 14027399305) (lf 9150566945342316298294) (lf 14027399305) (lf 14027399305)) (node (lf 127008828350631) (lf 1103512763341062206) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3391869) (lf 999906881764573252) (lf 253969)) (node (lf 864788446912544912) (lf 954875276826345496) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714439) (lf 8265060184905422045248) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 7674593206973476683784) (lf 811059) (lf 811059))) (node (node (lf 14228299922) (lf 119855827861544) (lf 14228299922) (lf 14228299922)) (node (lf 69823350956087) (lf 981894675969933352) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843413) (lf 9150593979034708475980) (lf 1843413) (lf 1843413)) (node (lf 1153061708850118846) (lf 7674593209172499939340) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2886000675) (lf 900825487919087680) (lf 2886000675) (lf 2886000675)) (node (lf 55530505150531) (lf 8265060173910305767468) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202699612367) (lf 101165002874900) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359011) (lf 7453376399873705295892) (lf 3359011) (lf 3359011)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 7305703376888051138596) (lf 13221798021)) (node (lf 103915460059301) (lf 136347495235608) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1026926274868150330) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040681643) (lf 828739306377019400) (lf 16040681643) (lf 16040681643))) (node (node (lf 1433759) (lf 112159246352395) (lf 1433759) (lf 1433759)) (node (lf 34638307680295) (lf 1035951066443415576) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101206733) (lf 8412724209487914467392) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 8191210127429340741640) (lf 2007253) (lf 2007253))) (node (node (lf 153933305790484) (lf 918828887084204043) (lf 153933305790484) (lf 153933305790484)) (node (lf 1144019871287656622) (lf 1144030862041055272) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 122610379350219) (lf 9150611997831264501844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195139) (lf 720658413683654676) (lf 3195139) (lf 3195139))) (node (node (lf 55528357437477) (lf 1117002667811340360) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377215173) (lf 8412724198492798189612) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025113761) (lf 134701986873392) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 828752501456273430) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926016521) (lf 3391845) (lf 7674638259462424887334) (lf 40134926016521)) (node (lf 7449485359) (lf 981884780365135896) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 1035940071326974010) (lf 114912724082829) (lf 114912724082829)) (node (lf 2089199) (lf 8781316786604770230280) (lf 2089199) (lf 2089199))) (node (node (lf 11879456905) (lf 116553869885451) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 1026915279751708712) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728659) (lf 8043735289215570313288) (lf 1728659) (lf 1728659)) (node (lf 2023607) (lf 828743704692031500) (lf 2023607) (lf 2023607))) (node (node (lf 6241345557) (lf 918834388870463542) (lf 6241345557) (lf 6241345557)) (node (lf 106115691323553) (lf 7822239236948668891180) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321741) (lf 9150621011627589025888) (lf 6510321741) (lf 6510321741)) (node (lf 3293449) (lf 909815095591780372) (lf 3293449) (lf 3293449))) (node (node (lf 56627600613411) (lf 1008922874092453972) (lf 56627600613411) (lf 56627600613411)) (node (lf 12027736542807803314182) (lf 7379562420672666271798) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007363) (lf 1103478676869480486) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 765699907918315546) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 936836693758705690) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1117009264881107028) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893165251) (lf 8412580088802280210486) (lf 13893165251) (lf 13893165251)) (node (lf 55531981545509) (lf 1103490771497566246) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 79791760605869320014209030) (lf 3359079) (lf 936849888703545382) (lf 79791760605869320014209030)) (node (lf 7449468967) (lf 1144014369366392856) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 1026937269984591930) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 8191029983444245594120) (lf 17114718415) (lf 17114718415))) (node (node (lf 7674638256168252833928) (lf 123154362794008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7010591510958326464662) (lf 900819985864507432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531274456545771588) (lf 9371900862525073948744) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 3080313) (lf 7674512144379207122956) (lf 3080313) (lf 3080313))) (node (node (lf 1302559) (lf 1008906381149601846) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 9371765739143089799212) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101305051) (lf 1103458883646619656) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 6493992585651732906004) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3211591) (lf 101166211137574) (lf 1204363)) (node (lf 1333088032240467976) (lf 1035951068658057312) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 114912455614601) (lf 9150503894947532996662) (lf 114912455614601) (lf 114912455614601)) (node (lf 13208400242012121219142) (lf 1103512762401538096) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 42334217707533) (lf 3252619) (lf 7453367408067613327408) (lf 42334217707533)) (node (lf 11215841098488869093392) (lf 1026926274868150296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6375989319) (lf 1144050653250650170) (lf 6375989319) (lf 6375989319)) (node (lf 2105521) (lf 1071944681372106760) (lf 2105521) (lf 2105521))) (node (node (lf 14161240211) (lf 9060171816) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 136347495383080) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826967) (lf 8043735291414593568844) (lf 1826967) (lf 1826967)) (node (lf 140753864720572) (lf 936836692819181580) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 123708011454623) (lf 119852807700491) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 9371810775139363586092) (lf 13356277955) (lf 13356277955)) (node (lf 12913288357382577569822) (lf 1103463281961631756) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3490073) (lf 855785094202769428) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3178833) (lf 936856485370658884) (lf 4630683653)) (node (lf 24741897609229) (lf 94560953106456) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 9371954895824997842998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892581) (lf 1103512763743715396) (lf 1892581) (lf 1892581))) (node (node (lf 1187979) (lf 3539325) (lf 1071965575314260038) (lf 1187979)) (node (lf 417811) (lf 1008922871206674456) (lf 417811) (lf 417811)) (node (lf 53331750395977) (lf 8043735284817523802176) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 7453277314084833198088) (lf 2007251) (lf 2007251))) (node (node (lf 30238247673875) (lf 125351036780555) (lf 30238247673875) (lf 30238247673875)) (node (lf 69823216672815) (lf 1144024264971190312) (lf 69823216672815) (lf 69823216672815)) (node (lf 2040009) (lf 9371981929517390020684) (lf 2040009) (lf 2040009)) (node (lf 2105599) (lf 7231916387398939181068) (lf 2105599) (lf 2105599))) (node (node (lf 15235063971) (lf 1026926277217255488) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021381) (lf 8043735273822407524396) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401457348688) (lf 1103472078725873686) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 8191291198819703324692) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3162463) (lf 891813892295540772) (lf 319495)) (node (lf 103915728511117) (lf 954857684640038936) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 954873077803057210) (lf 51132727140421) (lf 51132727140421)) (node (lf 15168258218) (lf 5682263782215928414216) (lf 15168258218) (lf 15168258218))) (node (node (lf 1140957193) (lf 100064618266648) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 1144039658134208536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8265082710607389065360) (lf 9371972915721065496640) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 7674737322161552801800) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959644179) (lf 981879286095626284) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 1144034160575987752) (lf 1581121) (lf 1581121)) (node (lf 999920078253867210) (lf 8412724223781565628506) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 720660612706942996) (lf 3318163) (lf 3318163))) (node (node (lf 88255274378863047984037892) (lf 954875280517398604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 9150620983040286703660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101206689) (lf 134704134357072) (lf 15101206689) (lf 15101206689)) (node (lf 3211569) (lf 855785094336987158) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 7453223280784909303834) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1144030862913814612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 1603336999258325028) (lf 1103512761730449446) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 109960357789828) (lf 3195245) (lf 7305766428382346068006) (lf 109960357789828)) (node (lf 12819243183) (lf 116553870163992) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 1008926169741606970) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16040911023) (lf 7305604282303086018568) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127763) (lf 125351036649483) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1008906378532012072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531274456545656852) (lf 9150566955237920948296) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1007707) (lf 7231799293808627335180) (lf 1007707) (lf 1007707))) (node (node (lf 4228112407) (lf 1035927978913873974) (lf 4228112407) (lf 4228112407)) (node (lf 7121298999747529801888) (lf 954857684640153644) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101305037) (lf 1103472077786349576) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 6494001592850987663380) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3342663) (lf 936839992696242214) (lf 1597587)) (node (lf 32438747504683) (lf 1144037459715145824) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027399365) (lf 8412670160794827784246) (lf 14027399365) (lf 14027399365)) (node (lf 15504007367) (lf 134703463465030) (lf 15504007367) (lf 15504007367))) (node (node (lf 95117487743109) (lf 3449251) (lf 882809992917844030) (lf 95117487743109)) (node (lf 106114751783085) (lf 954873077803057176) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 8265042170506912530496) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 7231862342004387381256) (lf 974947) (lf 974947))) (node (node (lf 204821) (lf 109955994943495) (lf 204821) (lf 204821)) (node (lf 1564735) (lf 954868679756480552) (lf 1564735) (lf 1564735)) (node (lf 14967005383) (lf 9150539935839179931724) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529086) (lf 7305649320498383061004) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123158188531870) (lf 125353654517818) (lf 123158188531870) (lf 123158188531870)) (node (lf 13624729795) (lf 8265042159511796252716) (lf 13624729795) (lf 13624729795)) (node (lf 17114603743) (lf 134702523580428) (lf 17114603743) (lf 17114603743)) (node (lf 3277083) (lf 999900282278887444) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 936859783905542218) (lf 11074084997)) (node (lf 59926672416781) (lf 109955994943512) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410416455883) (lf 9371981917422762115126) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040037) (lf 1103512764146368586) (lf 2040037) (lf 2040037))) (node (node (lf 1695889) (lf 3441023) (lf 8191291225207982391364) (lf 1695889)) (node (lf 100067571941522) (lf 1144030862041055256) (lf 100067571941522) (lf 100067571941522)) (node (lf 12396644407632502292496) (lf 9150539929242110165056) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 891813890416492552) (lf 2023603) (lf 2023603))) (node (node (lf 10256632912558071889926) (lf 136348502523944) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115691372703) (lf 1026932871938015272) (lf 106115691372703) (lf 106115691372703)) (node (lf 1794139) (lf 8486484175180238897236) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 891813890684928012) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013887651) (lf 918844284206678088) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943860034904068) (lf 9150539918246993887276) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 193520556802128) (lf 1103489670912180246) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326247) (lf 738678309885607958) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3375457) (lf 7305793448880598712356) (lf 1368199)) (node (lf 846773498580123788) (lf 1116987273641295896) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 59928551661581) (lf 1035937872303685690) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315497005) (lf 6493920521460625080328) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957257) (lf 105562176487448) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 94561892663336) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586579) (lf 7822338331533634011208) (lf 6107586579) (lf 6107586579)) (node (lf 2040055) (lf 5534689831825006821388) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 1116987273641295883) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 21475369008) (lf 1144039658134208552) (lf 21475369008) (lf 21475369008)) (node (lf 999919527894007962) (lf 9150612001129799385178) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3514795) (lf 747685509006147604) (lf 3514795) (lf 3514795))) (node (node (lf 125355869642914) (lf 1026932874555457612) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670172895966150788) (lf 918834384642457654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859683) (lf 1103478676735262756) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 999900282413105174) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 909828290133966874) (lf 1106053)) (node (lf 1035927981061849222) (lf 1026940571136852058) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120437257) (lf 8486403093894271664182) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369789605) (lf 134702523875376) (lf 15369789605) (lf 15369789605))) (node (node (lf 221195) (lf 3285391) (lf 828759099868315690) (lf 221195)) (node (lf 16040452267) (lf 126450682773528) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 1144034160575987770) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 792721504474628104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10134659219) (lf 136347495104523) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 1144014369366392872) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803989) (lf 9150593976835685220424) (lf 14832803989) (lf 14832803989)) (node (lf 893021) (lf 828747003226963980) (lf 893021) (lf 893021))) (node (node (lf 10805829783) (lf 105562176487482) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933327044768) (lf 1116987273641410604) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 53332690034767) (lf 101164197568520) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162391) (lf 7453232284685629177876) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3244363) (lf 936845490254381104) (lf 872488965)) (node (lf 10994520702000933650442) (lf 1144039659006836836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13490495625) (lf 8265123229802647207990) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1103489673596534846) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046280383705464964) (lf 3187075) (lf 891820490707484740) (lf 7527046280383705464964)) (node (lf 12953460909) (lf 1035937872303685656) (lf 12953460909) (lf 12953460909)) (node (lf 14966972619) (lf 9371846814931498893376) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 828753600028393480) (lf 1007699) (lf 1007699))) (node (node (lf 696341) (lf 112159246352424) (lf 696341) (lf 696341)) (node (lf 69823350956091) (lf 1144019866924613672) (lf 69823350956091) (lf 69823350956091)) (node (lf 16577716375) (lf 9150566957436944203852) (lf 16577716375) (lf 16577716375)) (node (lf 140204310257855) (lf 7231871351402665394188) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1335331) (lf 136347495383051) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 9371846803936382615596) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 134700913033236) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 7453367392674450538516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 828755800930730020) (lf 13221601413)) (node (lf 97318390292645) (lf 123151745089560) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698520779) (lf 954868679756480570) (lf 14698520779) (lf 14698520779)) (node (lf 136354878750920) (lf 720652915320127496) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1302663) (lf 9060024331) (lf 1302663) (lf 1302663)) (node (lf 169328146415636) (lf 1117012562409111576) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101206735) (lf 8486484164185122619456) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 1071957875511640072) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12282224791) (lf 94567328596012) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833775) (lf 1008922871206674472) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584825608357357961242) (lf 8486511196778003169364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17248821441) (lf 7453376395475658784780) (lf 17248821441) (lf 17248821441))) (node (node (lf 2751766563) (lf 1008916276754251848) (lf 2751766563) (lf 2751766563)) (node (lf 117111747322053) (lf 8486484153190006341676) (lf 117111747322053) (lf 117111747322053)) (node (lf 17248821471) (lf 134701181567012) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 882793497961725974) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40134925950981) (lf 3514795) (lf 828759099599880230) (lf 40134925950981)) (node (lf 3288719403) (lf 900819985864507416) (lf 3288719403) (lf 3288719403)) (node (lf 100344827939109294114897932) (lf 981896874993221690) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648386740299874350) (lf 7453151213295266594824) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 11879456909) (lf 109960491499544) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 954857684640038952) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 8486421118188385828936) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 6124985642184786214924) (lf 17114783927) (lf 17114783927))) (node (node (lf 119857170497674) (lf 100064886734902) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691389105) (lf 7084369473998944649260) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869901) (lf 9372063002007264231514) (lf 6241869901) (lf 6241869901)) (node (lf 3211529) (lf 855771900063236116) (lf 3211529) (lf 3211529))) (node (node (lf 125355869642884) (lf 1144026464598868044) (lf 125355869642884) (lf 125355869642884)) (node (lf 56630151028807) (lf 1026920777309962294) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 1103490771363348516) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 7674755344256643710998) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 792723705108496420) (lf 1597573)) (node (lf 22542605918217) (lf 1144034160575987723) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 8043699250522946633782) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1103490772168654896) (lf 1892455) (lf 1892455))) (node (node (lf 1269899) (lf 3359091) (lf 891813893100847152) (lf 1269899)) (node (lf 1450033) (lf 918839882200645656) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 1144037459110920250) (lf 7449747535) (lf 7449747535)) (node (lf 17248936145) (lf 891800696276959240) (lf 17248936145) (lf 17248936145))) (node (node (lf 10403111059) (lf 94560953106443) (lf 10403111059) (lf 10403111059)) (node (lf 16644571321) (lf 116553870164008) (lf 16644571321) (lf 16644571321)) (node (lf 1728711) (lf 9371972920119112007752) (lf 1728711) (lf 1728711)) (node (lf 2105533) (lf 101165808320524) (lf 2105533) (lf 2105533))) (node (node (lf 12819095707) (lf 112155286781963) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 7822284272944942678060) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701855) (lf 1103492968507588616) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 828759098391920660) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3440973) (lf 111063023747146) (lf 1409392645)) (node (lf 783720904639398026) (lf 1144040757645852683) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1646729) (lf 9371927874227233570870) (lf 1646729) (lf 1646729)) (node (lf 135805726941383) (lf 1103490773510832196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 3416479) (lf 1071964475802632260) (lf 253963)) (node (lf 1466419) (lf 1008918473160097816) (lf 1466419) (lf 1466419)) (node (lf 16040845519) (lf 8412634137495366893632) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 8191102041038283653128) (lf 679987) (lf 679987))) (node (node (lf 116558232961156) (lf 119852807553035) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956079) (lf 1008916274136809512) (lf 69823350956079) (lf 69823350956079)) (node (lf 1745097) (lf 9371954907919625748556) (lf 1745097) (lf 1745097)) (node (lf 1153061708849987774) (lf 828755799320117260) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 87650737709102135901454371) (lf 954868679756480523) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 46734412161093) (lf 8412634126500250615852) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 1103486372243030036) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 7674737328758622568468) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7453277329477995986980) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 139646432772120) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1035933474257109050) (lf 1679437) (lf 1679437)) (node (lf 15235375275) (lf 7231754255613330292744) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695903) (lf 136348770959367) (lf 1695903) (lf 1695903)) (node (lf 34638307581975) (lf 1117015860944044056) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027432081) (lf 8486511185782886891584) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 7453367386077380771848) (lf 2023543) (lf 2023543))) (node (node (lf 153933305774088) (lf 918828891312324652) (lf 153933305774088) (lf 153933305774088)) (node (lf 1144019871287656606) (lf 1008926169741606952) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 121510733439179) (lf 9371972926716181774420) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 6124994653782087483412) (lf 3227907) (lf 3227907))) (node (node (lf 2751766533) (lf 1117002668079775816) (lf 2751766533) (lf 2751766533)) (node (lf 125908377247941) (lf 8486511174787770613804) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305041) (lf 16443179168) (lf 15101305041) (lf 15101305041)) (node (lf 3440941) (lf 828753600967917590) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40134926082057) (lf 3424613) (lf 855785095410728998) (lf 40134926082057)) (node (lf 3154468903) (lf 1008906378532012056) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849541) (lf 1117004865827602490) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958095) (lf 720658412878348296) (lf 1958095) (lf 1958095))) (node (node (lf 14026940553) (lf 119852807421959) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 1116987273641295912) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 8265096218100487585864) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 7010429357724455305228) (lf 2039929) (lf 2039929))) (node (node (lf 156136825372692) (lf 954863185621057590) (lf 156136825372692) (lf 156136825372692)) (node (lf 141300197744817) (lf 8043600165833586163756) (lf 141300197744817) (lf 141300197744817)) (node (lf 794717) (lf 9372063005305799114848) (lf 794717) (lf 794717)) (node (lf 3326217) (lf 936836693356052500) (lf 3326217) (lf 3326217))) (node (node (lf 30239724216359) (lf 1026937269984591883) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736546106405347334) (lf 7527136373262611120182) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 134702523793446) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 101165808435226) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155659) (lf 3522875) (lf 6272631660065350516762) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1117009263874179083) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 9150449851752004452406) (lf 15503777987) (lf 15503777987)) (node (lf 59930162274341) (lf 1103492970520854566) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 79174032212100) (lf 3408231) (lf 999900283486847014) (lf 79174032212100)) (node (lf 7449600047) (lf 105557411708952) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301325) (lf 1035944469373550650) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 720660611901636616) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 123151744958475) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 918834384642424872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531274456545771540) (lf 8265123239698251857992) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2040055) (lf 8191020978444014092300) (lf 2040055) (lf 2040055))) (node (node (lf 2080595991) (lf 1008906378532012043) (lf 2080595991) (lf 2080595991)) (node (lf 106115288670369) (lf 864785690750566444) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832853205) (lf 1103464381204840456) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 828752501322055700) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3227975) (lf 855775199403425830) (lf 1335435)) (node (lf 1333091880732508168) (lf 1035951066443415563) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1646791) (lf 9371864823832450269238) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219110) (lf 134702926594110) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 42334217674757) (lf 3375481) (lf 7674728336952530599984) (lf 42334217674757)) (node (lf 11215908654132681342992) (lf 1116998268757737496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 7527172407557188288576) (lf 7449731143) (lf 7449731143)) (node (lf 1712305) (lf 6125057697579801018376) (lf 1712305) (lf 1712305))) (node (node (lf 7748434236364146507923) (lf 3892641803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 139646432919592) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023623) (lf 8265096220299510841420) (lf 2023623) (lf 2023623)) (node (lf 2089087) (lf 6125057699778824273932) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454609) (lf 123154362794042) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 7527172396562072010796) (lf 13624713411) (lf 13624713411)) (node (lf 15101321435) (lf 666609718919331852) (lf 15101321435) (lf 15101321435)) (node (lf 3522841) (lf 882806691967041556) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630814725) (lf 3211601) (lf 999906880153960516) (lf 4630814725)) (node (lf 59926403964941) (lf 100059182333976) (lf 59926403964941) (lf 59926403964941)) (node (lf 12175202411205714526218) (lf 9150611981338590085174) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16711999717) (lf 1103496271203270726) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187975) (lf 3359103) (lf 936859785516154954) (lf 1187975)) (node (lf 3959873587) (lf 1026937269984591896) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 8265096213702441074752) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 7674638242969750470664) (lf 2007219) (lf 2007219))) (node (node (lf 30238650343447) (lf 125353654517800) (lf 30238650343447) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 954875276826345512) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101239497) (lf 9372062994310682837068) (lf 15101239497) (lf 15101239497)) (node (lf 17249067233) (lf 7674638245168773726220) (lf 17249067233) (lf 17249067233))) (node (node (lf 11476983971) (lf 1035933476472012864) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 8265096202707324796972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818524) (lf 1103473178237517846) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227943) (lf 8781587009179482718228) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3277151) (lf 909828290805055524) (lf 581639)) (node (lf 103915460010125) (lf 981879282806915096) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 981894675969933370) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857051963562) (lf 720657313366704136) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288473613) (lf 100064886702104) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 1117019159478976536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728595) (lf 9150620994035402981440) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 8191246156226359771144) (lf 8523800631) (lf 8523800631))) (node (node (lf 6107389979) (lf 1008900880973791243) (lf 6107389979) (lf 6107389979)) (node (lf 175926223028272) (lf 1026943867054456872) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867162) (lf 8486511200076538052698) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326211) (lf 6125012668180596998164) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565667) (lf 981896878281670732) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 9372062976718496792620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821409) (lf 134706147623022) (lf 17248821409) (lf 17248821409)) (node (lf 3244337) (lf 882806692101259286) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 828753601236353050) (lf 548883)) (node (lf 127005875364007) (lf 1008926169741606923) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 8043681236124437119030) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134568224772871192612) (lf 134702523826218) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 109960827576454) (lf 3309933) (lf 7453376409769309945894) (lf 109960827576454)) (node (lf 16040468655) (lf 119852807700504) (lf 16040468655) (lf 16040468655)) (node (lf 990906280989769868) (lf 1026940568519524410) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17114718415) (lf 8191047997842755108872) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422740499) (lf 126452897726488) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 1026920777309929512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916741) (lf 9371927884122838220872) (lf 14295916741) (lf 14295916741)) (node (lf 1007675) (lf 7453160222693544607756) (lf 1007675) (lf 1007675))) (node (node (lf 6375596055) (lf 1035927976698888203) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 981879282807029804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832804045) (lf 1103473177297993736) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 828753600833699860) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3457353) (lf 101166882226224) (lf 1597603)) (node (lf 32438613270563) (lf 1144037459110920203) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912455598217) (lf 8486457137089800208438) (lf 114912455598217) (lf 114912455598217)) (node (lf 15504007335) (lf 134704134553680) (lf 15504007335) (lf 15504007335))) (node (node (lf 112711552868493) (lf 3473785) (lf 891817192172601406) (lf 112711552868493)) (node (lf 11879702701) (lf 981894675969933336) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 8412616123096857378880) (lf 14966989007) (lf 14966989007)) (node (lf 974931) (lf 7305649318299359805448) (lf 974931) (lf 974931))) (node (node (lf 5704458261) (lf 109960223064104) (lf 5704458261) (lf 5704458261)) (node (lf 35738356244535) (lf 981890277923356712) (lf 35738356244535) (lf 35738356244535)) (node (lf 14161600663) (lf 9371900864724097204300) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902398014) (lf 7453223273088327909388) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1008911880453079184) (lf 126450682773515) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14161600707) (lf 8412616112101741101100) (lf 14161600707) (lf 14161600707)) (node (lf 15101321375) (lf 101164466003980) (lf 15101321375) (lf 15101321375)) (node (lf 3293467) (lf 1071957876316946452) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 828753601907441700) (lf 13221568645)) (node (lf 59926403915789) (lf 112155286634520) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 9372062982216054931510) (lf 13893214411) (lf 13893214411)) (node (lf 1876169) (lf 1103503968455868496) (lf 1876169) (lf 1876169))) (node (node (lf 1302667) (lf 3506559) (lf 1302667) (lf 1302667)) (node (lf 3422855189) (lf 1008926169741606936) (lf 3422855189) (lf 3422855189)) (node (lf 12396644407632502259728) (lf 9371900858127027437632) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 909828288926007304) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856673923078) (lf 819749699509993516) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 140200686117047) (lf 1117004865827602472) (lf 140200686117047) (lf 140200686117047)) (node (lf 52232909905947) (lf 9150566961834990714964) (lf 52232909905947) (lf 52232909905947)) (node (lf 17249018049) (lf 909828289194442764) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235113123) (lf 918844284475113544) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 9371900847131911159852) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321437) (lf 1103490770423824406) (lf 15101321437) (lf 15101321437)) (node (lf 3408169) (lf 747685509140365334) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1630343) (lf 3408225) (lf 7674728330355460833316) (lf 1630343)) (node (lf 846771849111306380) (lf 1144008871808172056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114947140) (lf 1117002666804314170) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1639370194458083372) (lf 828743704423596040) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 5436219409) (lf 105562444922904) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 864785690750451752) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 8043699260418551283784) (lf 1745107) (lf 1745107)) (node (lf 16712130743) (lf 5682263784414951669772) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820755) (lf 1116987274916986924) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691421881) (lf 1117019159478976552) (lf 106115691421881) (lf 106115691421881)) (node (lf 1810525) (lf 9371972930014716657754) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 765699907515662356) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 1117004866834595916) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167501956) (lf 954863182198292534) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6913040483) (lf 134702523777060) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 1071957876451164182) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 936849887898239002) (lf 1138821)) (node (lf 1035927981531652230) (lf 1117012563415990362) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477224663142154248) (lf 9150485880549023481910) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 125909316706469) (lf 101166881923120) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 352267) (lf 3309935) (lf 936849888971980842) (lf 352267)) (node (lf 12819226791) (lf 136347495383064) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 1026943867054456890) (lf 5436465227) (lf 5436465227)) (node (lf 2105583) (lf 101165808287752) (lf 2105583) (lf 2105583))) (node (node (lf 10403094675) (lf 136348770959384) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 105557411708968) (lf 136352328261814) (lf 136352328261814)) (node (lf 14295802005) (lf 9371954905720602493000) (lf 14295802005) (lf 14295802005)) (node (lf 208915397443676) (lf 738678309214519308) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 12819112095) (lf 105557411708939) (lf 12819112095) (lf 12819112095)) (node (lf 9445602263833815416992) (lf 1144008871808286764) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 69825498701915) (lf 1103486371437723656) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7674593213570546450452) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 104465953980478) (lf 1409359877)) (node (lf 11745468587) (lf 1117019160485757030) (lf 11745468587) (lf 11745468587)) (node (lf 1712329) (lf 8412697182392592056374) (lf 1712329) (lf 1712329)) (node (lf 15503777959) (lf 1103490773108179006) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891648401546) (lf 3219847) (lf 909834889216999492) (lf 918828891648401546)) (node (lf 11879686289) (lf 1117002666804314136) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 7822338327135587500096) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 7231871349203642138632) (lf 1007667) (lf 1007667))) (node (node (lf 10000416900) (lf 116557292929064) (lf 10000416900) (lf 10000416900)) (node (lf 35738356211759) (lf 918844280247222312) (lf 35738356211759) (lf 35738356211759)) (node (lf 16577519767) (lf 9371927886321861476428) (lf 16577519767) (lf 16577519767)) (node (lf 140203773386943) (lf 7305658327697637818380) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2617548835) (lf 139646432919563) (lf 2617548835) (lf 2617548835)) (node (lf 8338874188302428700867) (lf 7822338316140471222316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114587355) (lf 1103472078591655956) (lf 17114587355) (lf 17114587355)) (node (lf 3490077) (lf 7674728321559367811092) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 7453250307880231714852) (lf 11074183301)) (node (lf 103915728511147) (lf 125351036780568) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 981890277923356730) (lf 14698537163) (lf 14698537163)) (node (lf 16040878283) (lf 6051162634893771505672) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433735) (lf 100064618266635) (lf 1433735) (lf 1433735)) (node (lf 20669825044) (lf 1144034160575987736) (lf 20669825044) (lf 20669825044)) (node (lf 123709085556937) (lf 9150566950839874437184) (lf 123709085556937) (lf 123709085556937)) (node (lf 2040053) (lf 7231979435594699227144) (lf 2040053) (lf 2040053))) (node (node (lf 819742003734659206) (lf 900814492534374444) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 1026937269984591912) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825608357357895706) (lf 9150593983432754987092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162371) (lf 7674737324360576057356) (lf 3162371) (lf 3162371))) (node (node (lf 6778298403) (lf 1026930675263766600) (lf 6778298403) (lf 6778298403)) (node (lf 125907840344261) (lf 9150566939844758159404) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321377) (lf 134701315784742) (lf 15101321377) (lf 15101321377)) (node (lf 3309867) (lf 891800697216483350) (lf 3309867) (lf 3309867)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 7231916401692590342182) (lf 22541666230281)) (node (lf 3288719399) (lf 918834384642424856) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 1008918473160097850) (lf 114912724082885) (lf 114912724082885)) (node (lf 13503584176538181550126) (lf 7674512142180183867400) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14026940557) (lf 112159246352408) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669479) (lf 981879282806915112) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794259) (lf 9150503904843137646664) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 6272559594774731063308) (lf 2023655) (lf 2023655))) (node (node (lf 981871590588432522) (lf 900819985864507399) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389089) (lf 7379517379178834346028) (lf 106115691389089) (lf 106115691389089)) (node (lf 761947) (lf 9150612004428334268512) (lf 761947) (lf 761947)) (node (lf 3227913) (lf 882793497827508244) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 981901273039798283) (lf 1368103) (lf 1368103)) (node (lf 12027628456416746422278) (lf 1116992771199549494) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 1103492970386636836) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 738678310154043418) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 101166076919844) (lf 1204359)) (node (lf 26940786663433) (lf 1144034161448697946) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512069) (lf 8265060179407863906358) (lf 13490512069) (lf 13490512069)) (node (lf 56631493189671) (lf 1103492971191943216) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1400971) (lf 3391859) (lf 936849889374634032) (lf 1400971)) (node (lf 35737416605737) (lf 954868679756480536) (lf 35737416605737) (lf 35737416605737)) (node (lf 5302214727) (lf 1117018059967332410) (lf 5302214727) (lf 5302214727)) (node (lf 17248936113) (lf 909815094786473992) (lf 17248936113) (lf 17248936113))) (node (node (lf 12013723795) (lf 94567328481320) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 119852807700520) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728663) (lf 9150620998433449492552) (lf 1728663) (lf 1728663)) (node (lf 2007261) (lf 855771899526365196) (lf 2007261) (lf 2007261))) (node (node (lf 14966579355) (lf 112159514787898) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 8043645201829859950636) (lf 5033746499) (lf 5033746499)) (node (lf 69825364451407) (lf 1103496267042521096) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 7231916391796985692180) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 114361558630480) (lf 2483134469)) (node (lf 1417261) (lf 1144050653854679160) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8412724203990356328502) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 1103492972534120516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 3441021) (lf 909835988728627270) (lf 385055)) (node (lf 450611) (lf 1117004865827602456) (lf 450611) (lf 450611)) (node (lf 1712209) (lf 8486421113790339317824) (lf 1712209) (lf 1712209)) (node (lf 13651140118577370775602) (lf 828755799051681800) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 116558232961156) (lf 123154362794024) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 1026930672914726952) (lf 69823350956063) (lf 69823350956063)) (node (lf 2040021) (lf 9150611993433217990732) (lf 2040021) (lf 2040021)) (node (lf 1153061708313116862) (lf 7453250294686092181516) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 11208532131) (lf 981890277923356683) (lf 11208532131) (lf 11208532131)) (node (lf 55530505183301) (lf 8486421102795223040044) (lf 55530505183301) (lf 55530505183301)) (node (lf 17114587295) (lf 1103489670777962516) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 8191246162823429537812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3440987) (lf 7674638258362913259556) (lf 1105927)) (node (lf 103915460059277) (lf 94561892663320) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 1116998268757737530) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973761226) (lf 7453115184498247565320) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695919) (lf 9060024344) (lf 1695919) (lf 1695919)) (node (lf 65425170161703) (lf 1144037459110920216) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206729) (lf 9150593972437638709312) (lf 15101206729) (lf 15101206729)) (node (lf 8523817079) (lf 7674728314962298044424) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 954857684640038919) (lf 1269787) (lf 1269787)) (node (lf 1144019871287591070) (lf 1026940568519524392) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 122610245066955) (lf 9150621005030519259220) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 828744804740546580) (lf 3252619) (lf 3252619))) (node (node (lf 6778331173) (lf 1144024264971190279) (lf 6778331173) (lf 6778331173)) (node (lf 117111747289221) (lf 9150593961442522431532) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101304993) (lf 134702926397502) (lf 15101304993) (lf 15101304993)) (node (lf 3457325) (lf 7305658333195195957270) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3457381) (lf 882806693175001126) (lf 79790579942186610048679940)) (node (lf 4228243499) (lf 1026920777309929496) (lf 4228243499) (lf 4228243499)) (node (lf 112713566560397) (lf 1144026463994478650) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958063) (lf 828744803935240200) (lf 1958063) (lf 1958063))) (node (node (lf 11879587985) (lf 119855827861528) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1144008871808172072) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 8412670170690432434248) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 7231790286609372577804) (lf 25233924214) (lf 25233924214))) (node (node (lf 156136825372684) (lf 954863182198259723) (lf 156136825372684) (lf 156136825372684)) (node (lf 141300197744801) (lf 8264961094718503436332) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241820749) (lf 9150621013826612281444) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 999887088139354132) (lf 3178765) (lf 3178765))) (node (node (lf 56628540153895) (lf 1026937272601968724) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736546106338197510) (lf 7822284278442500816950) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859779) (lf 101166210834470) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 855771900465889306) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p39148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490e030924188260fe2915d22b231148de91b80c2a47f22d442284caa47b018420983fca4771374070523981ee09c291bc78d0eee020a3c9c793018548d639485a4a46719140f852318eee2122917c789018548b611f82a483eb07d4103522ba2260aa2914c709062d227e45e889f0d7d482690487ca96030cd4580522780c2087401c807ea3671ddc3f3518d80c246cc43487cb040a0034001918ca36701843bd879d2365202644a8808a44b08fc15d519b8026030c8cd875a8faf21a43eb481f914a207a911c1c104d920b6406882ca34f469c061522180a6097490fc1c103d548763c580c2a4370ad413651a5837e469290cc16715a1485e3bb878284630c7c1185215851a0d7a909c0970461088e11188aea38b22f48e25211853e0db23e8c817103222cc382422391361f44111520f91961ffe45e87fe8fdb22a445e87ed23d94836426880d0f0d482e02b8136a41321a43c25191813603d41319190a40f47d440952058e120c72901c8690ec548061458210a3ff1c048fec717115222f445d51fb91361f428fcc2c123ef0b4c3fa8819116645728b1d1290b8d217645e885c9157204c381c8ad11561c0a8aac6df22c51ff68aa87fca3eb22b445551f38f22030a8f8d1c905a547be38184e90ae622a42838851917a21428f6c2c105a5203e1b3880f0ff947ae26d86a8a3d30b0416851e7833a0d8a8f2c2c706820c8a8c0c0f3230145de1609176a3c712f42e0476981e21da28f0c06b03420bc40ab51d5858247528efc0c323361f4a8eec04d2239476e03480fd0876023a8ecc3650551475e0dd862104191f1e45287c68eef22943bb51c780ca087c8e3414b80c6052a3afc0630ebd4756168914d0645474e46487fca3a304042f281b0a39f03741b151cd85a247268b387008f0347243c051cb8fa647268d782a4a38f00dc03f51c58fda0b428e1c8b70f01438e8c282a48ee31afc38b90e311391cbe3b8872ea3831dc48b451b7916e1f4a8d4c065236d469e3c488b50efd1f0e073824905491da604d91a68ecb20b406187690f251d663e187cb0eb21d943b9882b235146fe3c680c2a35346a404151bd81860fe43c691bb914a209a8dcc7cb10d220aa8dbc1bb040d46d61cf83fea36701fc0008148a1db013487651b18f0246be45b87e4a35b028425580e0a35746ac0614799914a1e628d5c78f220e05223afc0c30f1a1d7c3cc81508fd31d943f451a9800a0fe28c0c09b23011e5645a8794a34f0124058519580c646528c1c07f0186460c3b951a5852e01b417782108f5b22543d651a3852e0c2a8d0c8b50f851ea645b87a8904722d4411519f81861e343af882707ed467606187a9233722dc3c5519986f60d7a8cbc0c905754656086919381861e343af87990295464602980b0a31f04540ab479b8f3622543e4518d829201fc3ca88b50ee5462e3b287ca83eb1f2c06187650f2107b60f6801b03e905ce04e817282ef02740bb5189837608120bbc11d02ed461e151918581861f8c8c1c8b50f11460602880b0a2ff03240658362811b01a4046517d8a2e04f28bdc06d052e06fc10948c7803a00bc0f54771918e1dc445cc8b90e2d021e07c8086a1b302740bb435d8dbe43621adc35d01b60d6a8bcc0dd06bd451e2b991468ff71d14340873a8edf1dbc3fd51778646458e8b187fca29b45343fe51758392072c36a51738dbe45a48b8d163118d45be2be85c6a2db1b8437f516b82ce05f28b4c6df22a144ee89d87fca2cf22a48b2c8bd0fd91dae455876b10260d9a8b1c771114e1c0a8b0c29d06cd457e09482d28edb21cc3b6881506d1457636f8702a2b743f4018480f8ee2203a8acc1c100a607ba8abc6e70e5d45563b8880f06d11fde46487f6a2a7214445e886ea2a31c2c39747ef8fde0da43b58812a29f231c8a6c8c90fd5452e16990ff8e2e43fc3f75149857e0b4a8a3c4e90a0d228645086bea28b137435451438f6a214e4568852a2831bac39d47a58eda1e9289fc86110ea201289ec84f10b7232442d513b9192229a89cc0ff057544de2aa86bf10be22b445051358f6a44ce45687eea2630ae415880e0a25f0a4c11e44ed89d213b41e38013103622d43ab512d8b121154245512b8b8a44a645588ad10e1449e373833b05c5449600c802d07cd448e0e0825b04794486299852d024d447e03480fb010d4476034843d0119446e1948b8a8bd30eb42f45119822a04da88bc137005607c288ac2a522271f0c45a87e2a2231d24887c3290e49443606680dd0355442e03786f70815022603480f9011144264149107912a1e6a882c06f0966440e20586358c5a18d436a51018e2e21f487fc8ad117d43f60e181c50da943ee384854aa1f306540d450f78b1a123a87ac0f9032a06aa879c069010d43c607c843490cb22d443250ef8b1a124a0d9c0c701aa06ba0d6c1b3019206b2876c0690876022a875c0db035d43a603480fb011510d60348435011517a605084b308b517662f485e10e4917462ec85d10e49439e05083a721cd106e256806f08360e94205442f80d203f42178088a1cf11dc255845aa1cb1c5c1b388bb117a2042871c8c9117143860e3823ca1bf1c0430588a910f722f443d50dd8b1a1c9286dc5710aa94366380872d21af229c86ac8c9118d434e371870289eb13cc27a8030a1a31c3c163832f0641433e0e382910431) (ReplayFast.packedGroup 6 0x18f436a530f81fe014405981410b1e1b6c1c5530d81fe06a2985c0db03514c261328724a60f1bd439c530587620ebc36a5303905a0fda8efc09704fe0c7c8ef438b87160e143925301895a102a97fc89110be154a97ec7c704094bce07f92f2a5f7107c20552f980d6068407052f787021c9297ac6f30e8e16b439e52f3832a495a978c6a50e494bbe3478738a5db099405852eb83420a341ba82f106b14ba633d8662a56309f40dd809700ca46fc3e392b0a45f03fc1bd922ea5cf0a048df52e581be1392971c5db035d4b863a4873aa5bf068c1ac52dd8b1e1c92936c28d034649b296dc39b07ed4b6633e80e0a5af016c1f352d5a4860faa969c30305f61b52968c5f30cc94b3e30a86d4a59b0b0419052cba3d24534190443388660232964c02f03e14b1e0a592c5a20e1d82961c4ad09c94b063518724a57f099c39252bd805e0fa295dc8750f261dcc4168083257300141fb52b7a3e64ad644a8674a54f4a9c1ac52b3804207aa958c20505b20d62957c77701054ab625d92ab874a102a954c04d21e54a9e14d8738a54b081416c8312a5470e6c1fc52a1847e02c294fc37706254a763798738a4eb061c086814aa4e307ac0e28664a4df0e9420f83eaa39709d48e55269a202183a933c61907d5498e1b28358a49f04040d551cba39608ca926c717248b205c1b4524387560ea436a5235831621d2917c197035148ae3a386f30b5a1ce28f2c10109c9475e3e4910702a1475607b80b0860b0c14366830ca37346e41fc51c1821a05422cfc1910b3d469e04991a683eb01940fa472f8e161cba8bbc6e322ed13b627584eca20701bc88151b581de49a28abc49f24cd445e13b922a8eb3019c3ac5105875a4412118c0970461436e076924e9193026493148c5895248d2461c2832499230603391d6917f12848da48bd8e16470245dc057222d22de0349274916b01bc93848ad80de49ba452c499248522860499244913b1c3c8ea489b8e1e47921aec70b06b92266385915681070184041407f80c201fa040c0610101021603080848aaf1c342ab45538e1a154a102c065040902ae04980aa8467025c119416d812a05b21fdc06707f50fe603383f8888f026422343f780ce0fda1ffc06707fd0ff603383fc84130194104420d80ca0832103c065040d082e032820a82a3018c0a8414d80c605320a7c063029d05260318148888b026422244498132112211ac0970469112e04c844a8e571c2c39543218e1e0c822acc70d0ab115563868554912f1c3486d43278e1e0c9a192c70f06490c8e38783228e5b1c2c3964891915a22823d1c8ad0f4521f6456887c911722f444e483b917a20ea3edc8bd0fb51ece45e87b28ebb22943ae47c1914a1f0243ac8b5245d1d5e45a8756906322d44484819916a20c240bc819102d201e40c88068feb20643fa47e190321f823dcc8190f711e9e40c87a690e721d4439486190ea218242bc87510ad210643a88408f6f21d43db48899136222241fc89b107d20be44d882e90ff226c43f48859192222a0dec8c9037921ae4648884901b203444c4869901a21aa426c80d1099208640688208f7721a43dd489590d2225a433c89510cd1d9e45b87668eb722dc3ad481d916e20723dfc8b70f7d1c5e46287169147230c38b489d91761c5a447c8c10e2d223645f87168d7f228c35f488b913a1afa337c88b0cdd1eee447866e8ecf223433741bd8f7606f2009c76700251d8e3b180128ec31d84009475d8eba004a3adc75b00251d5e3ab8012a5370c7c0c4827f068d46260329188a40301b4900512f813e44ba891c09f2245116e050845a8173026c05c40b5813602d2108c06d042108660368218842b01b410a421380da084a10bc06d042d08f604f823ca1c3027c870440b80de102a0abc06b02ad023e034808e8167026c05940b1813602c205bc09b016d186e36c861a8a331b6c28c408b80d2022a0b8c09d02e105d604e8174a1d3013487450ed81fa43b2878c04f21e1433e03690cea31f01ac8c752998bfe00c23efc89b0fbd471e07591c6a52f0ca413452958d8619928d7c06b032a055a043c06b032a021a3e9d1af0fa54a4e10d82a4a523012407890f28b3f1d7c0a8859f0f3a202c1a4528f8332175c0d5528d84f20a9a945c51502814a262e0928789ee15aa942c67b25071d1439f480b90d2202a1cac71b0e460e3a1c6c3950e3a0e3241cc80d1071480e258848e8f97004c90187caa50302740cf926ca4ff01b40ca82f502ad49f60df829924f701b431982128f1f06fc0f840c381861e3c44a88670b41477e8ef8234885f013c217527980d201340455277895e1aa293ac64b011549ce3c780c2a4e310ac045526f820612b4070526d820649ae25780e0a34f469c055408782ae006404352698826132a413c0970ebd1e36061878d114a209c91e523f90461dca3c4c0c3247e1e22933c06101321d94920522b80c248aa932c05922f91e2e06188330f15498e1cf844aa31309f48c45261904a20ce45b8832a4bf027c14480e0a4bb01840618789116a1dcc041800303e9496e15b80e0a4b303fc0d55257870e06a292ac2ff06c5494e29d83e6a4a301b414580e0a49f1054264524d83120254086924b85ba1d7a924c6210f21491e22e84caa48b00d4055479181861e4443488970ced48ae10f922aa483125c030839f2481)) (q (ReplayFast.packedGroup 6 0x84448f894f2842034406780a1013e02740b38fcb201e07fc16e896b20260d8c3408662a8d306ac7fe546785a651963fa88b321a5135e248848f09ae0faa4b4c0a1013e19a49688968a8c744cc1694fff8b0615dc4f34fc98136005c04f802703e209ba78dcf1b1ffe0c7c7e454618136027c136545f8c16517643f87f0a4370ca490d545b857e04b4169479189461e42a2cc89523e5110e22084432335515e1a0835ca76b4ed438b4fc9813a3f247ff5455a85e0d8aa29c7090631514687f91e8a89f1b64392544d8dfe50aea1588a8928f07640f089469ff7028404d84db091d3dbe050809d0b5615a278dc09f1ff63c6c0bc8f6e9e37026c04f8f1a93db028404f866b13d95116050809d0b0e5112a25d31d13055126211840aa88f141c804c2d3200f1fd442c4f138136027c04e8f13200e090c804544589e215aaa21c017004e07aaa1fc09b013e09ba7e4d43f05ba3f22a20c7490e7950fe04e8ff8a87b4cd4137543b911e21fc3044ffb813e02747fd5439943e0d044c154378be21b52a1ac26f002e009c0f8521b8136027c90d49eda5a227b2a19c0a1013a13dc2db856ca8631c3c445542f8142027c974542d902250ae8b291e89fff026c04e8f1f9e3e3ffa7bac6e328553c7e7ba81791e3d50ae17286ff0edf1dbc459498b8142027c335898aa8530b048a548bd8b260d0445e54278b2e1552a12c0a1013a4a1aa11c0350102485c450498ba5a2262aa10c025019e055aa0fc8911199507619482b5072d4dde9bb888ca8374eb428254198e460e5aa0bc67b0d51505614881c70425504e1459408a8232d5c5a383bf1671093e8b2888b049e0b5aa07c8b923a60c82a06c1cd039e1b52a05c09704ea47caa04c1bf0425501e24f839f07fe4984225475780ca06dc3ab52fb874a4beaa02c0ff070e0aeaa01c4a3073e500631083fea7ff18841fe53fd8b124d5a9fdc099094221d29fcc283032246fa9fbc0e71ca9417e07580ed20bd4fd60ce8170a7e71b9439653f181fe4fbe0cb80e0a7db03fc0cc80e0a7d73eac20a8fa6a7d30a2412a93e7838208f29f2d03b213a42bc9f1c197051a0dec1ac53e1870e0ddc85153df88c2117c77f53dda7ba0c6a8fed1fd21a54f760cb854303614f6e25d8738a7b304040798f049f3309dc13d8f988c7314841d887390c72102a9ebc55108894f5602b813ca7a718fc10c53d1851a0d629e7c87311454f36076849723254f2e04f829301c14f16084810d1ddd4ef616c86cd278a065c1bb93bd035d4f263ad8774a78f20441b453c586ee065c16c80cb06b1464e0319192a787016c9e0c61903e14efe02d8030a77b0d641ad829b0b5a1d1c39c521385660ca4057826c8fa709d415187d324254eee13a81b9048208ca9dcc2490f0202aa9dbc4b3276d4db60ce829306b14d7e2bc936d0b894d3e29d854107cd435e899881294730d0486990d722a1289e2f7860a919f171c43988ce94071d3c39241418b161c9209dc141003204ea4c7ca03131e4d7a501c805269d263e4c78a390b0215f45018549144d4ede1d6840aa76b1ee40c043ef85aa1aec30743e587ca00741f753b38e961c929d8c05508fe0e9c1f353af857e1fd416853ad90ae228a9d5c1350a154ea609a850ca74f165c2b885c6a74b1aec30453a390a221ec30486b90a094e862788518864b0cd41924a3d8b121b7c2f984550aca28f432f539f8ce21caa9cec3dd0a314e6e41d886ea7331bec29c53978df60c2251ec6710b261caa4c7c98f147a1b7c38088a90ffe4d3a9cac3dd0c354e4e08b8170a723115498e538f900244cc8f6538d8d7a0b4a9c5c5930acd4e264298800a70f17cc32f53858b1211542b25383a2521bfa9c0c2bd05a54dfe2cb8556a6fb025404c934526f713a49bcc85f26ef214c28353758d7a0c9a9b9c29306bd4dc645486fea6df1d4c392536d90de21c442891f50a0e1abc37f498f8e8a263a9b4d36905a54dae2fb85f500614da635886fea6cf13c42b2535789ee159a9a7c095012e4d3a92dc2af24b54d162b99344935f1a1c070498fa6ae289c2d693671406160404a809302fe26bc3da873d23ea1bd4375898f21a628e24d7c32d26ce280c2c080950126025c0bf87b1135e474c1925367a6ae14ec51353658dfe4d8e9038368a6c304d40c05357a6ae1c543798095012e26bc33d873b065a0c94402935f8f6e4d229aed1d30f614d6e4308556a6af15f49ab53598e2e1aac37f5357812a025c4d793558e1e22e416091d3064d4d4e2db873ca6a319ec39d534f935e4d361608326a69715f49a4c095012605fa9a3c4af09c603829a2c4e90ab1479e14991e6a687019441591bb231646fc0048206a68302642518874a67f026c07980e0a67b00640f5533b8b1215aa99cc05501650d2618f8348a4d7040497143f987f248fc04151098332040493548bf80c622fc8848150a66f1e543bf53358db207c2999c5f90cbd4cc607384630082469a7acc03b08220fe491f80809eab3d643108f54a65f0124059532d823a46ba995c01f21b14ca62da84f70ac94c9e0cd811d02e14c96379873aa64703ec21ac04f08694c860c682dd02914c7e30c843107d14c7627b85850b4e159298dc19302e14c66074804108d202aa98bc77301054c561c39204a6274c3c8c0805104ca06b40a086db0bb14c4601c8082a533180494c463d8c72) (q (ReplayFast.packedGroup 6 0x5647f54edb81aa031c0d5493b80d23a8a48cc06b00d23a1416e8eda91bf3b4c7f681591f590c362a2946f0e0e1c2449d806d00d6008c00a853f120a246447888f90dca15e42e2886d21aa4544196830d11ca193446f890b07d607fc1e0907ea8df1924487546d90e615f42e2546ba2ca0b4aa34c2d328b344cc438493b8e1224eaa2ac255057527e609689f8a093401c8f6493b8a8a14fc037806d00d2008c00a80210c9a0fac0f8893b2182421476890b920d2104410e892e9277005401086eb0c9a07c432487430dae01a434c86a722821ce428d85b712760d3c82489b128963aac10d8ec0936301b40348eb520ea0884827493b8d4e031c00a802103e2035400f82cd0daa17b40d59455126e24ec4a48921124a13a437489b0a8ab01b4a29944b2049514e0348e96a093035406381b12091512e10f821d20b1511e00883fea88b087c46f5049804600541f5806f00da24bc49b894312920f0482490290c42410aa20c06f00d23b34a1ec21f213950e600a802103e150ce390943ca84b10f404754218ef220a420983f7000a02029d2c27703e91d663ac8206a55f06dc938c285040d495626491c1a55e212251ac049146910ce0278432a26f12ec20550bd8bf2199a833c637281140663a292eea027037406681b0a0170a5c92a4fff88fe3fee1d3845a9fe71bd439d4fcb84f6039c8df4837888e19cc44a88369edf15440b64f65830e47027a9c063031e47ca78dc0f301613c4e27c83b50da92b1e13e820c948706340a8444d8b1211349944a3581e2022a50fca1f0f99288e11987d9143f20343394a15a8b219ca506c3e300ae186a504d3630e0927fe0968135158d27e609a88f893e701b4109802701c1279e454887b0c1126c62bb870d058e059c89b49ad8d021bc439c498b89de25d637d86d4923f19a448f48558eaa443a284c04b01190fbe1e083ef0a121ae435e860f28ba0b4a1f7c85510b221fc3fa83ee92bb1abc358944692ab1bd41a79440925313dc2b293b70a71247e1df860891cf065c9e545038d72140c30748dd88aa124246cc5f3046e198245bc66d0152223c41f84748f2344cc43e93a505a5135e2b885970aa5110e19d8368845f015405c422da17a3b5420890c483fb3ad483f8411210105ae90d80a482d3164c2e440a78afa47fa052d453014a25544ba942101a2031404d8017004e084449480a703fa07fc4d888b70c8a26b40f781db1d563cac0728fdb013a402c0509067136223644ba80d1019e024416e906106c6061c39386810f2241aa053c9550142026c00b809f004e41cc79990830486091483a904f0d4e07bc30c848d210a41fc22f899e814b02942a180a511ce135ca29896f13d6028404d809f013a27cc05492d1014e279c50d40a7946627cc06880cf013600a400b94450b0a3dbc50483ed06c6290c1e183411ea5029626b895d28a6247c4c589f3288a286c4b788dd0142026c0488017013e009c04e92d1146607cc0f0900b1e56419c82a816902d6029c052822d045e110a4f3c1671e29262ea228a1b12de028404d8017013e009c2c792d10cc628cc24786a103e6059c0f08f1293130cb43fdc6f10ff5260e34c86629303092479e497b83b618424aec53f123f247c473942101a2033c0628025002e06ac09c94551e35253e4a78f1108be3c324a7c46108c63fca48fc0d1004e0842473c4d71326247c47389830e9e514c06880cf018a5094a19872306c606ac1c84947a79e171a473c0cf018a009400b809d02ce14fc4c088e7035604e40978f64923f514c48f8167128e253a48fc0a12895135ea2980a1123e257426b898913ce512c4c0858113161c3c0b387170f7227ac4bd89ed815205fa4f5c58d1ff5279ea22898302ce251e050809b002e027c04e90111e2a0914938900a89af5084a29891f12ba1b8c26b9445128e28442c589e70cda3fec4f649e7a88a162c4b48ffb1ffd25a638791fe928f034404d809f004e02742bb8167058e1c3c8088f151f96091c38b880706460b74108900e89af247c4ae870f0142027c26b89fb0b024b44511866b117b1c5c3fa896889af247ca2989470142026c04f809d13ce4b4426b89ff13ca19ac05485831e2a059c4fc8f6f0ad222f450649e7923e514c4a3858109ae0b1c371870f0142026c04f809d0cc6199433886cf0bda15ac4f3866d01523c5433d88b902ce50e450f90d50e59135e050809f25a2026c014801709ad251e48f895d13d616342c2856f058e1b8c38794530142026c00b809f004e4b4433285ed03de279c05489471e55279e4f689e50ee213a44f349eb8ade0b1c371870f0142027c4fd89eb0b12284427492d10cca288c2f6866b0ee127aea2989eb015227ec050809b0052005c04f92d114460fb41e18f4a8d7f1afc4b5c8570a0925a60f091e892bb514c4ae8969130251144c181670b86033c062809d28d125a6a29891f12ba15f438789690cd647f24b4c0a1013e4b442e180d3019e02744ff9445285e28542e08a3502ce165c80c495d923e514c4ae49658ce21cb24b1c88b11521c124aec57d12ba215c280870f0136009400b8135027e141c35786ff1df6093c454495d8e1e22c445190d31315247e4a7891f12c6160416386e30e1e028404f86ff1152222c4b4895d12ca227c2f6866492cb028404e84e709d24cec4b2491fa8a60344013944512ca) (ReplayFast.packedGroup 6 0x5336a6285171ee6532e2f28edaa9931a9c7ce54c580de01a4a628517298f39bc7d484131f555316a628fc51f555316a628069082651bc73754c580de530ea378fa8a9831b4c3668538800303ac10f827710ea464c3b9800100fd52fe72394bd882a38f2a5dc1bb03e952e633581e1296f0b5c8d4d45d0c21414613e91a89e6f52d4075806f00da414479b80390492228490b807ea96b0a7410f9478a96716341f354b1818e005405954af84ee06dc12491a701560fd43c18ea98f8e081a72cc21b2749395e06b8069004208fc11e8ea91cae090472c54ada3924522754c24304923aa2a36c023002a1b6c36c83ea9dd33ba42318e60a6bf47248f65209a07e104c81d5045a086104c82250cda19a17948234fc58a2e51ba7dfc53b28dd3ee632283ea9f37087483445cba93e172a30fc8a922ca45222e5cfb90c3e01bc0348e730b963e6a7dcc61f00de3efc2eb8f789eff08fc1b2832a9cf301bc7bc461f8c3e10442e5840d1cf23dfc6df88369f3f087c49f4f7f8822104c7bf8fb69f37241403e893e9eff3dfc8018f8a9eff01b47cb821d127d39e630f84131cf23f142f28f7e9cf3174c2eb8f7c8c3f01a473c80690c3e175c7334f9980d201b4735828504ee39ec34d8e6c926b20a48dd9107237e001c0a5461f80d23b6c73345cb8b8624d44c690b50b9621c48fa87a302ba0516382891282231a9439283810639043e13b805f243a47cc9d2875b2316188c30f810f022208144428145114e1bfc4894f918ac243627c0c0d5018e06ac8224935a93e24d27b8c32926dd3d762f786089d7b459416b4935931a42d449a806d00de3e4c7de86a71f42087c7ae4935931a10342088dbf106e3edc75e89351ee250e47c54f7180da3e5c10e90b51ebb51b44a6493580da3e5c85a83dd0c323e2c10e894d126a1c142bd912a9d7b10342088dbf106e3edc0368f97216a499c7c5821d26bd36fe01180150db61b641f58dbe906f036406384e50d323af40368f911f72188414284a708ba3d7441b8fb49ebb01b47c886a71f3e087c0758fb9050a117406b802108f211ec9608eff1ee208f47cd8243235248244504ebd88ba1a9c23b848509064b047ae8edb1d793dc606a80c7047e0ca40d78f7101d6087c13b82a50fca470c4508ef09ebb0354063806d00d6017c00f8f8d1eba3e5477a80eb1f32127c01a8f81047e0ca48d38171035e061c7fc4f8181ae008411e86629d7b3e047bd849f1d7951b6382946d116152ae86094a9882242e2933c023002a499a4d8d44b13614d7e4a6935f126d4a86037806d21021a9ca205249a5420a92801c6192871098e30c826303dd3c8e80181791e45263674784151232103485a806f24923b6c4c69042a4934924747891901aa031c0d58fd780de01ac7eb81591ef1529e2c4932aa94b235443a539d89de163c9ce54a38dbe1caaa4bc5f90c85242e38a856f0af215c447c88ff09de14641ee890b0c1217b42f7890f0cf2522e22a865ea49342d44898eeb8e0a22c4770c87322dd3a9637b86549d1f01bc48c806901aa031c0d58e9c8ecb1d941ff4e8586ee06c24c6c5170a95246626384c50986104c77087530d2e1d147428e8f12320354063806d00d206c4749491989ee24642b08ea49233035c06a806f00d601a477585390c421bec37b836112322632752c54d01aa031c03481b11d4a3a7c1cf940324c21112771c33522d13af61428621106f0e7c41b4e8f898e130c2098ee10ea61d1434b80d5018e01ac03481b11d1e3af41428e7d1d1e01a474380d701aa01a404a810d030e230c3af82d906c23a6275ec0691d493a3e03680691d253a1606c80d500da01ac034805f0b823af47428eeb050a18849958e8f012a061c50a4ee1881e104c26184c701b20354034801f29163b2c770949d29461704a4b872700d201ac740806d1d6e017c04a818711863b5c39b8ee3050a4922a51c01f002a13c42c394a1826e1462a4fc01f002a04daa4ec40d21f5526e1cf8444a92f4364745548b881a42d4a45854aa32b061c8ca532b81aa4caaa49c0d701aa0dbc1b0548b8a26145ca4584132926525aa4cd1c51151525e85a831ca92b077c8f447ed8fda1c12a49c6db0e4a03540638069003e00541c18329016205c4a48ce67291f39540bc8e86a917103c20986db01aa031c034801f002a3b2c28b85131cde522c3a98725065202c40b88e5b02f23a22a46c0d5018e06c4a29548b80d2035406381b11d2d236e03480930132236c72d847f1d9d52264699192a90f0a1413b8ed50d363b02a3dd4811d9951ce3f791eca33715e42e343f98022000c1fc50b58e1214fca3790b492f719ac4bd50b58a8a42d41868023002a466ca3d8e70a33751cc47850b5a33651cc186854500de008c00a88f10826105432683eb2169466e2a2919b026a27428cdd47300d2008c00a88f90c9a0fac8cd890aa90b04f40d59452a90701a47654e7180de39c420984151f6539c603780691ce6103c738519b87823b2a0a2c147028a466aa40c413082a42d2a3fc77310460fdaa3ec1310a19248616e89208407489c3b9820310e951ee32683ea9eb30e6c7ac49c583be2712a3cc06f00da01a475c9051044241e283dc22120f551dea2e82d0a8eb46cc152430d861a51ce29f8edb0e1251bca29c06b28a651c67b981591fa5475e8eb820ca8df007c00a813c9fdb)))) (q (q (ReplayFast.packedGroup 6 0x1ac73d8e9d0bc642047f4815906d6520486085e50d324a8435390c5213a09ec07591c70ef61fa41548365035d0dae039806b00de178c7f48e7b02b201b48408e9d006e103400a80211f424304076836b0ee6489c9e0906486d7178c73d807300d601bc7f481590212103401b8e9d1f424304076836b0bae430c0c7849b0fa20cb43ca814905b24f94037806d2102017c10f827729490dae73d85e300de103403980371d3a01ac7f481591f424304076806d2102017c1b590c3031e126c46b909d1f0209dc8e394a50ee5235e2f18e7b00e601ac0378fe902b2042420680371d3a3e8486080ed06d6430c0c7849b0fa20354063837b035d1f46035806f1fd201b4840805f060a42bc14182dd11ae46aa1b5c5e300de103473d8073006e3a740358fe902b23e84860806d2102164c85a898d14523e7c1b5832d05ba0c144c2436b80de4274857837b13821f441b54f9f9cf601cc035806f0bc63fa40ac840d006e3a747d090c10b2626340368f9f21013e86035806f1fd2036406a80c700be179479b84e50d323d3423b92a10d4e431404980e5217e01fc84e827b09461dcc3bd88750fd2063c15490c306ca49aa7ccd25309c93cde0638015090a02ca2f1c073025a178a47bc0d5018e00540d481ab0162177c42a45e39cf601cc74e931500de3e6480185e30e1200dc0358fa101da01fc3b9879511ee51147f1810926424f8485181b31f46175c16c90ab031e052247bc06f20061c2498a803700da01ac7ef9079021201ac037806d1fbe03b4469805f0bc601fc3b987951f62423413c818d10ea130424b88f71e6e11fc8474fb180d601bc0368fdf06ee3e8c0d982d90bae05240c790929f470ddc18b4fa19cf63a7403794cb262a01b4848944521513e6674e80d5018e06ac73d806f1d3a532ca5f80d5018e177c7cbc5e71f2753443924f898bca06aa74ece7b00e601bc81d8f8920663a74a58806f1bc63e2c2438489208610548254e9d80de035400f8e9c9f1301cc03780d5003e3a740398e7b00de04a47eb806d2056471c3bd87e904ee087c07580c7002a49227c0c06f00da51048404f638a260f9a7b0c589091d3b9e19a91729dcb529c9604ed9890e4b022f1d4b500de51e410e905a8bbb17742f14ec3802a4aca74ec1711e4539ee034806f1d9a39ec74e4eb9818e005412e80b09d37025c0dd875a9d071c9c1b04e7b80da01bc0348eb900d63a0c06a80c7003e4a3c0d481ab1dce0e1c1bb85e51d863b6477280ef0936230c73d4e8d81aa007c0b84e7b82e23a32739c023002a162ca5945cb8d9e1462039c5cb00e601a476d8e729cef152c73ac58f09de146272bce9b1d42103c74e48378126017c13b80e71cae461a039c5cb00e601a441b85e51ce7527c7334837a93e20da738c09304ee039c3c945e38bc61c9241bc0691ce239da2e5c5cb106e39d42f2806f1ce539d62e5806f1db639cea4f8f78906f20dc20a85cb00de527c7de4e638dee14e26dfc249015520de03780730b96527c7d945cb881a01cc20884130b9620dc26d8fbf1f6d20dea4f8dbf106e3eda6e0c5a110d21e7a2e5c413082201cc20685cb1b7e3edc41b85e51eed172e209841100e610342e58fbf1f01172e06c80c71f7e1392039c015081a008c03994c30e120f9c28785cb0b2601bc03585390df60c62039c01f002a45f47b08e6300d201cc26d8e7680e7530c38485cb1ce63d847318e7b031e163422e84a5081a51b40368f631cea3e24242847f1f2e37047d18fc301320e7c0394f899e0a17947784e75881a51b4252845d0b1a39ec0c78f6309b639d47d14f639f160e243538f05006a03947c44e7b80d63d8c2f28f5a9cc73d842e58e73094a530c206946d077201b40358e630e1220dc7b18f971b82063c73d8f05091211fc7e1839f1f163e8c04c807384ee087c075805f000246fc03991bb021e0ffc00682010ebd3e2e06b80c707120aec35293089cf71034a3683b9106e117401a80e51cea3e8c73d8f8907130e2497b4f8980da3e5c06b80c700be0aec34d823f1f8e0a148d34e7b8a2643ea73ac0e5006a01b47cb805f002a008410f8277295e469c7c5823f0c3207ba731c069094a01ac73b8e631f1211dc242818f1cea394c034806d1cd6017c34c86a71cf639b4a0191bb1f953d862e58e73094a530c20684131ec20f747c985c321f53e4e0348f891f3201ac731818f08ba0354063805f29a603bc73392571cd93e2604980991ca611fc73a4f619ce6104c2068023002a0fac0348e671cf314ec76d4e73a986172c0378e791f8a3ef473985c3298939ce03780691ce63e84384806b1ec2063c24d80ed00da3e4c206805f004600547dd94cf237e1e4c3e3884d1f120fa422e84cc9f1318647c4821d036e08147bc82d905ba0c5c1bb8fb0a9a71e4c42684cc9f77153403780691ce63e840358f61031e126c076805f1f76030aa68c38303513f060db82049f77031c0378015012602647808fbb08fe02ca7d0c06d00de3e4c13b82851f421a6c7e054cf81b201bc04980991e023ffc7dd54cd80de01ac36786c90a7139e6a668fc50bca39e2a66cfc500de531676d8f78a98701bca6694c5298553263fa82d6a98b01a4a628fc51cdd5316a6294cd28dd5316a62840d00460054a6683e7090a11742e5806d00d6017c7af8f8f1df6063c01a80e524ce3e1c10e94af2991) (q (ReplayFast.packedGroup 6 0x4fdc49d854b09ca11741ee85d50f7924ee034806d1d2609dc049805f0b8617742e9893b031e1294738875f10d20b6416e85a31d321c9ca4949b18262280239ac9f900e50c36454857309d21cd2088d1710e55043e0db8e58816b0dac209840d28da01cc0d9812900d204444d88edb1caa1c241868f8b0a963a5407780b508ba11fc9ce8e9f01320e7c08787bda8723a42087c36b082601a40368e9301de06cc3848d8b093201cc0848043036e086c3ab810f108a063c74784cc816b01a40368e9304ee031c011801507d202d43018619047e3a4402181b7043607943de87c123421f9c10282a305b20d9418b49b182220dac20681b31ce626c42f3946d01aa031c7c949b1804600549a780690826395423f8e9f073e1174206946d1ce612640348f8b1d2a03bc2e184cd045b2634423411180e60dac0d9822d0a2603a401e8413081a51b403680691362270422e83dd1db63a4c384811128723a54748827704364ee23c0c7811b7d270620689b1004601cc1b581b3045a144c01e8109002a0fa429f86030126104c206946d00da01a476d8e930c3204447488e95036e09dc10d824903ca1ef48d0875707e6081a4d8c07306d606cc29d822c8bab06dc13b821b1b7e52bc3c1814725f908b6074803d0146104c25f840d28da01b4034805f004600541f3845d136211f4a4e926713823a4c748822d0e3a17549788ea31d2a063c10d94ae845b11f42f585a70459270606a80c70bce534486e49b1881a008c00a83e7097e43dc87d4985a79e173248cc6c50d8214e247bc1eb0c35236e3a28738906f0b649b647d18cee0dd474145e3881a104420985e3006e0424037806d208a40b441b8f2520061f448104837906e400c810483780da40b401b805f036e52c423f8f8b209a40d404c839f2792471a3e8c1b7043a024c07292270ee61e548d0875702960fcc05f82068e6b214428245e3a8da3902131c57d0b9908b69958069291d08063a2872483e71b2c369830e836701cc09481b328a601a41b5806b03e639fc20994cb1fd907ce03981b302b207cc0348073025206cca29836b2906103ca658ed083e706cc039812928a6035406381a904020d9403481b300e60564206812928a6364ca658ed103e63aac1b5849900da3ad473985d71da623dc0c78e5b07163b0410d8836840306cc03981291db6514a0f9c1b300e604a4206926703e614eca4641f3881a1864933851300d206cc03981591b2604a4a298edb002a008442a81f283670dac039806b00d2005401082011cfe04240d98ed1081e1264765822d031e1cd476085e3007a010c72d82631d55178e46d87d100d20804206807300d639fc08481b31da20dac24c840f1d9608b40c785e30f2e26c40368eb500be39e49338eab036e1d6c1cf8ecf08fe396c07494872325236e0348201081a01cc0358e7f021206cc768836b0932103c765822d031e1cd476089b11b2603540638023002a0f9c289838b03511f46100806906d606cc768840f1d96024c46d8e5b08ba52c239ac06900d639fc0368eb504ee03bca44422d93620804034836b03663b440368eb500de01ac76985d7123242d4514822d130a0c141969173145a1cdc39a8ed5061618843688643144908b685a8a2900d23b4c0358e7f00da3ad403782dd045a3b222f1c9b1040201a41b581b31da201cc0358e7f021201b475a806f26423b2446b8ed30bae246485a8a29045b45cc51687370e6a3b543109497144906ce10085e303661e7c416836b00d23b2c1cd806d1d6a01bc34c822d094e50020d9c40d01b2031c4d885e509ca01a410089b10bca031c0368eb500d639fc039810926423b246c980d50366396c3e8847925820dcc0d741b3890e06ca4d8c06904023a5a0d9c5e525820dcc0d947d186d601a41008ecf093e026422e85e31d960e6c0358e7f00da3ad46c9805f014626342488723290e1a9c7728ec11d12039c0c3921c8bc701a403582011cfe0dac2f1845d08ee3b3c24f839f131a1e5c3e881871d1a3a224c6c833088d1f46100806900e601ac4858e7e8bc7103406c80c7004600547cc4201840203ac072836b082610442f1909f21363cdc7a145e38d4e0804072836b08261034063806f002a52ac7178f51061a1a949768724861b008c00a84891ec508061b5841300de01b4100830d29564214913900320d10c36039820106d61044036830d20fe471c353909a861b01cc01b820100fe1a9c80189b084031f44100830d00e60dac20980d5003e2634a5885e2931b035400f847f0bc73d440bc8171202d0c36039836b082601ac7f5810900da42143ba8773006e103402f8023002a431c04c839f0eae3a6c834909724ce186428983e91d72123a100c7d1061a1dcc418836b00da01ac1008fdd0d321a9c7f785e31fc1080620687730f2a01cc01b836b01b2031c08485e509ca11dc0a5814d017a03040c382011d1a4052100c45d0ee62064411877500da017c1cf844507fe1d6c2a682012656403a186c30d06d6104c81f490b8212052a186c073025201ac206836b0826104406c80c7138213944828fd3131a164c1868145115222c443d8873121617124e0c06b0ba63f4c4c6c0730ee61e54084904111af063c0a547d186d61044036907f082642e43b9883100de01a434c86a7045a426c2f1c4a70c4209ec339436b80e60354063806f00da) (ReplayFast.packedGroup 6 0x34b2a50c583196d527619d924ca927220444187f510ae524c16a5499853a09a2a4bc4f727314a8619d92a0a9271af4285548f826a25749f5548983a60b42a43c15f26ad520e25584b70d5151e60ef8a26a8db028c13854678fe61fd442b87170d6a142aa31c6f50e7951169c6850aa8831c247b95439826a4bda9d6d3ad0a194bde4ae92f6a8434404305541d857e5262a00cf9726ba4d2a9ffd35d1f2d4fe637b86d4a7ef1a9413853f184ae1aa29f5d1df0dfd4f9615e92b2a7c31abc8a85383a706171a9eec6f30da94f4e1948a02a79f045c09b50318e8640c24edc00113b526e600089b8a7930cec85443d58b1e0f54a5053c182ce4d329dcc19d06bd4ed6016801d02794ece15f82d4a75704c416953938dae1d34392537f863a37ba9bec6e706761cb29bdc6ad0dfd4d3e92d86a8a65f1d2439c532b8dee190a98fc13523f14c568a692cca6131c3ca145307866a457489d92cca5fb1bc4321514fa29e1cb20bbc19b02ed4bde37f88a920574594428902aa5e31af428352ed83a60ee430d52e190e61732959d4990e094a863f79148a4e347d4382526b91162234454913326d1499e42b850aa4af4dec8da52558e123a5a929d3eb1cdd492689982d6a48b457409a91ef83be477e75e88a8a36b13a426b518789f61b528bed3ab0d7a41728bbc6cf02a6049a8b8c15322d713ec093515781de1e228a0c59722e522ae455836c90db216c436485fa266217a894c6d72765445e09791eea1ef00740f84a038dae280a870d1290e0943369a6914d23d1431640792cca1870cd464f50bfa48a216230fc61f21a542ae15f813528cd42a69b190d2a1470f8484bc1e90c35424e7d28faf0e523eb2848d4631001423e0c980e0a11b0ad45005079826a4e3a82ec13505a540b6364902ca0b70cd444e504d826a0b5a823c1352087143480382d6a06b00044e8503381b605c2818c6eb0e7940b62f88928835f064c0d7502ba71a141a814c1352769408638586df23fd40560769254916f160c45b46398a4e18e251cc6e71471402e02d931ea00706248ef4fef8e1e45da7f6c0ed28413f2e0498fca9fd303bc1544fe380ca4fe245fc18f117d0d2613f83489fbf12748da4fd981da455a7ebc0eb222d36fe01f8dbe9edf062c7b748dd8b1223724c5c6db13153f5625393fe9fa30a349f84fcf8ae24dfa118c27f04613f36251844a9f8f127c46448c583222312460c281118139ce02d8e72888b125c222493b833e24ea7c8c19f1f211ef607a87bc9f8b1d4ca0e4fbf8342402a7dec29927a53eee19d88989f7303dc0594fb38ae64df2450c0e511413b963a48ee491a718bc4694fb18526448a7d1c74513593e863a191409f3f0a448704f998c420fe27cbc095012e4d327c9c4bd1d8b0a540704eb19d8a3ac410f905c9d8b086c10e8ec49f1744d41694f818e161c3450e4f638e1e223a79bc1e104a53c2e0df82109dcb0d3c7f94edb83b619ac5134ecf8516085a763c02b003207c275dc6f325c13ae60df82149d471b4c1854ea186ee4f723acc0f7016d0fe61fc87589d3f12f40d187370b812b1e0dd8ac69d3b16dc9ab4e9b8e8e1cf274cc13519fd3a3e1e183c1166d3a0e6af83c31a8539ee0db8283040939e6078932e9ce70954738c619038207ba72cc4f10acd39560cf93929b1715dc8b54a2d8bfa00c2088c6df022128063a986a8888b0e7422f844493cf18c489b49c181f250924d8c35f260e0d6249dc4b50ac21702487c5ff08a6197a47fc01d026d234e36486c30d9e45d43e0c28b04251ef612c878180aa02c2311c39b09324c643c185e3a3760fda2eac1ab10aa06a21b5c0fb284906ce37085ef13ce1c020a2c62124e101ce289872480031754000836b00d601a476d8073082239f2039c5d51db601ac034800106d601cc73e8edb00d6104c7ec803700d6103406c80c700da1394a65845d028a3cdc7e78f0b0d4e400c0728fd11f9a088412482770f01051603594cb1fa902d63c187c103c900061b5806f016a178c20884130002051482285d7219a063c311414583660dac2f184130e1201cc0ac81448003532c03980b5036604a420680d9018e00042728e7521f51cd62c78518800301cc2f1815911a60dac20880b50ba60002311c5c300e6178c0ac836b0822042425288d70a761e7c2a188f910d2244c2d0830d0e090006036805f208e40a40c784a50d4e000481845e3816a06cc039840d0baa43ec09480d5018e01a400f801509de14642c7858703564364059948e8bab14ec39a40b5881a008c00a85e31f7214ec039836b036602d431185d50e120512311c5e303661c2405a840d00e6188c0ac88ff0a7605163de9129028923fe01180151f71188e0d990032996178c38480b5077201bc036806908323aec759882f115e3b6c2eb86f7299a190c34d87051d8e086c4a645e38bc623fc76d853b016a0ee40398159083220bc457806d0366532c0348ebb0e120dac4d886230dfe04c450248ff881a06cca3685e30e1202d406a80c71226243c37086ff116221cc3de8e731f2d178e0d98709016a0ee41b58073081a008c00a85d51226243c37086ff115222bc4588851105e21cc20c87bd1ce614ec9a785e311f211dc98e88ff120b15cc27485048f7b098c48245d58e121034a36810901b2031c036806900be05647498ea11e6e1a9c72a8e95007a))) (q (ReplayFast.packedGroup 6 0x190ab28c09b01421242b27c09d014215aab26c1530615578ead495e2ac970bcc36a56498da64e5ab23c3350fdd5916274850aac870cd4538564183460d7ab1fc4ab09c958f61098304ac77064c86c55fbabf633aab1cd07d043a3b22b00c5f72c0158deab485c0ac6b17cc30d55638df6558ab19c671229f0cd48a791e8ac6319fcb0886a8ac5f169c9ab51c98dc24722a38d4711d2d58b6160961cac570f74249562983ba47a2b13c70d0e1e3252b12c3d309e61462b11c6790cc1588611592cca30f1bdc8c3542d866a50b24c0d09513024152b02c0a12c09587e19d833516e5587619a8322ac3715e42e65619818a034415d5617863a0c1ab0ad5a912eb13dc4ba5613a51215a2b06c0df2c195846144828f0cc1583e144823caad30324ab44229853e08a28cbc0db232d583606682baac17066c08e8156ac13032c06f84e50d51581e0ce90d8a67b00ac99e5605874e00c2b01c3a72906116ab00c01b005e52baaffcb5503fe355292bc2b504e10ece1d9845a913f15c492b47ef8fde0b422a7c7ff113e153c19155fd852e084aafdcca5065e313aafcc33506d150b6a169550ab8b17cc9c3866503825782600cc010b2e300a186d5c5061948269048e96abef0004a25892eabeb19b45a855f38c422dbaaf8cb4316d213145a755d18df256a436a55b5ab6a5742af7c33517d557b601b8080abb32c54593832f16692c06aec8b01160556eeaf09386a89756ec755944b209d57ae0ec91e8abd3333419a8c88abcf032c064835eabcb146c29190fcabc71bec8c355e18cca19fc11e55dd989a47faad4c2c92bb9035e03680d72b515736295851f0da956eeae695baabbf12c427255dd859600c2aedc4af09c9576619d8341162d575e000892eabab0a6410955d38af6573aae8cc5f0682301aae7c4c50b995736110821b1d69572e37d84fb05961b52ae3c72d2b8e1caaae4c5930221571e9be833517e6165c5f855c5996a330c1de8cceab870b0495955c1a3d2322a674c6fb0da60c1a186cceb19d2333c66c830d22d956fe19a8320ab7b0cbc54c55bba0ea512c76055b980b204f2adbcc5506822ffaadac33b066a2fdaad9c155273156c608c811b0da956be1658306876f13e41db55ada3d20cd498a542ba8564572893c1ff224d400e0dd9002ab572da40ff8d7aab5301ac06a835f0609569e2d781550a71543e0f0950eab4b46a4168553583c254d2ad1cad50aea2afaad0c0cb01920d82acfc1e117c9567619d8366ab3716b47d15561aac222e2accc753072554ce3a99131072d28b6a99860a8bf71bdc36a85fb1459565e1e78518ab2b1af42aa557d8cd60784446887d90fa44cc16b82d102521aecabe8518ab2710fc2a95591857e1b9c4484251853a0942ac7c59715a9563607784caab171d1439e55898e8a1ceaac3c5bd0e7156163a28ff2ab07401c2855581aac21faa9d5c2bf2755537e0f094deaa37077ca8d48cf919e4542abfc6af112d4bc6446914b10a64bc2abec3b90c1d49260f0924904a555ee2bc857119f555e61e08904aaef435c169557585ae55ce8b287a0aae307fc313539ba73611baab7c1d9167d55b607c808ea0130afc804556b82625382ab4c0dd09c9559e14a8ebaaacb13e49ee556389f21b52ab0c85b0aa940260989009228d557e2aa955d8b261cf2aadc5931f454bb62f692ecaab344ac37f555789d2225a1f3c01b005e0f9aaaac6af283550de36c9436a6b34d643fa82d10d6e1ac48ff542789d2509a617c6e30dc230baaa9c2bf0dc60b8aaa8c29f06cd553e6b484e91aad553600088f0989b1b7c37186e118994f3604c93ccaa970cb439e535991664d62aa4c6d904014e369c68554a2bf139c35e915eaa8f0764168515fa2be1462aa2c1d32399492692487dcaa870764a5f5541911654fe408836caa7b54bc0c1553b825a0b5aa9cc24905ad53263a194c8aa6f49ac35586b723e154d6a6b915caa671ac4a3b5531a3be1c12a97c7b50f7244cc38b86b705a554b62be817c91ef19ac47b552b81523e2aa94c1e103be2be2a93c12d254123de0f088f6aa4b07840ef8afcaa4715f42bb8d68aa4301f40ae551f898a1712a8ed51d197615d4668551d8ae215ec65c551b83c22bda7c5c2bf025a3e2c0c05519874e545e02c83e8aa2b1b7c3708d44aa2707645b35511825a2a92a87d45f05ad54362c1857d1a7554262be9508aa1715f42c18cbaaa13160c69c55078afa160c69e55058b0e13c4a81c05b00ae1462a80cd53178e3b6c5aa54e383c2538aa7fc5770afa35223b5c76b0e0153f633894fb853a1aa2a7cd12b22b953de335888a92d725ac4404aef83c2077c57754f58422190aa79c1310a0d53c61e08504a9df21f440954ed80b60faaa75c6e123fd53a609892f6a9cf078433594b4a9cb1604a1c54e383b22d5aa70d0090a19537e0ef8afea403006c900486b90d6229aa6ec7f110fe289aa6dc32d22c153662be8d54a9af22a48b282d10d76437aa6ac12d158950de37d9436a9a703fc98582baa9a30784a0ed41d21a5533e3858716a99b136460b54cb89b617aaa64c6eb0e71531637491fea98712fc33886a8a97f0afc16854b5a9921c5aa59c6490ca63462a58c1e105ad0ed6017801d07694ebe054847291ef4ebc38b43b5876a0e9c47b54af8c36193c1f354ab8b0215f42c18d26a94f014c05954a58b06) (q (ReplayFast.packedGroup 6 0x15f42bb8cd0ae87027c05092d0a12f0f8c84b574184de03d4059573f8bee079c9ca573d8b6e4a72b9dc2c502560b4ab9cc57d11155cde19a96752bf15cd62c99384ae671b6cb98c13514f137266e48dcf1b9a03b47ac5433804e027c00b809b286602928e2d1c50d761832b97c66914595cb607680eb1c410536084814c9b9337443538dc8841306dc10e8208ae570cd458e572988fe4ce2964c05b25920faab93c21f1bad544ea94951317b55c9635d82d0a9c7538c36c86db2e4a2bd2a71c6d90db6538ab92c1df17915c8e09a8acaa47f48fcb4353a38cd64e8ab90c1a327955c7e411881aae3b11fc1f6571b890a4ce2b8cc18d12155c5e2f7943aae2b03b4a9f571383825a42b88c1351a055c3e2de9018ae1b04d46ab570b826a357a7f4c0ef1fd15c2637c830eae0f14e429e9136ae0b17e4330570383be50aab80c58f140555c63749570adff064c92c54998bf21a2433050d1865e43441b3822b29315bf62c0914aa5970b0496556fb82521fb2b7cd33b2def39542b253a383c228b29b8d3a326e15bd636a864322ea5bd295ec01b25795bd614b82f904212af63228ad914aa192456e8abd2de7077c5164abd8c8a2b64484893f0cd619a45348abd0bf21a24b6d955d0e8a3e8c3fd844f03464f2c92d9144ade303e40d555e3abc600c2b2dc4bd2cb55bbe37985bf0e791dbe1a086e3147e1dbc8ae56ed897a12d499956c389ee0eca51fc1ff147d0b0e16182d29cfb061c73e42a3ad86088415155358dbe19aca9a56eb89e25abab74c6db0b0e1c92b73d4c924da3e82b72c59729455b8e391826cadc32e4c0ef8aecadbf0d041638320ac4717e4b1156d7adae3c7288ac24901ce4452b6ec1170236159ab6dc67926653e662538f98adb303940414a218dd207fc510557f8b2e435442d957f0e5540062c0888a9e4340040bc8f20adaf05e47fe56d583be07645c040b5807e092405a8dbead8700e4b6156d380720202b68d33d026d5b3e10b821305ee45d2ad8d5b1026d08ee346823b0cc15b36a06823cad9712d47fd56c9838e49ea1d5c3ab07d15b1ea06912e854746cc15156c58c5e1b52b61c22100fd5b061418874ad7f00d404056bb80325aeab5ec2c7064546160cf8170a29b45341914f57893a129c7ab4fe984f646147f447d3837209043e956bb805a0fa23c3c8210f0d5ae60e3829104215adeb4782170242036c0ab56b580964462b59c00b002207d2b58c4a9093a1712b50c06300ca0b9a962c2e72d42018c96256af88aa4ceab56c299042d5aae2c38e9ca9af520c8f24a2da9ae1ab451654d7a9ae1c02b54c58125ed51d6075947501055a9e8f48b8aad4b125c26556a38afa251ab50c2e305ce06340a5541fa83e4542b4fc6f30e7216dcb4ec4b508b55a6ea41867d0cbd5a6633e8660ad2f19c4846569585260d8ab49c5832041566619482b52b315a4602d9604a333065c8cc523780c248dab47d17504295a3631b92faad17063c4855689813e0a440705687893e0e7c1fb41cf847a073c32f4f91823a3e421bfc37f06e61c92b42c18f02a15a0e21c80fd0ba6576ab40c0f7095611ec059801d08b559fe2f98660aceb59d4408555d8cf6198272cc5871cb128de196955c92fb03ac04149218af24bda472c8e50dda1bec37b86f313b628dc29e897c91cb239400f80150dfa248447689b90df614f418b813d2919248637d86dd0dfe22cc40b86fd11ca0354063806d00d601a41b481b106da0c5c74b90251fa6087c490567da87223e2b3dc32f262d59e62bd888aacd3129c0db9668acef10fc32f56758ffe4c5ab39c135229159be15f89aea62f0b041914a3f858e0b8a4abc15f1135239647289570dda14f44ed495791ca1bdc00089570a7a27624abc6fb11ca000436e853d12f20afc51f89571cea458e09491f092af239437980010a7a278449f86c101b2031c27289cd0af63d6c4ab83290ea6423439286710b0e04442cb89d29eb719b48104a3f80021bcc29e89e10e161bec4bc893f0d8228fc4e6857b23fa2734011801507d2031c3368957065202cc30c9256947f0ee400083dd0b1e275c0d9866b1ee2255a4c8d16322d9239637986f70df61bb44728a3712fb264451f8a0501aa031c037806d00d6007c00a8913027a04c40d591490fd63d6c7bc8f6d21aa188416e93f291cb24fc37d931712fa15e4a7488e4a62f1b7437f88a922ca27e48a44a298b021432512c70f058222124ead1650e1e0b04442888b0ade457a4d3ceb50c423b323abc0390eae4c5a49fc93f134e28a4000865313a92886163832f05c5269e00089d50c9e2884b378a250dc21c044549165292a269ab38c67b270d59be000864b13a959b62e5861aacd718fcaea47cb836e1f2c73d4fed89323fb27f4c27b1fd10d260c48348a9ff1604a7f4dbf81ce36fab17c5852c5d589e385962684070194101459f80c6167a8d5c063235524d60318934acd318848dc8144aa7f105401d8080a32b02548ca5539aa72093e388824d049e54faa9cc88b111a2044899953906d90ab615982ad01c1599e2ba888caccb012c04546958de21a5439d5663826a47b26c5cd8b2cc344d48f6565f858226be09691f08d0b1a144d745b18b624062b2ec57709d204bc8a1c5072286362ab2dc28f27d959661a9835101c155deabb95f8acaf165c44c5655809e0232b29c6611f3e) (ReplayFast.packedGroup 6 0x9d413b827b1dee3bd4b648f08aec7103c77f804f081a0232b99c21b036e09dc07784bd096e3c1c7818ef10132126403396d32d0e20ac8dd918b237e08140c7818b05b23bb49968eee854b3be411080ef04f6505415282411ded5cae07c93d91ca65b4c11080392e0d5c761ba8efa81130064044570781da020ab6bc0ef099d5b4e209840f1ca643c477f529384824a4a449d37f1dea06fc07788932376225425380672c861874a0a94091dee0a5ca058efd031a3bb410a96a585ea3beab21c413094e0ff2b0fc275012e4eec12087d9236e20343f2921d2f0a0cfc1535201a402022a511c281144554fe32d8f091e0e12a414482bb04aa54fc7798ef5036e0a1433988930f8e083416c83131df557eeb5c955185de3beaa9fd4150c920c7477d54bb812e52eaa5ed36d1ddd50d610d821f1de6394ca11d37f21da3c129bfd32123ba394a990c0ef050a087c979c4131f3146e623b8efe9f2309dc03281f521c606d40dd823f225e3bda7abceed0a663c1a1afc35f1dfa06240c68eef1f223bb21afc1851b4a1cdc1bf835e91833bec21dcef1235e0474777818b03123c1c77e83771d4256842d681ac88574bcc7784087aed610349918eff085610ec7808f570c420e6c8dc88c105b2021c77852778c420e6c25383fea44f4e3c98b51c1883e279a86bd55121ae551a80cc74501c21a1493b9018978719ac5e150f99aba4bdc6c04bc38cd22f0a71dc4ef2e0d21ae8b6886b1c75430eb958b5a9f87430c6714ce5989233941978ca09f6f3edc602834118b53ede19d833517e93d66293851d0da92e967ac8b75170e0d045d24f59ac3e2e141978b968a6314b429891749ca33934ade8aa89c9b590c5424e4bab6a57ea722d0d3189138fe601834118b138ee2f786289c2704d46664e0d826a2b326e5c5370da9371ead493969b7304b409a8a649b5b1d14b774939adae3dca432d3df1f6d20c64188fc308c63c12418c46908be3c0a3c7c0ed2382102205fc2b5017e5e3415a886513823772260c6d90f1d082600e840a8293025cbb140bf92720ad46d6814901da02fc4188039041202043ba91c3047e508c98c845d09820ad4432c6d70639130636c86db1b8e38aa104c2b7056a1b5c18e86db2f0e04ec6dc81591bba06546e541498dae0ad418e8148817f1b5c15a86a7017e0c7471740bf8dae103441880bf0db60ad40768415082636b410484c1063a383471695b91b7214a40ac8dca89831b5c36c8655244e130431b831d1c59130636b831d1bf908262098415081a1b6436d823f0ee61dd443291c31142117426284c108c20f9471f8e3d096617a403785210412153472181850b41383636b8e0c9ba7588c32a4dad8dae0c746d648319062374a706c31d1c5520c612a88309ba70ad46e7c6d726fd08b611684ca9b93015436c86db074e5c726e3c43107c924e612c88318d861efe34d86608813117cb5242098db21c8415b925b24be026ca1a40bf817e079636d813a82931a9c71740bf803e009401586c10d8e1b5c36282b7055e0ad418e8db9029207940938dcb017e03840ce83091c4e0844b9982dd1bf902fe36386c503ca049c0a49795056a1b5c18e86d91d8e37bc3538e2f01da041c016801900561b6c15780be83cb1b5c15a831d1bba065415a82b703510526bca82b50dae0c746dc82b702b2372c87c8ddc817f07941f584950db21b5c14e869b0caa1efc05f87732da6489ca9f84131c0618dc71e40bf8dae1b6432a861d092a1e5441882091272102430e86c30d8253d416c8149017e063c0c6867722e6371c20994bc9b8f1b6436b8d1b03be2d0a49cc61d1c8a38347ac86371c9508268d08795043a4c8410492af20a20b6471d936d1c251efe30e8dd31b9a3724a9f86370ee6371c8d0821d255d0796bca8039092a041c016801900561b6436d82af053a08fc206842701021dcc3ba877d0f2a468442684cb08ba0fb434d864b042607946e98dcf1b8e18846e441e583ca380c46b845f1c1612d470341e58f7e00e403086db043a06dc0f28e4d1c7a0f0c1dd89390eb5393646b81451c8a394422f84b51c9936e636b831d1b715e6609a8a50af2f077c5b45795856a0adc00c90f32f195e4e90684caaf235054a09826eaf1f0c749cb578d8dae0c746c9578b8bca152abc4c3a707d55e1e0d4831d1bb95e161408674af07464c49a9781801e0fda2f0c5e123c9590eb218a72a6f313a49bc8552aeff0cd419d8bf2aefb170406780e0aef7048c0b8577981fa5992af7c33b2bdd5dde6198c8b065e333abbac66d04a55dce385870f18e12e9e3348ba6aee357940f5576f81f65db6027808aaed703ec04756cb88fa156cb655769803600bc1f5576782ce416a9fcc4ef27f15bf609a96fc93cb16042c1857d13ca27ac4fd5765825a54dab28c58f07ba5942b09c6e5273d033e06980cf01420274b09576384fe46aabb0d13f0ab142f6050809f217911d60548474aaef15f49264ff7858255da78bcf171fee05e47b5575f825a3daa78cc1791e313c8e7918f78aebb034406780a506b15d6e29f83eaaeb3028404f8664aeaf145c1f55755a3a64c5a8efc1df23be45729f8c71d0cf64fc4aae5753805e00b416645cb8b1e0f742e59394aea315f42c08c82ae9f00b427e933b230a1592ba6c57d198d5d2e38a96f2ae9315dc2c08c80ae8f15dc2be8c8cae8b))))) (q (q (q (ReplayFast.packedGroup 6 0x3bea181c73306060d8a224d4351df64bac77c441f883e10eebe48f050a625eac729441f841a3bf420f8efb05e210ea20fc4950c823bd4032811d1dde02548cc91f30f26225441c85371e12107c2598448883f04747778095233212543208ef500ca1e4c41c85371e063c2424a8095233201943c9883923e622549c3841f0aa23c1c25c84499e021884339441f892a00b400c844b08920e7c1ce845d1e023bfc20f83e88a6f125425d84bd096e3c047838f0305bf1544464420d841a0b7c16d811d1dde190477a811f024223140328da50a6a1b5432c8dca85bf083416d811d1dde02548cc81890c823bd4032811f024223143c9883905be1eb40838da51e0e400c78185511ede0c7c77b86590daa112c1cf85371e01400e77780650cb6372e8018ef6918b36944628f07094a12847808f031b4f195c6e548c59b4a14cc78088c5093e3c0a462c6570a6a1b5216fc20d05b6047477781890c823bd403280950242047c8cc802d24e60b7c78388c5093214cc78048c5841a04747778189012a46643208ef500ca0b6c9398025003e053c24a867781c218f69ec8ef087471cc436a42df9b4a126c2528f010c7a5e7c89b42db803e00940a780e32f9203842588f04841b047477786411dea007c012814f1e12083407197c901c23c1425684af09563c047838f030aa2500c33b88c4841b3c2408e8eef0312190477a8065012a46646d3927b224247cc8df918b237614a4780862124ee3f541ff8eff081a00441d183a103ea083416f82db2caa3bec4428e53114e01f437f870915cd49ee37b8121023e36942fc86d4a243047c08e84a9094e3c1c8908f008c835a9493d463b8c76190436a53c59b4a1bdcb62527b805608428ccd19904e600ac108919924f63c2414393c4aec7104cbb18e52a4f74664139802b24f5466677a82771df2053c012827323320a0c77e801f01c209f477b82851e1200ac6d2912f0cb20accae58358a3333bd413b8ef905063bf413997cf23323bc2be7c2850d1e3c22be1c7330cb21b52bd8c7390d92197abc0c19108760bc477e523d893a129c2518f051e023c0c05088ac92fb127414391be88573bf40c6842b1dd91e3610f897c85030a040c88efd1de25c740a7930c8503104cbe484a700ce0a0404b927310ea1e4c8838773105a48f43c686211dea504c7678ef305b200e404197b11dda5e04b42478d812e0a0425380672f921e3291ec0672f921e4c416923caf830a041194935926a0fda1a4d18b158d053eb35814f2f823c14be18f0101ba105477f92fb0c620d24784414faf823c140a7849b1e0e5f0cbe6c5211e01053e0a78ef0aaa30074045414faf823c14be49551029e3bd40c289c10326065c7298eef1dfa0254141925d043e0d24bc28ef8af9303b4b3555518c3a5f0c78097c11e0a053c77a8065030a0374aa897c908164edc1d28f0301324f7c3c45551829e3bd41419550af974bec77f57c9af86109c78057c580763bfabe1d7c52f855f1e20792daaf8b3bc4be08f050932053c77a89c10326065c7298eef1dfa03b446157c1af8259aaaa8d5511df95f061a497bf8d323c22bd5c0eb2f395e1e075966b9de227047295551832e3bc20a7c531029d4f16aa88efc829f053c78483491ca5053ebe081bf038e3bdc0a78ef10326065c7778efd063e1a6c8d5cef71de63be4135824115d9053e0a78eed0192036c8d58e5321e6006cb528210a357053c77680db06923c2477d97ab05ea3c2a0a7c0db23560b642988e53029e0d2403e8f091de25eac0c98199037e50249e28f072cd618747809685094a5efa8d5c0c901b6084400d81bf21e6394c1a497ab1e1114c64e08ef0829f061406d8e53029e50241099415042e3bccbd58ef705b20884bc38f09012e0a0477c8eed0d4e3c14778853101da064c9e291aa829f053cbe1ceed032a3bc20a7c6331e1218dc78084a71ca6053c06d8211037e3bcc77d97c30c920c52be1ce531df6088477c95fb870e3bc20a7cf011e1218740c282d9029e1e7c41683fd07fe01ec005800f23560a1c14095fb1df95f0606d927aaf573bcc11097aaaf7f1e7c41683fc8cef219c41443499de25e9c0ca8193032e3bb47778efd06923bd433b88c2af7b14a478043499de2018c1a4867781d603b4bcd8ef88693065c77e828703323c1c39484a903263bbc04a818501b649cc3c98809101a19dc30e8217282a0b641a48ef6af77002c77b83ff0c3a5052bdcd6b9012e3bdabdbc2d904215ed60769236af675e8477c55fbabf63bda91ec61d24795ec61459413042e5e1c77957af892e0e7422357ad8d323c12bd5c69b1df14a4e784849d01de187413985291dda018c0c691d71dea0a4477b940b112a19dc39497a4a3af063403182dd000e46fc3af87c7001a0832003c0070012475a889c0ef04e60a5c1498ef51dee4dfca1a8ef320a2444c94957a9812e06ec08793a51de6087c93c8e528f3709cc145828d1dea3bf40dd82dd041a1e6c7b257a7894e12a478097a58a423c1abd1ceed05fe3bf2bd0c0ff1de1072e0e481cb1b4a3d62298cda50932126c78085311e0d498e0ab8eec854709d4120926305454cb60c7818b1dda3bbc9968ef0af3f108c782579d8d4e3be2bcdc6a71e095e5620985d31e095e360b88eee84ff025c13f91beaf0f087477d82f51de94efe92193beaf0b1a6c78456c984e6) (q (ReplayFast.packedGroup 6 0x188420f8ef9010e3bb48cc814f23ae169216dc41f1df2021c776818f2332041c0a7828f05b610ec3af82dd1de2169677e837b2619107e00c841f223a394a27dc621286a083220fd787010e3bb40c7844b1e02466410f820d0c423c2420f843b812e026477b865b1e05107e0438eed2332063c77d81070ebe0b6416e8ef1253e3bf2106d3432d660ffa090c12108763c2400f8025029e0a3c16d841f08763c240438eed030e02542258f0100c6466424a84b709621e4c7818f05105a0e7cbb183f682433be40438eed041a3bd427d8efb05ba3bf416c8121029e0d6429bc3771de113ee77c812108963c0400f8025029e13ec77c97870c8113ee24a84990ced0486bc3843b1e12083477a80871dda061c2258f012332041c0a7829b052a3bf477b82dd063e0484320816d094a12642a68f071e0a1a442e991e28877083477a80871dda061c04a844b1e02466431084a7087614dc77c97870b4a13ec72982dd10163bf229bc43b08963c041068ef50c42021c77682890f363bda21dc44b1e02083477a8621010e3bb40a7843b0a6e5e1c1188ef905ba3bf44338efa8a6f112c78084a7041a3bd431080871dda061c04a8063233247cc3c9918b105a1eac77c94350a6d1eae0438eed041a3bd427d8efb05ba3bf42258f01094e061c8cc809500c647cc44a843b0c42053c3e844fb88961eac780443b88963c04253820d1dea18840438eed030e02548cc810705b21d7c118c44b1e02021c7768107003e00940a780e32f92038478284af09563c1c45f8f02841b00ac21d820d2f0e1f0477c420d82be10ec106802b04621902106c44b1e02021c01584a71e120a641068218887710ec317863309f6112c7808f090f57129c320c0871dda02540c3810723321d7a27dc2d92d721982225c7af1ca6190430e84fb05b2021c7769199005a007c0128da50f8a3bd416e8efd1df61eac05d818f030e051c7838ef11dde12e41bb8123024a4db47e88ef71df206ec10f820723421dcc22580848f57021c77684fb0f8a3bd477d82dd1dfa1ebc72987ab0c82187416c9199029e202c41c8ef910cf0dd41ac4839a3325e1c3d586410c3a1ebc729821f29763bdc0438eed09f60b7477e82d91f2220e404a8365297920e6bc38f910552002475487e690170a341498ef91dee5e1c10f94ba8f8b18dc32047af8c82100c00c808c8f5713ec16c80871dda00ac0a797a71df63bc47848fbd1dea0b7477e829b06ee0d62399c0871dda007c012814f24da040c77e925105ba3bd2320c02d0c82109c205464189f60b640438eed0056037c06682191dea0b7477e8efb1d423bc227dc0871dda466408384fb092a12e425984ad1e0e3c0c782818f01325f243af44fb89f618d6782814f1de24f647c444fbaf4a5f2401684270816187427d80871dda46640838da5031e126c3af8095000e3bbc77a81230c7514ce29980828a6b087c3c685338006081220fd7a101c10fd68cc810700561d7c118c2d904290836165916a82431ebc40587d70f561f1c0dd82dd0462081414f929a810f46640838da5023a047c0908eef012a083420f80871e120a3c14d829505323be477e8ef71dea5e1c18f806507ea3c042998f071b4e3c0c7b784a1233911260d88ef087eb08340438f0905323bd414a8ef70376466400c80cb051e3be431a8065023a3bbc14d8efd063e5e1c08f841f012a0484083802b1b4a46ac1fa816d0f5e1eb43eb92730462129411f8f0703de14d496743f58032083406580871e120a6477a828f1df218d414a8ef7089206ec8cc820721e6394c0329787083e047477780950a9a19043ba921d093e12641fa8f031e0a1e3487397c48c8308340438f090536047414a8eef1dfa3bdc18f82990e6518d610f90f31ca5112610680871e120a6477a811d1dde0a6c77e82951dee0c7c0dd91990c821f12043c41f041a047477780950242047c8cc8da508923be41458839010e219c31a8f0090cf3bd403284a7243a0516be4979a810f20e43e2820d08923be41458ef500ca0474777828d1dfa0a2477b831f0376107c04a9199224248744338f010c4205140438e5300ee2a52433c20d08923be41458ef500ca107c08e8eef012a466441c9121243a5f2478280df005a512241cc11d1dde08342248ef9051a3bf41448ef7063e0a2c399cef503764664320d1b7046911262248ef51df6047c090802b05ea4f1410a4449841a032c00c8449043e50d472988b51e011126bc385251e0e12a4224966a8b4b5e1c310810f28463bca224c41f00ca04747778095233246fc8dd91f32316112478086210a6f511c0a24449883e047477780952332083406f8121023e00b46d28449089710348814449a4ba48dc30e803b2f95107e08e83039dde062c16fc5251e0d0836bde820d1e120b7c012801f029e107c07086411dea466477880e313824f64b698f991ca508360a7820d1dfa0c0c0a983628607009400f814f083e0384071820d1dfa190477a8065023a3bbc04a8121023e46646d287270e661cdc36a8f070316195c78184a10aa249cc43385a485bf107c090811f005a369416f8f01084e440a16fc20d1dfa190477a82df08923c2216fc11d023e048420f8025003e053c0708da50c823bd446280e3041a3bf40328eef012a466418186d508961cdc783818b0f2620e416f86571e05112e0a7836305e2) (ReplayFast.packedGroup 6 0x18413f81f51dee06ec77d8ef907fe0304215828d06ea1a6c15d8f09047e288a140c1f51dee09f42988e531df65e7478297c91df2041c1ff8061092a12e425d8f071e1209fcbc0818f1dd909fe04b8a1483eb14c472981f51df608747798ef92bf60a220fad79d1e0a5f2477c810700de0ffc0a78efb0502497c13f8495097212cc25d8ef31e0e3c0c78481b701324abc142918b0a6607d2140cefb2f3a3c14be48ef9020e01bc1ff85311ca601840a78ef7012e09f482887c72316112c14080e1092a12e48f98f070a675e047a98eec85030284140894a88973bdc04b97c90a62394c030828f051a3c2477e842b12f90a0631686310ccd09febce8f051df2041c03785311ca6053c92f8e7309663bfc7818261807610543c741078d4e112c78083ff0a62394c0a78f052f92104c24c82611e0649048dd8849020e3bdc04f92511dea1a6c2658f0927be0a143178e73043a3bca083cf0107fe14c47298f0504c23c0c920882b23160a040838ef504fa2b1c13f8fd908930b644608eec820f08ac130844b029e041a140c22b04c23c0c7808f050896053c1408ef5020f234c083866685030ffc2988e53248220948db81bb04fa3f6434d8efb1e1210acbe0828d244909fe24c85311ca65f240308efb06ea3bf421582dd04fe1f1c56342618896053c05092511dea3c1478085311ca61a6c78482850c5e08747798261056a3b0c89842618a62394c34d8f091e0a0a14317821d1de61a946d2828905021c94130967f03d90a062988e53050a18bc10e8ef305123bdc1408f07029e173c224428985125152225cf0107fe14c4729849508961c8c29985a50d361a9c7848f050c823bd4bc8864b0c8a19dc78184b51e0e0a04a9f8ef68cef14c472984132f9249048dd88490812132c77f845d0a260f92320c23f092a14c472982850c5e087477982551dee06ec511462f8a62394cbe492f28b4b0ad4299d60d2bf63bea225cda50a66112cb064533847e0ffc24a8da50d363c24352872504ae098477b8ef30372288a225c3891df5107e209970687ff0ffc0a7930d1de10ffe1ff8ef50c3a1a6c35382b11e123c1414286211e02109cbe4814f247a14c47298061083e4edc25c8f031e0e0264b8e8efd0e52064495b443ba47e020a20fc06f01c200a420543ffaf361874a0a8ef7029e1a6c784828b13e60d7c78085311ca6234c1408f07096a19921afc28b01090d268ba82128603126420792a283973c0477a81cb1de65ccc78493212cd5072e13b80672f9212549bf8f09096e12f47818f0701320e7cbb1919f004a053c0c78ef11dda27047299687105620b48c5877d039614ca0e3cf09096e3c0c25e8f072ec60e7c04c80672f9212540e38ef704ea467c9968231831e0644bd141cb85b2055a0a2c423276e4c041d8865e82434fd47774107853218cc4f94087874a4702042c6370396084a012cda508963c040908eef0246049401284a7094a127c24c8f091e0e3c0c78286570daa1cc42e9893a804b007c012814f028a3c1c08383491e1212f4070863d1de20ffc08383491e1210ec0a28f0704620c0477a844b1e02021c77680632332007c01289c12cb65b4c7298ef925760d7c415882d23161df429a814701090d7e2258f012da60d2478481451e0e0ffc4e08e53010e3bb48cc8063020e08c421d92bb097a0484777802d2d0e0fdc781839b0ac2116c77f847d06bd0ffe1a48f0906023bd40a28f07003e009477889c12cb6394c10f8ef886933bc408381451e0e007c0908eef06923be49408f0506023bd48cc844b1e021884b698fd510560fd644a86728693112c78083011dea05147838107003e009477889c12212394c9908f04820f0c0477a844b1e02021c776919907ea041c1ff8f090c42475c77e828d05263be477b94352226414478287cd105a500c93b8f0321ce3bfa083c0df06023bd40a28f0708963c040438eed020e02ecbe497871e0a3be4399828f051205447848ef70f3a18841a443ff86023bd40438eed2332041c14d82951dfa3bdc0c682dd104d0fd61808ef5028a3c1c0908eef010e3bb48cc81070ac23c0c04c83f507fe3c2414d8efd031a492a1ffc1211dde051478385611e0615341808ef508963c04310940687eb037c0a28f07010e3bb408380bb2f925e1c7828ef90e6605443cb883307e90c0618081211dde049409193c487eb0484777844b1e0215342b08fc71e050c06180828b1df25e1c0438eed052e3bf40c682911dee025c1fa430182423bbc092802d0032007c012802b1b4a0844109862f2ba10b6e2e184c88463007c012814f01c65f2407084af1e09051601581451dea0b6c14b97b7028a3bd416d8297010e3bb40c7844b1e020484777812502464664083802b1b4a5a143cf882d04621d7c04b809900163bdc78183ff0c3a086432e83010da908c6015823085b7051477a802b05b6107cbc38ef9051608c6118861d0425107e77e841f08963c0408380871dda0b6cb42879f105a1e640a28ef5031e0484777812300c64664015875f04fe002c77b83ff052218749cb8218883f112c7808107010e3bb416d96850f3e20b43cc81451dea063c0319199083e1d7c13f97ba883f048477781251b4a5e1c77c828b2d9e187411842db828a3bd416c80870896164c0908eef024a00ac7318214828b3bc420f8ef9028a112c78082db1e12))) (q (ReplayFast.packedGroup 6 0x6c60028eed031a00a407180cb0a62394c0308875237e1dcc8dd8635020e06c477c8eff03960884779906728123c0430e830083630014776818d0a62394c030802901c621d43b980cd018e03140128da5097e041c77c81051df60bac17b81b11de6071eb95968d1e0106c60df93be820f5e840144085805200147768efd01c600940a788c32f19001601497a12f7a3be40838ef504ee14c4729821f000a1dcc41191a1010a06c413f820700220fea0d8c0050ee6208c0428ef9020e3bd413b85311ca600a410f91a1004a3c14082849907ee004410282d9235d02160028773020e3bd42988e5308263c1413f8525010a3c1a002c025029e055c77c81071dea0b6416f82770a62394c10f8029094a3bc49ec96d3083e14d400293030f99041e012814f2d4a055a042c4a5104600a42988e5307fa104c31e402980520214780820b010a5ef2014c1c71e0a06c40428f0100de041c0148ef504ee14c4729821f2f0e00940a782351dee07bc77f803b082a072c91b8773013200248d08f03040a12cc16c93cb05123bf20f7c2351dee027c0e38f0503620214780806f020e00a477a82770a62394cbc38061029e0e940f791bf01323c0c25993cb01c23bf414a9293010a3c0404c8f0309664bea0f7c2351dee027c0e38f05010a3c040378107029e07bc140840b2796038477e829525250a062988e5300c2041cbc380291dea09dc0428f0109663c0c10f84b91e0e4fec3f182a906ca08d477b814f05023bf4147872726e50a3e08380291dea09dcbc385311ca601840d880851e0212cc78180990f26203425d86751e110a0608380291dea09dcbc385311ca601840d880851e0212cc78180990f2621a410f84b91e0e4fec3f184bb1e120aa41b287290b463bc42e19012846b071c78281b1010a3c0408380291dea09dc2988e53043e5e1c030814f012e06eca5d940b237e18743eb88950eee072c77f83a503de44dc2058f0901be3fa411a867506ca0cd49588efc83df14c4729810700523bd410f81c71e0a1ddc0e58eff010a107478041cb80761054b8341c78d32021478084ad00de14c4729810700523bd410f9787029e071c14093cb1dee0a3c30e841b1dfe00ec0e588350eee1f1c03f81472311072e0f780851e0212b4147861d08160e640e58f031e12053c0e381b1004a3f34223854d08ba4b0c1488f070316436477742918bb63bc2147cf09010a3c04256814f00de071c14093cb1dee00a477a81b1020e09dc2988e53043e287c82841c7820e00a477a82772f0e072c78185311ca6018478493410fc6087c0e3428985ba498a140cefd031a06447ab41ef810a07ba0e5c0851e02072c0428f010c3a100c1408efd010a3c040d881072f0e00a477a827723ae3bb429783ad095a36948818025029e055c1768efa8503021478084ad036201bc08380291dea5e1c0a793cb1dee108c9db861d2f5208c6294820b8a423bb40c78f068397108c9db41b1810a3c04037814f2f4e3c240d88f07093612847828f03084246b434193b683635f34042c231004a053c10582d924c6072c10580851dfa14c4729810700523bd410f827703623c1413f978707f2053c0c78f071de23becbca8e84828f0b64012814f028e498a105c1b11e0a14c4729810700523bd413b821f04fe1a647848a1f041509fe31097be8463127c2528f031e0e06c478284af0a62394c118840d08225e548dc84e4846306c4782810700523bd413b85311ca6087cbc38f992f7d072e08380291dea09dcbc381cb1e12129c27d41cbaf5a06c61f8810700523bd413b85311ca6087cbc3814f2642072c20984991e1206c477b809f052a03840358eed046223540fa4231831a09fc77e41b180523bd42988e53020e087c9908f0907e2072c0d88efd053608c413f8eed25f20274181427f8536053c0c38eef013a3a34070423180523bd404b84990a62394c209810704ee087cbc381f580c24aea0d8c0291dea06ec04b84990a62394c209810704ee087cbc38061257612642988e530826041c0148ef504ee087c04282050f9a46843b9878d000a4c0a042c18d089100a608380290532021414e814f1de2280435485e70361021621b808483df108c780408580520a4414c80851e0218dc98093b70762199a042c02905223bdc14c8f09010a129c14b8efd020e5e1c2988e5300c207bcb0f8ef283df06fc9e140858052037c7788efb0e12179473b84e4805301b408397870a62394c030814f010a3c148d68f03013200a478081ef093e0e7c11086991de63bec7849409234a3c2c17a827b0c3a3bf4776818d0ec900a60428f0500da053c25680e1005218dc211930083df0214782806d029e10fc0f78f07095e5a244c141ef810a3c140838025029e1a6478481ef0462063c93141ef84f65e1c2988e5300c24d043f181c7829e3bc413d91d923a1021608385311ca602147808499038e18743198f0904f607d40f782211de6224c33941efaf0e14c4729841f0066001401d8039114a3bfc779882b0c3206fc3f4922d03dd07d62988e530ee6208cb2141c7810a3c04083829d0a62394c0a794091de600e4110841f0ef61fa41528213038e27ca083cef9020e07d41af8ef483eb5e747828ef9020e01bc0a7828103ea127424b8f091e060a3c05080e083eb3be4bc28ef907fe07d477b827d2f3a3c14be485311ca6) (q (ReplayFast.packedGroup 6 0x14626e0cdc1121512ee32f866509763b120e0c1ed03e20704b714ef181e64ce2777c05722b50df602a83a708fe0fa21b8c37106fa1c92751c6cb1d453bb6a3d90c09d870a5c10b4ea98af60f0c9b8491f904e21bc438887b23ea4dec48f4ea1aaaa47fa3d5c7490f5528fe3748a3e9d2b109c4f34e938d023b9241cc2b51072495a113c1ff044d3a4676d94ef24213a3e2bb81672ac13a362f795709d0b0cbc8544e738bde19a4880891e82831b6c0a04e63a40e57e2729c7510b1a532a101c3290ea6080a514c1351451393609a858102f927560d983b922da22a44ea88a69b97048c98d4da7843644526d2c135199d35ae33697389acf145c3cd4d658bca479261cc0592ead30d6ba9930495930b0416a4ac78a7e04ea521c32b060d0c26377831112aa3b941a786490a4a0c2418282c92ba9287e24e91569423145c09d49f38a2a04ea4c1c30906160a5c1a4494b833a0d823d5c7ab0e79248e0ef88c491ff16dc469c4f72709232624c84ca918b223c38b887f0fea22d2460ca8f2dd62a2a45fc66b03c221ec8b288b5ae4a182a452c14f0d9e5aba44ac8d11127205cafc4867ade62c6241cc1ed244607c241bd2990cc920ae9c49316904f15eca8f469f8d3e1c92406c2c12b49202e27884552df214623f1c6d9214658523e8c4c30b3653e20a3c5f3029e58d446e805304ba051a3e3d6591b5a1a123e2c6332d591a4e34987388f5f1b848e647ab8e920e441c7965b0e751e7e0b88175033e15923cecedf08c23b723b2c94f1fe11cce399876516991e6e02c93b507d51e3e051824313011dee065930a8ecb504439983bd167d1cce74794108e6304d40968ac88cef03cc05b46758b02411a339c67b1dc9199e953873c8c830cbc1a08cb48c7b12ac22d463589424f5a317c41f093251fa316c88d0d6618222f3c3292dd11696b7b92868b4701447dc4537822e58ea29ac0f300a202ca299c7510e4914c633d84fb8de6562225cc6430ce2044224ad5b5189d112e336866917a5112669a866d17ad09be332826f096e3ffa215c57b098a4e6cae74423805e08f414a890e85bf077c16f82d68807115497443ff8c02053a1fecec1213e105484d43fb87f60ff474a821d20450ff6110821b1d250fee80e8e91043e406a1fcc04d01190fc60d187fa8757077ca26435f8b1e44a2183c75121b905063a88140860719fc96c430187be1cd217bc6b321bd0a8e38d849285130a9415186e11ace1fec1528b5d054a1b846b3830105ee1b8c1528c3505460d5c1aa8a11127e0a2436e866b0cd22f4469887452e1e496c8a2901886030a943708d672de60bde3228d64854b0a8c144922a85471b8436f86b10d5a35ac6b982a51ade2d940ef82d10fe221fc30682a30c96343a16fd45d0c190b76382815b0f4a22c2152c6df0dc219146b9428985121b7c37086791ae50a8e1e0853b1aa10a263408288852309ac13887230cb6123a147c12d229509fe2c0827e85131b846b386e10dc630e42d6895519aa4bd4140c32d141109fe0979376846b00b447f4231884e18dc9db420b9fd63eac0ac8ed0840f064cb784205abaa1982101c2b5071d07be9c383ab0cbd072e2c08135209214320e3c6712cfd06c687f9542829f11543324147816203dc89641218b0215f46ab41078da21b2418340bd8936064443a408585364fba014c13b28e100967268e5106760d04543400d809622d2004c0552c09001e23d80b6800b113c99940039de2000c01480ff2d923be2001c029000600147808ef127b2126cbd240058052126431e400380063bd40068efb1de20bbc94f4003801a3bec29b85311ca6053c0018ef3036e00a407180cb001a021400387732342081416c8009020e3be41518ef7040e001477680bd26da080c0c38eee8013000c77981b7010a001c3b991a1040a3bec006802901c614c47298061028e3bc443a83770011001e0018ef3036e14c47298039010a00340028eed0052038c0668da50106103477d8ef127b203fc0e5841f1df23bfc7808231074a4bec28e861d22064e949de80068007021401480c70a62394c0128ef127b204843b981cb1dfe000c3e6918b105a06c404b80991dee5c4c78141b18a62394c01480051dda3bc49ec80e31ea63c1c2908f0108264ae420f4003810a00a42988e531de24f64090877303963bfc02d8003001a3bec1bb92a4800714c472981cb1dfe00a406380c5004a06d40018031083e0e947804121801a14c472980051dda3bec7788377010a00a40718061004a46840048875030e0482004c097012a002477b8eef106e081205ec0051dda00a407185311ca6025c04a80bd1dee3bbc41b918c810b00a42988e53043e5eca006c0292f6602142988e53001a088410f820b1de606fc77a400d8052038c2988e5300c200147768efd031a06c48df87c70f32071c77a82dd0422003452141c7810a00147768efd031a14c472980610052038c0d888750ee607bc77f80cb1de23c2c0e38ef28363021477e80051dda00a406580c7004a025c04c80091dee3c0c0d88ef303825a4477f820b03de1dcc8d082111e163bd2108c2dd0409082e01480cb0a62394c10f82111de907be01485311ca6072c31e41b1810a00147768efd0a62394c11081b11dea0b7449141b1af72021677e808503623bd20e3c029019a071a0d8c1b1012a3bbc012814f02e1) (ReplayFast.packedGroup 6 0x27bc10c872308aa14f427b96f90ad64c7439a9327035a27d4a38875693eb28d42178f6093df16dcb5588c18de61cf40ce86668eaf0d6c32ec025206d17de37d84f7059245d486e830a87f75aec28c4219821a13dc391853d043204a428c88c1021a14fc29e8ea5021a1c8c29e84f7043204a428c83a707d20054805837d21ba0fec13585f70a7224a404397048bef13dcb2785b50b72496a1fdc7230432043438e8329053214f4833853f0a9a095c2fb85930ac204b41fd45f78a7a13dc0948519074e0fa400c90dd0a764d5c29c8171010e55a435442198e3a1c8c19482990a7a419c29f84f70e42074438288a922ca08642908f072702441210cc71d0e460ca414c810d0a7a419c29f81d10e0a22a48b287570bee437427b964f273216d42dc82190a32169411a949f13de5414028865d24b609aa32ec7210cba4e044ba49ef89ee1c8cb2787212c2a17e432a42198e46043429e84f704322306b5d879e84331c7439183290532043428b90dd0a7a419c29d853f03a21d5c2fb84f72732164c0d6854d074e15841f4804f04320fea3abccc323f2314a2fbc5f718fe4a845f645f7858247e48f886e3184d074663e8cc11fee351a086c329053204341ee871d0e4614fc29e906707a60f8c27b964f0a9a1c8429d8517035a07442c985b90a4617cc36a82bd2ef60fec2fb89f52c2a04b418b8f728bef11b44f78cc12c2a549c612446d8dbe26ba1fdca9d158223047738abe84330c74a3841d18e46437429e902d0e464d5c78390dd021a0f4c1f1853d09ee1c840e885390daa048c81141d18e464d5c194853b035a043428b90dd0e3a14f41ee906707c614fc14c84f72c9e1b3437b86fb11ca0c5c0e8802b02de0864066808b28e22a7453b8ac127922afa10cc3dd04320ca418b81ad0c32595492d947107f6293a108d02f1fa640dc812901f1e3a09dc0db8da7042107461e983e303a200c2086c4f70e46146408686c90a4611b2086c7230a7a14fc27b85190a7643742d2964f0e4217dc36885f1220a24a42da85b9021917de39090972b61043619487210da217dc2f88615021a085618e8982821b39541948317035a527c284821524b6407ca259039205e3f4c7fe903b1d2e40941cd841101d60254086875685331c743918fc3190e14fc29e906709ee593c1948721053214ec28c962521ba0f8c30981ad1e82585418e80d69e8311741ad8317206e0094a388e79085e3c74235903e85331c743918fc3190e14fc29e906709ee593c39085a50a76145ca4f8235053217cc84b961485330ca418b81ad0c8a4edc284829906b63a5c81d9037207256d42088d2285330ca40948c4d0e0222a43d9829888db425cb6e8136853306b438a903908da060a10cd0cf04320a64b3f41d18c26186411c81d12d5a59fa643cfc30c9a3f0c6438f4122ae1c54a1c51578e4217ccb1a81d322b1449e32b85649e833f0c643864506521c747a08ccd1abe322482896351ac6074c12d86e52c6659fa7a0d1571f863d0463785f3077a46227a0cc8722ae3f0c32287150e461c8438e90512c6a074c95f825b2cfe19c434c81351592410c3f587f308ce11b41de90d50f6e3d047ec8d1f1a460c7c9f94c87a2ae3f0c22e84f706521c8c38e83b9224a1e7c32285f320a24edc643912722d646263908135145221643fa82d322920af44ba8bf6a2d71c8c1948c870396449e1948ccd1ac632247fb812d1595321e27b94e50e0a22a445388b1116645943fb8873102e45ac62a8c8b163a321c8c49357264e4e645f782bf224d46262c985a722de320a8b5d1ed22b7456cafc812d1599456e0968a9ea2b3507438288a922ca47a41688bef057a25d28abc64f1f85448680382d4a23b109c29c511389ee16dc74e86f30e7a4f7487cc19d2ef543ce86e8928a08f58bc2d3931b0bd53f0e33490471f8627fc38a85430a821c7487992f7190a41448fc90f8a1e7356c64f90f31a353f0e82383290e3a444c7e15115a6c64572814d15314513f0e334902913fe414438a90f923f23f0a889c669208e0ca4384813b13fe44060d68f72a1e70ef40e550dd8a4a4c9c9ab4fb7a9ca3572672cfb719c9411e19487230e3a411a84fc15f2715411e334853b0a7a411c8338d1d15ca04b465091ed1af25164ae950678b6e5cf4b5586f3264e1a2449450518cf65cf2823c53f0a7a14ec33490510dbe419c823859326ae057c334871522ba22a445887ff10e6427cb1695cf18d5427e33487152b9e32ba833cc972cbe2b62828cae3025a3f0a823c6690e2a45cc8ae88b110e6411ca8f8335195d411e334871518d6547c64b4fc3993e338c7e19472a0533214a728c9ea0471b440379605039a279c330501d8b7a4f6a3cfc79f0ad5406e091817484230a0c10850138af253c2801c57326f13ffe36d93f888a31144ba74ff183324b8a7f5c49d2b193fa638595909fb316049b04fcd8afa05fa7e3c49f29353ef622f97ae8bcf1d4c2f34fb989325f1a152c5c305493e463a293509edf09748ac4f5781f648022fec58f2b2d08ee2fe823a9e6f0394b5f4f0b856a4a5a784c0352db13c1e2c39366887310e4bbc4f058de65c3a781c0f72e35153e387854e9e031c2ca4e4623881e188a77fc581291d3bf62c090289df719ac79b4ef98cd6492277bc3512acd3bd619492569de71becad34ec58ae6509a1d7c3a5075e)))) (q (q (ReplayFast.packedGroup 6 0x159c2c983350e5e15f456e812d1fed1cbe385872f0d62251c1478adc9af31c2c2c996a319bd0a6614c8c5e846308c436f80d70e16029a118c2310dbe0ca47714231846215f46bc4da7863a3ff26bcc72309ee06cc2b385931dce1c8c0d992870462160c22a8c768463035c81041b381ae057c11885931caa15846d38d7920421b7c194845101ae1c8c2be858303663b8e62c82c1135e2a8a0d9c4f71dc65d4463b8519273a0ee48118111036619c49998c989dc73b8c907962c9af3369c11885611caa0ca422880d70e464244a8384f70a9a15f42c08d590a324e7429081ad15be0ee46bc812d03663de4a038f7aa123369c22880d7212208c42c9832908a2035c38790dd128e338286ec15f01ae1c3ca2881d326aa08ac45187b702fe5504051829d04d5369e118859302d2114406b8da720cf35f4652857d0e1e251a6d3c2310b26057c0b4832901ae1c2c4f7973719be15f4160906693df5a8c64d42999c2647b2118c15f02d20ca422880d7046214f414c8121042a1c2c83382c11b4e322210acca51ac61c3c10a429989ee4c9c29c8231085214f419481ad02be05a422880d705320c744f7486b8dc221aa4f7c13b005238347b94299a0425d4446081d084630a6427b87230aca4c9c29c872113de08c284fc57d18ed4246bb28a9893df05a44f750678e1622e48e9914b025a2a9cb168a96a05b15f464d5029ade62c9a7acd337015527d639089f484630eb425993270462440c87c8304853313dc39193270a7205a419484510e420a640c9816f205224a42fc8f59059a5034b11502986b614f4214813b062e1976a38865ca047325c66d88c11af1255e4ab8c02892b15f4810429989ee1c8c2b293270a721c8424a42198afa35620b4c54308a20ca406b8299204614fc0b48c8b0e4614fcba880d70e16228c43987170f72320c2d2821882d31c8c29f90232ea213dc0b481352ea24bc20b4c1352a5e1c2c35b8c7f193a0b4ca9687f328ce060c0af887308d205a42b34219a2de0864a964cbb99760ef465650238a7e0b0438796fd2956408c38b881722b5408e160914b03a215f47fb8d589b4f1694978463b83a20cd4ba8427f825a160413f86bd22950a6632982988b6b1b444c142998a8614fc37684f70e46593c39093852d5e11542c985b92ef605c485a86d5003217cc96a88dd04be02bc1818662842b160409a942883a31604ba640d78b6a194c22880d705320ca410a81d129ca32dc6d38c728bef575418742e1886244b210ac5f70b720b8437d84f706521c84b57863b264e5dec10a4fc3a60a440a7ddc3c1039516d639185b50bee43742dc85a705c21bec06b84f70a961c84384864913065decb574f5f946a5954603d1db092518ee27b85f92d5e5dec4ba45b58c76301c2fb872321ba16e42da85a70b260b8422886fb01ae0a6427b8f5f0c920ca439187210e3a1c242c990b513061b441648fbb2efa576cb184fbb8196579cb1e4f5f9a7e34ec6968cf7078240a48b7463b8c76301c7a0c6fd0ca918ee06b85f70e46164c1708451053213dc19487210bf2572c4ba879f057a115431d8c870dbe3b9c8f8813518e534f6a728d04980f17dc39182e108a2035c14c83290e42193460384f708aa17ccae5879e980f301c0e8cd2d026a0742603c63b1d3a169c2c98c070be2545437f88a7116243544398ee322de34f2603c9750e0a301c45488b303a6214440b861b2bf20ee45148d2e9d3b53946394da797fe321ea728d2e980f0af49f28d4718fa591c660463ba9ca32da2fbc63b05c213dc3919357264e15949cc85f704620c12460d1552c5918ee170872326ae4c9c37d89ef0a8a192449446398e4218ec18745f785c213dc3919357264e4e642b28721033a1256bbd84272209114627b87230e421c742db973d224e444a170c3290e461c7417085b711823a72170c0d70e2a0ca4170863908a20cbc19a9777026a4bdc24a8543027617da228c32901ae0b8416086390e2a13dc3918369102220548b287ff10e60b4c98b815f2c5e159c2c985c7026a35642288c2a97ff398c8ae49578dce0d0439191730dfe164c45493570ffe255a31cc32901ae0b8438a84f70e46301c31c943917fd301e19480d705c20b0438a8c87180e2ffc2a181351806369c2c994690b8d369e194829911a62ff2643c32901ae0b846d38f410a8633acada8c869e831c8c6d3935702be035c19482e106b606b47a08ccf026a59847264f4186520d0418990369b4f035c09d832905c20d6c2d381ad0626369c1a090369d4b04d454f4da7835a333c09a8f72990f0ca406b8e13180e0b04391935702be4244b5e46398dc61bfc9af88a9114e36943ff90d50682226c84f889885c31c8c86e82e118c22fa43738c55026a0afc09d8a87135e317c2a181ad28810b8638a82e10c711d5e64594e5194918e609d85a50bef48a488042e186b6150c18b82e117de2fdc2d292f685c304ec15f85a51ebe3e94170833b23e232922d2c135025a2a32228c8951f7508662c99486821b255cb1740d78a7e086422687230a7a13dc390871d0eae035c2db96ab22264c9c31c939881af0ca43ab89ef01ae1c84391821908a217dc37d84f72c9e04342d2830121ba00c4ad48dc70616049c10793b88b4b1c8c10c84f708aa16924fac63b0615043629e810d0ca927be194831c8eaf0ca418a83290e3a) (q (ReplayFast.packedGroup 6 0x50bc39c86d10bfe18042c985bf0a4a05cc093812d154623b448f803106022a7253bc12d1535264619484eb0112440c6648cc502ce2cb40ef9703113a23f466744eb8112440c275853d026a29dc044910309d614f4096899113fe3b9cb8188c111fa383253bcb5302ce230419685312185264632784ea922321bc4088369146e171a484c22b087e4b4247ad27110010a660748298918359d41b444eb89d6440c39780890e3a08fc2be812d17fe230447a8a7f15ca1bec4848991146e2822484cbff15ca2b8414087fa91eb04a4397910309d615f409a812d047e022446088f52a9a0ca406b81ad0dfa1c8c390871d14ee24242f8831d0a9613bcb128fff212e406c7fe893902ce026cae88a7a921304a4488873112122a0253bcbff025245b44c88a09116222cc2c9832d10e6205cae98a77273a29e4a31915a94ef29dca318ac091eb5534391872111ea2acc5568a751213589427785190df60f8cad485f30da923065ff88c11572240e50488fd865a14c2460c57d05821c149598a09115222c445981d703be0cc419987b30ffe21cc40b934b0b9a0db426184c72396438c9a6816711f913ae88182c10e5e04a406b80890e3a24fc09a812d14fa240c4838ac5159e242437d857702ce04cc09588c115be2af456d86e122da4acc45488af0ffe21744449317065a1cf4b778ff30b2614940b986710aaa444c35c84eb15b20eac3e58626a2271c8c27785190e420f8cb1295a927ba049c9b5510381ae440c882c12d1521440e04480d72e8e0ca4848872f0e3a04b45388a8f0df643742c9859715320a0439e50dda1c2171a85fc12d1511424e1dc96348e5f0ca4397909105b2035c38e812d1522434c85488b1065a009443996ef0de645bc2c98666a12304b4543472f826a0ca406b8e850e3a022439750498cf64fc4873865e8e5f04a437186ff116221ccba29049198e33142e393a70e5e419e33d85932539412637186ff11521ffc16382d90dfa14f40d6831720925af444d8ffd065a05d40b9817700320324b77808b28e22aa2824c167135e2a82811c4b708b53f960b397369ef759cc58e48c3892e230a773c16708a13a9633489229ca314ec09d4dcb846e198a6e3c6d122ed36964ae82d69af308acb114cd982ce56048f64bf3ace62fa24fac135200518e6b2482971d45034606895a90c71257609a8c8a92af016c30c926e90573364397cccf1b4a06ca36ed1252b7118e637d91a31b8d1146096813515850b160968ea48533118424b91a682f715dc0be87b50f6244cc42d938c81af05ec06b85430a7615040448451025a3fdc14c95272e920cf419f86391912268c64086df0dfe47dc45588a9114e22c435e82c50f66217486a87a50306056c073859f0ebe528c25185528c730cfc19e9527025a3fdc97b895d136a31bc6499147109e216486a87a70fea05740ad973b00f2167c3af872b0946400a14cc12d053208541b48c93102216b6428914688a3114424a81350b4a23040b38ac288a3114456591f9151911462c092f715aa2a5c8a382c102ce213c8e9961c82f7035c29d85410a86022438e817b0b0204d497b84510de616b439e832d0c722b5454b914702ce20aa31cc1350b024bdc04486391a1a324c8f687f30f4a18fe0ae807d16c518e609a90bf228d11465748ca52cba35d20bdc17b065a4bd41188c8b1b1635420bdc29915862b2c5468acd02ce16b498b8801226647d40bd91ec853304b410a8c891b16353a10ac3691022204c8b291f526d106ce824914682f745b47d1873081af14ec2a180890652035c29d871d02f653946628a9f199e315409686f30b5a1cf4160816723da0cb48a6417b8a76150c38e8cd7199a12546758c5f228e1bcc2d6873d02ce213c196975481af0ca406b8cd7199a317cb2e8aa681af1c9c36f80d715422a7c54381698ae613a409a914281af04b40d9935f0e2a4bdc62a40898652035c0b4817b011214ec22881b3836608542c08a9f18aa333409691f8842b1c2c446913320420a620d9cccf042a2aa42c09764811305ec29d962f02be114404481b3025a383446085a4836702240bd85412c5e4c9c22880d70e4614ec2d384f72a6e16040d9915d17fe4a848fb88b317de0af440b86fb27320da4494832d0c7106ce3f68c8a811305a4391817b0a761504b1793270b4e0ca422880d709ee085404486fb273224a418e81b2892b04b4b9141b382764c9c4fa977b1b9603240ce83050c7e424c04794712e45022609d835b062e56d47d297231f4a4c9c7f2903702b24c6c0448ec882f70ca40b480d703661bec3978d79092a35e419480d702d206cc37d872f0dba05ec4ab8c5882f705ec5f99527152105ee4b48ff702f65cda6bcc32901ae05a40d986fb0e5e11446bc8c9d19c23a146224d7983661bec194845101ae05a436e872f1af215f44b48bf9057e26bc7284d799af23184604857d1c531c3c8fe4d7986b655dc18b8e288e5f11443978d7d19d63294627857d13dd1cbe3978cdf1886549c56e472fab6a1c2c3978c5f0afa0b048a5812d154d1cbe3859576846304b470641b384621c8c27b81b30ace164c0b4845101ae1cbc6bc8c9d15be3b8e09687ec9af315f44a397650e1e2a624f7c70f065e4932397c59308a2419a118c72309ee06cc2b381690652035c1188d790e161c8c27b85670b2605a406b89ef09ee) (ReplayFast.packedGroup 6 0x3cae04e908e848309047954ffd807e09c2773ca29026a448249ac04d1dce022c0659409037e48ca005d783001624d27fac6d50abf157c25a83b29f8f125c23084c9241a02aa7c9c4f50a313c3e1cd8f0e9eb3558caf14f0f80ce129c8de4ee7809a06fc32781f09d371b544a7c4ff09fa00c23b2c94f0eca3c3c2348ff4899f12742674149831a0522743c04d03e139f69ea95b90c35393624493389c1b014c0f84dc789c61aa213ec70b0e1e32920ddc1bb04fa08ca6d3ce7d1d0d33762c081352969336e04f8f929993025491a4cbb8bde077c3064cad8db64b7262ec58129492fcead4964a97d31cecb2d873c9663025c13a91be95c3519c1694adf83c21eba55ecfc724c25a1a3c0c48f0f02122a3d3c7a71a7e19b45f047a78cd619a45e0475783be5374a4a45ad8d3659fa2aac1d323d1035e37a85ab1d35022622a9332807f035c01f80890f4e155464d8757025a2b722aac03f01121e9c2aa871d0b5a04d455e8c9315be1fcc8b2887310223fdc1b48d75065a1bcc477873c957b16b409a882b0aaa2b840b3803f0f4e16b409a871d22922fdc37d914710b2214440b886f06d20cb455e4ae18b5a04d401f80890f4e39343da913310a6451c56fd66319252b3e372859722a12af68b793a70b261cf465245ad81ae00fc3d385ad06521c8455e8acf164a06b454b831d025a3dcc57082d30fe61e94a908ade95c32a5c59284ef057a0afc5fb86fb13065ad474b807d15bf14f46374acf8f4e00fc0448acf16c62b54220853d1a192b3e2aa8adb02ce035c01f80890f4e0ca438e88c12e6e0cb457496ef02e606b46d34abd8aaa00fc04487a71a9e32240b388c12e6e0cb42988d628f4f035c194853f0f4e2af4546832901ae155429f8acf0f4e2af40b388c12e6e0cb42988acc8f4f04b43d34adb825a362a567c53f01122b3c640865319f62d4c2208ac2959f035c19481350a7e1e9a55ec1350f4f06b409d94408aab16b401f80d701120ca439197450aaa31646688cdf19ba059c29f8cc7026a1e9c66d86512cc604d427487eb0fe6216c3db8857268a3f64285843f01460ee42488cba8f4f17bc59881df15921fc443f86530c1a0f04656455581120ca42d6803f0aaa335c66a8c570a7e331409a87a719a62cbc2f781df15921fc443f86530c1a0f0465547a78aaa0224194803f0c9a335a2aac03f0f4e0ca42aa8ccd0a7a32cc62f8a73954e110459947a78652155429f8c550ca632a45968441153d155611f83290112035c01f85552e8a059c848914710b221443d3886f150e40245394555ae8a1c742aa87a110de2af416c8a738e1a2b3c42c88570f721fd4451813523da29cc16b4acf826a451a55ec16921222fcc415d007228d155627485010ffe214442e91470aaa3b1470990910b2620ac376954b262d2a0633d94c8824b05d40b98177024a00b406e840b0a71225e3ff885d06461af444b4a7d833e05ca53bc80110a6451a4d4c4e90e1e4dda2d6c329007e19242d68c5f0112335c0b380d719be26a467586792e0a4ccc115843f269a44fc7e749a9865200fc32485ad18be022466b816701ae548c37b871d0ff60cb498b88050d121ce49998593087e4d6a2d6c0890c9200fc53b8c9301ae326c2d689a914fa329454087f3154721cc9d34a7d8b5a26a453e8a8185a60af453cc5f91ffd29de4d4803f0112192453b8ff7150129de4d48d8a8eaf362c6b445ad9352035c01f80890c92548c37b8a771936324c64485ad102221bc53c8c93274e1d5a53bc71d23da1fac3f9916510b6474c3db881114ee059cafc8a819aea47b453ed165102229e64c4836894ef4c5cb16952d065a35f46b4954f2abd26a60968089007e192456a8a9702ce5cdc460898915d1167e21f96da89d70cbc3fe967a888304b48f695732a410a4612f82670c364ec433242158de60e9480e840a807f00fc27587ec816b164c2e3403f89d6035c0449747007e3234386926b007e035c10a80b518d1085601f84eb01ae0a4205ac32901ae00fc62c80892e8e13ac05a8c970cd21c14a9888a903be28243d9821505bb060c13c82c39b7e46c43e140b58652035c01f8c5901123234ba384eb0c0626a43829531152222a44588a0905ba1ecc8b2885d0f4a08540be818304f2061c8a482d305865cec0ae80e70d7a01f42cf875f016a11042a942918c96193c64c8c97164247bc8b6403f89d60ca401f82910c3e2fa2148c08901ae5d1c2758329007e54dc11f82d90522317437093eb0dfe22a445887b30f4a21cc539ca8702ba056c0be81830b9a03b401c8f6508d63d62148c329011200fc1488c5693370c747b942918522164c77542919dd63e8c2cb8c60807f022406b974709d600fc10ac36d11562044358946a807f085413c829d2a6e1c7411f87052a6222a445881d30f6621cc0be818322de17340c480a3007e039c25f849b08d6469c4cd82910d512646af78c70923f1cf443988ef8b2645ba476c689266521b6aab886d22dd1cbead480310c02262a275c72f02520224194872309d623b448f84ef0a3214f4b1283e311de26e44c8812d14e523be09688ee932313bcad4898b286e4dac6e3817301ba067c20595b2923f0ca427582c491db04d4275832913225444275910311da04b41948aa92e06292a476c32909d61c8c09484ef0a32035c044853d14ee1c74379867b2092))) (q (ReplayFast.packedGroup 6 0x24dc335886d175924de49b84e9004222348fa916d21a6250c01088a310e619ec47787451f461ce437a8c1492870084689955b1d1d24fe3a28d1110db059c833886c924b24942ba4937ae2226a2492c0010e8a19eca17892f126e249435484dd08f24ba432f97b1046e1b2480c81a31f2124de01f8724925f0004a17867b0e8a1b0436180bf1f221ce4aae969b0d52068c149923a9257164c8b68fa31a1524a6b6d8654924b000415b86551f461fecb6d9623096a5c8248dc22b219923c62fc965291cb19ec9154879a9ca31ba2bac8d50aea1bac36b87450cf650bc7c894c906a60d44036879d27a616c42c8457591aa15d46768001194e33bc2b989cf0dd61b5c3a2867b1f22532419681a300da0a4c3ce85b119e23c1492d86a9097e007a2d8c0010e8a16c49a3934e8f3b0a4c0e786512d8d15d646a879d19f633fc2ba866918ca19eca64806d04561bac7c8832d05820084a07479d91aa1e741e186690dd619ec2608f9129920cb4036822b11ca23c443c91d3259923c61e186691eba18440ef8b4091cb319c6368f5d1102215c482479d8afe31ac68486eb0cf63e44a64832d0b2601b4115879d0d620c84402922b10e6466c688479d8cf653242c986eb1f220cb463584e900420b043ce83210bda201432f88612b2501b6974806d2ab9235632a84c180023e8c3fd81a30d021bc43a285f92db6588cb7685e90ca2116c9e592fd2ca65bd400e82b709821c8491c86a88f3b224497f8801087e0c8411592e88edb17e4b6d96ed0bd2116c01794f48e271b247c846518d960ecc2af92ee8c4b0ca41cb446d87c6283428c43a1817208bc0299634838f1d1482840d980024a62063c5890e4901be8a9916e80db17fcb4e406b8456071a02fc13519d9008e37993572c1624a2010d7730e1e008462887490e1a414463340218e1e008c63286b70042459482e40218e1e017c6349773004231bc3a18713102221bc03585930b8a12fc33d8fa1065a53ec1b3406b8e1e5dcc0108a8118dd017e38780210a8631ba011c70f004214fc63740218e1e1adc35589af1511007e3b685cc802b1e7472e400180be150c02f8545004601ac02f8021003e005400095d713ae077c29f813d13a255340988f868047008c02f406b8c9a017a010c05f00d60084011c53f11c90086010801500be07c43238001004619444ec402380be008400a81f10ca20054495805f00d6031c3a78f850b1a02cc2c5946f13f2000c06c80230b0a116c000831103a601b4497897913a2273415f81ff1dce118c7ca406b88da0e840e9805f00de01ac2a1853f0dda24fc85a85930a72139c27b800111e227444bc957b026253cc80393b288db017c2a1805f08da42d21d0c54500bd04e61cd83c682270e6cb34406983a6507202fc05f086e04e202fc1390c9e24dc0348139129a2354495891b00be0054010894303e225248468f0b0dc245b42f78671045622a445788a722ca1ffc44486250c4e249438782c1269a47a496688850226078c1d087ca9237246c9d1864f128524de0348139129a1b8c38088a922ca59cc29e8936929b01a44a6446d8b26271209cd5d700d301a44ed8139000201a4236897911f31b8cb37446d80d204e447c8001125601bc03584ef2732164c236832d069e45cc4f0446d8272000403486fb00d601b418782bd08da26bc37087fb13b111b609c800100d211b44f048f9800240d44cc854b11f24bd44f086df122704c49af48f9800224ac196834f13c21b7c8b985931f1a445c4e9413980d2553206ac593097e5562034c069122614f4a7288f880d3035418c80690a7a04e42b789b3134228144fc87ec936704c497b89b30366285a034c53d0a8201a47c640d58a820354063801f002a399c29e94849ccf04e42b7853d22ad04e629e813886f3086c6c741399cce0de400f80150272031c2a080d503560c644fc8f7286f3007c00a8139125601bc036806b0df627149cc86d313f20c3c1bc83751f0a39b2733c54100d3007c00a813913f2031c06a81ab0b2624fc036806922de3db4733886f043a3af28abd67d1225455618c838c9f1b01bc03594969f0b0054010915503d539b603680691f0a3e34735821b1cd93e3610e82211f1945564958329002a008499a87249f0b01b40348f831cd2087c7c2504b9f1a39b410e8f84a013104482548e592560c44000806f00d642d447285930a8a14e481a89792a9a13dc80489d292574814495514d8b0a14ca8a1c587274144fe2a6845aa24f169c49451218db217624a4c9490c96575a881d36322d93aa6115955c93931c34b3349c78bde0b7a05dc0bb010126e63348ea89257272449589c711f124ae495850113f124ae4dc892b139215044898921127d2726495801f002a271c09e85412919271e29e892a938b01bc036806b1d464e62495c9b913b624ac00089c7138a25e24e3c06d00d60a0418249c5a1a622cc40b941d06da074c14e806d00d257da4dcc6532a9a26e4a46853f28dd26e6329954d01aa031c2a4946f0352514a4cac75109be1aa2495c9b90c96271c88189c90c9e24ac4e287af05822652889d48b0d9e4e12881c6531371430e37086e31621424632f8665052a5b32847c6790ca941263849058a0871c54821501d8bea231c1e9861a9b5b0d5c6d647c78f8e596427d4f7d88c22282792cf2502f23df280dc16726a9) (q (ReplayFast.packedGroup 6 0x134c27080e099b304b47b94adf84d238341364a398dbe15c42cb9558928f15dc66c48f784f202f2467c32d119d17ee1a680e08b434df4a7e959c8b3f13e42fd41bb857e5512086c403004206ec6918d1b182e31bc2d0810d1a2a15f42cf88971a1a179c4c48bb30cd622e244bc3412cae165c0b388971195167e0dd84031a46346c60b8c6f021a34546818341058e23dc68684031a460d0468184f70afa59cc4a387eb21aa5cd444c410d98de100c6918d1b0a76340c2cf8d0d2ce61fac8e9810c8b3f0b1c373802102ce13a444d8801100a224443085ef0b3e4d124a3cd1b004233dc33490b491ef1b9c01096570b2e13a4465941f10ba17bc8da859f8b3e347a434c57309d2560c8f647d989ee5aba2d0c1bb1966100c6918c172a4e2ada0ddccdd128e34240dd915d1152229c3ff85a106825af44c4816715be401a2d0d15d116221cc454802118d61684634905129ee2e242f393a718cd16862d085e71f2516862c5915d11521b6c3a98021206a53dc8878b88837734244a38f5d0a96457445487ff2dbe226c0b3815f058e229c3fb86e306820b8c51c835d09523dd40c785930b8641740dd858526ad06ee01088f729ee06ec2d088690fb141768b2967319fd3d764a38d0922ba22a48b2967318c934264a384030dc659bc55c4cf3a2ca516a66ec4030c823d7466e8cf322ba342445488a711661ffc4c488172d7a059cafc8caa99e7100c6794f858cd25a4a7aec54b19ba100c3208cf322ba22a43ff8d0911364f240af81672c5e32aa684d3c918a133ce8548cb499bb100c60c8beb17fe2fea56fc34122ba22a43ff942b29a24b340e98bab133308ac785494788063064609894717d5264622c865e93130d0486a91d31132164cb5e815f1cb1251eb818b0491ef16042bb8cfa91ab1a2c34680e08c8323545fd88d50c82314246ac991065e57bc60c43719f220d441a9867b0e8a1b6c2c7886706e2337245ec26d21fa38323cec7450cf61e747c845758d365322201c5750a7e100a036c29300d9100e20190b890cf0ae48a2440392061d142ba8cf310ce19ac33488bd11aa251c2018baa91ab179c1948cad19dd22f64818cf310ce19ac45e8b890ce6059c8848b76917b153448185750e8a2352433c903117a219c7c28cf3120615d44c48adf11ee15f44cc8021181e2ddc27885872af923de68388f718212b7e0108beb20a247f24c4c5750db600842f39111181e15bc8fe48f7a0ba2622433c90310ce22f61a78f5c90cf219c67980211a12059c2bb88bd1172474cb5e832d0ff6531401088f7176126261638bad03c22b7c4c4889c917b008445e8b7695bf2eb456f8d129a13240c43387450aea1b6c1949111195a15bc0b382b50652008445c935523a608ac98b8f0b04da0cb4a5380f32b31219e4338cf3920631ac86990eb175e19b4679867311fe304c6848167221314c41968feea1d715d43a289030bce23561948cad11a9434e7c28d110afa5d945594903920642e668d87450aea3e1485c866b0cd22ecc85b8cf6a17331bc0108d150afa42d638b87f5292a2d0a4eac5ef0dc22752803c1671a11240e48187450aea2acc8038a61216a19a455590b7807e32b285ad6f31499401e9d18ab29dc75ba468449038e8a240c6598c6f127e0cb4803867b1fe5240e4818ee318a1419e37993528f3b1e74036505d82be5aaa828c57d18d1049e0938301006140d62bb8c66a033160c2be8cf0928716dc4a1500798de32cc1978c169fc3032c87547418de21a243a04fdb819a03740d44be98e920dec5f44f4f9fb63ba6774846108be3d2a774d0b708d23d3a00ac0151dd2117c2348e5e9fb73d44863846321713f467f08fdb044239fa349c34f2eba285a2dec6f30b7a1a4a7cac1e115e13e4e5f594d117113e360d085389f0b14ec2ba4f5d8ff619527acc2b90f8f3c143e34f2b81ea02da777d45d197500060008f9299b7000466d4ee780023caa74dc0011d35253e000894e9d1f00047ac472f80021cba736c0011ddd2fa60008be897e700045f940d18002034225dc00109751eae00087aa906f000441b45fb800217ea3f1c0010fc50c0e00083028f8f00043e3400980020022733c0012d210216000808499bb000480c4c1580024daa5d3c0012ef92a0600096e6855b00041564a1780025962342c0010d092816000965a93f30004b0249e1800258524edc0012b512766000953291cf000447349d78002497a4e9c00127d9274600093ca939f00047e849cd8002496a4e2c001267d26ce00091089353000489840e180020382018c001006113d600084f493430cb427d4999804247f24a6c66b129925e62ff9564929b078466e44038cf61154201948b039e1b244a4c2931f21251e3358ba692871bcc8794575838e15d249fc12d28e524de2db895490db53946324575800215d4436867302d63c143e3892b89ba0ae4492c67b140121b643686eb125633ec6328cff02ce2ce40ef8925113924ae436892b02d234246558b3b0582077c47e87ee92571bac6358c51026a2c640ef82d722ca20441b48925865a3e4243cd45d1db521b6492886d19f6319467f8d031752059c0f082c10f5e22744c48d008e27000490d82b50cf624bc500911109ba134423c96590e26197a436c87911ca2494a7f802110da34246868bab1a0e19acb9c88a91256251a436c93f0e8a) (ReplayFast.packedGroup 6 0x19ec3a286a909a61952036c67b0e8a1bcc0368530890f17e43788689090e23b42f4864293732c7459089b9163501b6926806d0e711a563a483510d29121e34496b92e090abe06582af0526462c13684870d514be6378868911da4be4888531d83b65082986c6d10d9a493411b955ca61714c433d930586a20d4c97fc4d32119252633d92e90cbe1b244a448ef91de396297ed3e72c0208f297cc55b265d25a64b48b909a77355c1e18d3a9feb1bc42fc89ad1fea23b297bc4f727b94bce2be8d76a5df0a74a36494992924932975c5831a85497e92f9292a5c703740b9524d8e8a19ec9268f90a5bb1c343878c568d23199432f869127cd0fee277853d07f53dde29286669e433c847bb52d995062a9a96ac67b0e8a1aa4b40865ea59f03240b8473d82e606740cf873c95072a5c1978a82a49b4b7c39c441f8072107a822c3030cc126465e1904481b3493404f80d9132200c24d8c7452d3a116c94180dd13614afe3569420a5474a8c94942198b020862915c58124554aee2c0857717891d0687c8740a573161c29e89428f3b1d1433d86f3038e1e7295bc7450cf61e763ce8738a5630ee440552af8cd21c5a71fca8b0cd22a4a622cc452efe38fa956c22b02be2292822cd410cda2f8a804c70b0e1a35d2699c44b1a652e6e334866b17353c066598d231e02305a72bce5718c3411420a90088ecb31841638c08802b20c400a81590ec94a9e9db92ad0cbd4a8e015879ea1df136c87797890f0144de9db9137005e4a8a952d60b0a4a396294bce97252e40e2670c10501c1140e44793ad283621fc28144238bfe108c9394c45993a33841978c44a54717fc949529f9dda1902694cd290cd219ac5db529bae8209a294cd2992536356a694cbc90cda34a294ec5810aee353a5f7d7772b6e0cd419d8beea5370ef41e08d3ea5330efc1e08d2c89eb1b3cbac84f4a52f104481d4d318aee15f46985137881644dc9db80df039d48e691c8e96a527578432f41ef93f257840f74459805a161c22c879ea50311f4392527b8de61a3cac352778e1a1c3c6494e8faeb23a3a939c4530cc9115e22b9328a4df165c6774d399aa60ef469c526d877e0f04693526b96b62c9c52e965d16c9498e0d18362a30f2c645828b3d168a225c59d5071882241c27dacaaf1572165c5584f79976207fc5bb4f179e2e5242735c5f90b3d39a6791949108223c84734459fa30e167c0184865a76e44dc9c34831906221947da4e699eee10447bc421b9cd2086c7355261805a0faa456d56911593c6633c88f09e2f3c5c10e8f18a4bf5a6422d525dad721f14b3f524fa49e3ad28bdd17b28260e3a92dc58b10a9495ebda923701ca3d42928d6232cfe1952523ca5b1492291ca2b8a5ca49f42042099084a49b198433180a101b117662ec924ea497293455a8ab7151229d43b78ab8a49309dc03f524188f258fa91ed065082641a291cd239207d46ce20a8f5080ff03ac10f82a9236601fa760d09d213610447604eb38196036c0d54eafa0422d6a756ceaf1d66103c7564f359e76105479a523b806e00d40014eed9dda48eca548ed0a47752042078ecaa39f037c8e75239882a40e291ad5fd061548b610e9084982b30544f6522b8aee3542914c5830aee31d2912c6f52b15438687095d2a41f47a45f8462d8e0222a48fa887b0c59142e35c850aa40304a490040018b960f74b9f81e900014836391966ca40f2f3caa18b5aa40b28d49918270a4030ee48a151f7a2ca47be0ef94bea3c704b416b822102b9268676796ad0d510d9e14e869b13420d9a14bc2172d5a0a5c27d50eb843e43aa8ecc57d12c51dee3bd89c4a3af100c6824dc78ea2371a267c0ef099d0bde35582f69fe306740b94d1d89b643ba3a3c1011fe117f62018d1c8b671d1c2d944f389e617f2137c26f0cc1460e03091828f9701943e54a1f84f6287a317c4130c5d0bde38882f68f1f0a743c7480b8b12202a7ccc2851f314736387945094ff04b453f51cb8b0635028e0c71d04d146f60949142a3731604a6c51b5857e468a875c27728e93fe62df929c9edb0ca48758f0a9e333db478c8ff8a0a316048284c1f8afa160c60f51b18b02160c69751af8b0252828d6c5810afa30aa5a5c5830afa2d2a8d5c5810b06306a8b5c58122d5469e2be85811aa546962c0857d16a92b8615f813507862b828d1c581026a53828cfc0f304d946760b390cc9d4303dca534cdd89de161c2b2856b19ba16e4bbd45058a0a3a828cdc13b0005141635a8504a3332c04396518d86c60e4a8c5d0eb04d1462637182bf026247c28bbd67f25a21a3c22d515ba82a456a8bac0af091d0ab615681a706520e4a1aac3550d0e56128b5c583168d456e109828b04d14566afa8afea2af1b642f995caa28b068c2e05131996e19b45ce51178b9a2952102d4150409442633e8ffaa1d7529c13650d387c627b64ed898a8f53137426880e08b671bd41ab85b30e79042e37f88b3102e22c443988a90f6647d42be916f0b9a22ac1b4849b01de064413c90e30f12487433680a913da1ea44b489c90306042c0b650b98cd259e285ac5850e494176a0a940904d141462c18d28a06b57ac5af5007a9ca2f227c9d6490691073e0e786629eeb13948f2810307193d7627b85b92b65383606480cd0b8120e619488389a130d5c1aa84d299bb1b6c27886d489a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10644ad8bbf03fe089ca2d973b2aa60b9c03d80d9050e0634b5891928833191476780730dc61bfc4549165297e22bc41784c50db258d41dc85130d4e10641c4922c8edf191437186ff115e47ec14e86d9175a2f740ff82270be658d495380710d4e1dba1d1c475042214ec38283a3115219b48b287d288eb14ec5a5864521861bfc458887308ea2bc457995cf15f111d632290c30dfe22a441d853b169625a45868b07160a19b4262909308e9291e33d967e92d314ec32290c30dfe22a44b4883b1696258c667870f2c6a0ee45238b1b098a11d2523c70f164125a633688f9149d1dbe927851307111ade38088a922ca550caa38c1f0d6e47fa06ad6350cf64e1c0e3960280ff01cc29d875301aa1dbc38288a90c56333c03f88278afa50c48ec911b0e1a5ba45dc407f81aa1dbc315857b0e0a22c443984c5104e164c38288af105e01cc29d807f01aa298c9ac462b8c8a14ec5dd862b0b0625a23b7c0d500fe14ec1d1462b8dc21b8c62043a38e0a459c1d140d983fe229c3fb88af111218ac1f992c481ab01cc03f87051152459452388a70fee1c54322853b01b22eb45bb8f7917621b8caa9832d17121dbc5da89250cf6035494140d980fe1c144549165148e19145348bbf16f21b8406c94ac94d301fc38288a922ca291c5348b35916221ccae94a63ac6a497453183b90832087483d4a698a762dfc47c8a68948f19b4aa187d3abd62fb21d1c1d92a86307c9ac407f80e614ec32290c30ea62d2c38088a922ca291c8ff86b723e20b44021870f0a762d2c03983650dfa0c641d18e171b2a03ac3e98e112d7237fc13b976500fd298eab487530be658d4b4d934f0d32139472c967f019605c4015823c948f14ec32290c30e0222a43888a6300e61d4c37e83190be658d4b4d8a4707a62804b3f93871eea55a4b4f969494c72cf45788d6b166d291e33886fd0c8a430c38088b110e622a48b2853b0cf6291ca2d8b0d2ba62c1a3c0c1a706050f5e3aa85f32d365d0c33d89251b8e4d3c50b85ab25090e8eb2a808f0a1203e4906839684df40844b1870f164d048e19692cc81b304b4531407381b201cc091803f2c6a0f5c1ee86d926ae031a091c6fd01b201cc18a81232c6a0f5c01f920524ba17cc85183dd07725d0c36c826f265a0d6c11587811cd60af438288a907461ffc428933506424d1a3c0d25d0dfa0c54b1a83d707ba1b6462693570dfe1c9423e8b35270d048eb1a803f07a217cc85197430db2048c379826f046e49321d1d6351152214403983dd077228a45f7412388aa522c0a782390062253c99d938502460e8a039c0d90db21bf46d78073007e1e048a6854a966b229c86a86710d3609c451a944b23322cd23c0c0d9007e01cc37e8daf0f0258d41ad96e9062e1c1492e81412caa06b4352944b166a2c0481b40738dfa03646d787812c6a17cc36c803f265a01cc89282cd0c8a4d3c9ab92a70e4a164418a835b2b9a177cb2a8029004a492c757d0af2162104c7644073ac6a03642f9803f0db2425c1e980730d2e1a949c3827108b6033405947818f0236be21896348f0301b43c096350be61b641f39125059a4bda282c67b0a0a0e9c9c34ccf804240644b149b1833e0382282c67b13624e1a06cc6450dfa141406c8bd9ac6a0f742d0c64f0a95141636c8a4301b108460ec941c81b358d41dc82111b5e313437f88a91166214440b8bd901b216847f094ab0a0a408466745a1a2d6141475740d997b21bf4b1a8315042258043278daf189a1bfc4598817114e43544548851224a49741dc915922620364027944b0d4a1a9c2d05131ac6a0ee41088daf189a1bfc454885122b222cc40b88a721aa1a6434b85a1a9ca333c89885a116f619b460d51598e2a4ea478f4fe18db20cac8a64f1f95ea19b45a34bd98dfa58d418a82110c9e36bc62686ff11522144892822f24ba0ee42f98fe129562f6478f91592896013c0f751598d4a1a6c9a94fe1ac6a0844b0085f30ea24d4c33e8ffb25253c7e78f866d29ca2bd278fcb47120a2d226d7c67b0e8a5cf49a942118dfa1b64b1a8daf0a7613c4117831504221b3419596e90a2e1a5cb3f96cd01b63f84bbd893884231e046d7853b2c6a0f8c117925d0dfa0c5432785f30db20cac1ad96e92b9a1a9404681ad289608426d7c6fd0f0258d411783150a763c7c5ec9507183e4f24a854bd9abba40843868daf1a6e02a45ec4f1f8e2a1c4437e87810a7658d41f183d3045e497418a864f0be61b64195835b24be145c28987250d4a02340d6944b1e3e45623c0d63507a619ec3a2969f270d1c0e3558702896312c43c0535b8b064eba9abc6970d4a4e1c9d882709e3f2c0478f4b359166205c45487ff162a2c9c8688b3483df0f9c0f74ccf999e48445e753558be61b641f392930b5a25d4b015353a70e4d3c354960d1ff54d46a0a944aa69f1a648739386a4bf05d40b9802b01b608f492f50b58eaa42d29a3cb1d120a2c7a9a1c6690cd62de29a0c6690cd62bca99fc5971dd531e663c866d17254cde36f870b22ba47fc4548afb29ee19a45795159962a45648fe45adac1e16b257dcafb0cda2d3299ad63920c137060c78dc0a13f160c84f5333acfe4e1c11e80df1ff54cb611c826e980f10cc6035321939a4c82603c7232522301a967c0b9016e006496753298bfe19ec4d892e8a6472d3c0548afca643) (ReplayFast.packedGroup 6 0x30fa4b4c4bf2d2d257615f870b2295256e09a95368e7f4e8c95d44d5a4361d548468dc709aa285c39f85db2b31219e3a98866924b17fc939412789e6049a3b6c6790ed90ab606282ac920b161482342918be60a42127c715049d20ee15a8f6c86e350bc1b84827826a29da35bcb852cde29ba328c74924f518ae379932e83df077ca0e407f80fe07bc33d8ef52436423407b87c683df01fc339862b03de141435b852f169619423cec1c709811ade2d396f28ca34e8c5768e2915d5169e2d39465268507be03f86730a0a18aca84807f03de14bc5918e29161d07be282950903de1b8c6108b812daa2fd40fcc66d239907be28281ef2a1247fc35b81f883df07bc36d879c8c5701fcacd85050dfa150432a41f98e1e2e4a0f7cc790e020b0445491652a8e194206cc1f9144501fe31580d92a0e20ec03f8f0b0456209c2f389050cd240a4b7981ee920b2d4463f8d3703be4672413cc87104e1dbea728b5a8c57036403f87d310761414785822b236223d43b78b5118fe34bc0ef966328ba18aa3b7c9050ede077ca1c8b5a8edf0b0440687af0ede0f0c3258d60920b2c9c4ae8c8b03be0f0ca5b48f58cd22d4463f8d2f03be0b0409a90cd23e2057c0b3962f054920ee06c807f0a0a3c2c1158ca129ca35742f38d6f02ce23d49a640d9920a457445487ff00fe1414785822b107624942f389b90cd225a4b8180d923bd2496492895a907720ec2f3915d11521ffc8b28a3923da4d3409692189473325c99f8c8e93db3f14101910d01e6239a4dcd0212de62d2a4b4cb1b27822d224add15d1152459436f89ed12b6598c4dc495b83be3bfa482d15d1152459403f890512b61f4c36f896913da04c448993eb03be2c6a4f6cc732e062d1a4b4ca8b2cc62aea4adc90500fe1f4c492c6692de645ac810490580fe14143e9883ba0a227fc8fc8a9329d232123e9c6db24b516d6b7294c3147101fe282807f0b6a26449d196f315fd0bde17b92bf23fd18ae51386111a8a0f043258cf88b6b01fc28285b50fa654d431597031716209e33496f28fa7162ca9a86db1f0a2bccb81911b26dd16d603f85050fa65bcc9228d2880ff141403f8be316da07644c891cb26b101fe282807f1076457445491650e16209c4ad853b0b6920ee8ae88b110e62414325883b177924165de850d2d2501fe282807f120a457445491650e1624944ad85470b69256e29795eb18f124962828f40920b1414413c82722ba22a48b286df0e1641448ff8d2903b2413203fd007120a2ef42a38bdb0af64574458887311521ecc38585b514d604b403f85cc920b401c5de915d116221cc41dcbaf0a76574c5ed4827969a2d5c2bf93368fa745ac99b476f87860efc8eb4651979259cc5c0462b96964cda2dad5091115169e8f793428b3f49b469c452fa6822bea286d4e51a511416322807288eb054c4c1446f81d23f1a235c6712ced0846ba1963522ae0d3a03fc46b030501ce03985f300fe5d0c1089634874717cc33291092cfd0c3664593c11aa101fe1d1803f2c020e8c03f86d90dfa58d42f9864f0b420ee49ab9205063a0814299914d0ade4d3cb1885050e0a22a44598851102e11bc186813b08ea54c43f68f8f1cde087458e4475825a1694afc8acc861b1bf418686df153e597c62a446f8a1a241422843a38dfa0e8c2d044198dea3e421d1c64f07450f9e36a83d78ca2197a1e9c0df22f10e8eb1a83e700fe0cac2f986d90b5a1d44949914d2c050e0636785b4869f0f8c1e98c1485cf146c2f5426f8b3e00c436984070a7108be2979708844f1bec2c285a721e501fe03997432c6a17cc03f821187a6434a0f7d01b16c901fe327807e83bb1bf42a5407f8dfa152cb1a807f00e617cc1f1974307a627b206cc12d151501fe039807f0be658d436c8ef51de201547e29599295e0ba41799242814f0d3c37a87aa80ff58d41dc85f300e61914339864f2c024494102807f0b5a07bc027944b01b101feb0080730eaa58d403f87230702029a06cd16b0e0a09bc454885122b1029eb1a96010be64a4cb01864f0c8a4d5436682ed224d01fe36c87550be642d42d69603252501ce03f82270422306c58491ab0c8a30bcb0080732c6a07741178b7b0cda076405490211b5230cc05380d918550846322807f044e30bc37f88a900e658d40ee82e70422160c1dc85f3107645943a99021240e19ec523865f087e11bc25f963125f908465a38211176d0b9e322807f044e30bc37f88a922ca01ccb1a81dd22923c7c1088db8844f01fc85591ab287107763a98329056a3bd4785823726723c0c77880c9124a463206cca4707ae0ad4b07407f8c9e01fa06ac0fb04e101fe06a807300fe1bf477a8f0b056a28d4b5c83192895035603f853b00e6036477a8753056a179c11381dd160e2c2c2628a3901aa2c520eec64521861c04454916503ba516c52741dd80e601fc77a85e7056a036429d81dd044f17cc96a918683bb19148618b350e01036629d807306522c3437182bf0e0222a43ff85f3212e4a6c590822b064e059c2f38b5c80ff14ec1d1807f16fe2ddc8708b7880ff1b8c37f88a9074611d403f853b00e6036466787530c56106441340d98dc61bfc4549165074611d403f853b00e61914767876f01b2516c53040d98c8a1b8c37f88a922ca52fc0ea81dd0e2a0afc45387f7116221cc45791fb053a)) (q (ReplayFast.packedGroup 6 0x53dc810831503da10c409d8db91f4e181c7c343898c96169a186c1bb09b61d442c680a50eaa19e42fc96230d5258c4b5c91390e0617ac2c985210a4612e2052c30d0db602940dd858f1ee10c3605281bb0e2606ec1ea83290ea6486c365838929fe1d04371830c8e8350e4619430da9fe0e2438088a928721ffc8b295c1061a074c4cc46cb8b12115406386c50d86159499d948b033e19fc18187a922e90f56389921b09b642340f1867f2b32498c72940a5814a06ec37e86030e820dc433d86cb0d921bc43308ef7047a006c01583d50ca91d5637e86030ca91d061c486ab29be5072381d3a30e050296052838903764e8c26b8703a9ca2f3a355d3a31709135e33d88670f8d11aeb72846b09ad18b65bf93a716f90f5ea1c8b7a87131d4c1c481bb22ba22a438583d7065232b42d9862d29fe222a316c1bb0ea60f5c19485b3195a0e248ae88a90ffe459438a862d283a47bc0e98f0b04565b7c7bd462d856a1d4c8ae88a721aa1814a1c85b518551816a728c288b67031c36286c3090d0f5e1c4915d11521c2c1eb888b145a15f4a94438983760e2437e84db0632069a1c4c1bb0eaa163430184db0b66192c2fc86792c465b6cb188867121e522c500844f047a275c00d802b034a02c40ba849321de30e436d8389127116ce0dd870b22ba22a41eb888b0dfa180c2bb85a72a3628b22d3c4db225a10c432a450d89e2121ea4593850ce257221ebc1bb0cd60f5c8ae88a90ffe507430196e12dbe226c115815f02ce2294a8d43d78dbe2bac1d58b728377180c0dd41e3834a1e020d3d21b211a080c7e2867d034e02120ddc2cf0376004c0e9941d0026074c9d18bfd16f2539460d86db07ae308cb11822b03c62fb49838a688377121c37181bb0025121e1678013090e588cb6d867903da3dbc84694e51072306c00e95050c79121e0e98c2307af1ebc1608bec877719c474642f78cd2004c0e982f6859f004c0e9972e85030cb4912416d8e8a505a06bc6cf07ad004e0b680130a0a0b3ca8482812a6e408406b83bb0c090a060b6850505021b6c37e85a70df6121c35592b7285e1432243c16d0a0a004c2d9848719421fb4302c12d15c9121e28286df22ba22a445987b3102e57e424345b393222ffc63c45a780fe01b4009807f0a0a169c6248ce52151169e009807f0a0a4574459881719ca0da2286c6ab06aa3c146d684c126410b3e29d82818a0a004c0b690510502035c16783bb91fa0da2140c505002605b482882810a1a00fc7e483bb287235741aa87451e0a36b44e680e104e203dca0b43bba2ba22cc40b95f929ca3212167d02112b63572140c16d002614148289439002614146948c2d007e1b8c38088a911661ffc40b90d1190905b6282807f00262a9409687ed18b504ae01f832a81af204440987031115004e167828101ae004cb79812b0e1e2d2c4b1412ba13e05b431692012a6d004e1dd807f059e035c009812b0b4e161c2d986f50c0a1d0437a83551f220ce4196822b0ffa4b323a0c4c11f2231ec19691028c0b314c65c84c11f22059c65f832d262e44ec8b645b38c0a31fa2d3c0d70db6169c2d946aba57216dcb55874114f1181669b8adb158116ce1678c7f0a0a16cca8a864b0c4e2b042208b508b670b044d78ac08b4f00fc100412b86562f0c37a812a87770b3c03f915d1166205c1dd915d1166205c36f85a72bf20b044d78a9c8b4f457445487b30dbe1414629848791560a7438a803f04e2028c0c1812d1c7d0a0629d80d682db48a44b1870d18e9035e0b680d729560b3c009807f190e1bd47c8832d2872282465b416d859e01fc8ae88b3102e121cafc8e9c81af0b3c009807f02da46bc2d391b10aee1604692828101ad169e8ae88b3102e1604afc8c7282db0b3c00985050b4e05b4a9b81351a5e31cc38794eb2b3634aa0b6c60502da23d46bc86aa82db1d4437a85b30cf650bc0b646ab96a231fca8a83aa8c4f100c67c460591ca26422d8c13505ae181ca2245a7a2ba22cc40b88a920420b3c03f84870b4e57e4428916522fa31ca2d3d15d1166205c45491650c0e57e48268c72890f32dc98f8c52877719ac5318b9a859f160c33496f30c5a0f0c1dd82cf0c5a0ee4a9b812922865bcc4b1870d163d0eee58e82cf8e1e258a0f7d62712c504ae3a2812a82db0d542d8873882571b6cb7492b6802704ac009816d03de01fc37e831503be5bcc6f785a703c71d149868bed1fea0b043d78c2283af187432a416d8256004c0b681ef184d05b6009812b22ba22a48b291ef00265c0c5f6412b8cd25bcc009c013160e01fc5958e851635004e2c1866902da28b40eb81e3204218b4a9b83b907860efc1dd860502520b3c00986e323fa1c04386870f0042229c3fb96a102562c748a1854716b9004e09481e300fe141437e8b1516121aac8a18547090e004c588416d80fe05b45814339a65255720b6c07f0b0619a48fe870f162d04ae37187011166205c45491650f665cec455934b06d21d8c3b08339066e1fa43d6816d0f863f32009c12903ae1b848b694eb115222bc45987b31112205c481812b26960da43e5886b0c4e019c25393030025240e387870d144501b60e3806c8d5b4b8445846ab92063062316c62d0d5a1aaca1d4a6f8b0619a45704a69984e330c7428c7e94c757e45c54a39877e2032511cc8d2286320a4dccad928b6) (q (ReplayFast.packedGroup 6 0x2c1c30a84e3118e190622d80df019a298a271c64d063208fc58386190a62193c32293b70406138c93c8b9316f619045808eed03fa3b0410f84ab1aca3a5a5c9c69b04aa59fa271c203047e2c1c30c85311716193c32293b7056e138c5c990ad216242bc5bd86231cf23d225c9c64107f23bb2271c6d90d323a8427181012cfe096c96085910a2a24e25bdd0ad20fa42bc7649099007609dc208821f28e9298e06e8a629077193c3a9883b056a0ca4acc865b2906280489091e4960f14c4326864f0c8a4edc28296351ff6439c06684b7086a4ce45838ef5062a392c5bd90b320fa42bc7648f49266a03a42098f98960f58d4326864f1ff6033499c84350746037c8738505171619149db86d913ea006c0159601063204dc583851317252c1e18c8b4326462c1a5c9d44b05760e2c78b4b8b971600b40ba4b8ba5c6116a5c2c1e903ce00c25c1c70b046236ea5c0d23b010127864f0815696ff296ca268a4896f741a476890852182432c10e95f296f356641948ac096ef191432793b68413082404641a18dd61d0c29281a120611a5e34b872496b7077c7ca448f8136028424749f593ea4cca5a8cd71187607fc5b14993932611545bb8c3116a2311c10292d113ea00ac27b8a6896a3264c5c188ff189e1c2c5a884552db6312c2f7866b16b649a41dc83c1299a44b25bbc993170623fc627870b16a21154b6d8c4b10160ee41ee8c470bde19ac5ad9268932723fc9c88993019d2d462be857716a2310a193c2c102ce217c413843f064e08ac96843db87b658d2564c59702ce1cac46587ff10ba5654193485f826a059c564885f26892dd6777949496b7076c5894b51a72230ea5a6c0cb01920d620d0c1a11eed2d2e45488a710ba435423540e781ce2cc25a4c49708be436a464c40f11912d1e6a08c21067632f223cc4790e492cd60cb819920612c0658095d8965700649304b159e26116a588c58114a1035694880d5011d2c3606592e496133b0cb568fa0960f3d3472d84131ea12c1666c8ab6960701840338ecc95031a8454040738b9601ca57fc71b28312bee84084a5210d2be69b9921504d92bd6311800295c313e41db8539096a170256ccf211e46103c792900491bb2714138439191ba0e4223ac6d90d9e17d423a4acd86520dec56044758df6276c23a803081a3054c3b280d104252b068cf918a955316249e94aa1a74e454c8a347658df61d9254ec2cb22e12a16234818294ef4cf49054a698b1211543cf4a63a7ce4112511c13505c244f48a349f58cb2196cadd49eba73e4e1a102c5f3291506fe0df8204932304d46ae496b83be2dba4b1d1350305240e2be8b6891eb04d45ac48f1826a2f3246ed259071d2356385870f172d220634488f0814f0ca405341fb8afa22020dec1fb037922062c08bc690d71bbc36b8f9306091ff61a6815506091f2e52783c314a11f0e0f081df14891eb60968a6c8f031e0456481d304e209a4051822b03064d7496647818fd61fcc8e987b7259a060c11580a304d91d96165964c8963033422784b1039d1d860aa81992c924e623aac23509e51ad633586b4819f00fc06786ca8d6b0784a1045038a061acc35a896b0c1d18262f786092e2e220435a92668e83351c1e18d628e7f41b483784131d591c0e2c18d308d6f15dc529469d8ea632b2316c455225a2374949801b23a917fe22781ce8b67235433045a7ae3e04e227ec3570f51124618192fe88a75c14332868b07650f3e2c78925079e114c12e8490890f1d1433d94171f221ce40d187a8889b2354002444388a600c21ebc4f7090d0f5601790f687134e8c5c6407f83da01fa186c66b26390b860b38ec483771d4c19486ca814b06ec052830d05c224bc1b3c7450cf600fc2988ff904020abc1ac430d814a0c341b3838907aa0f5c30f90a9025a56f21ebcc3d17f22b6c54243d598121d9437189af15510e2636f915d114e22c486a887307120f54ae391150e5245ba1ead15d116221cc4549165014a0f54a2d93a715410f566008eea871345744598817014a31141b48c59180633440b38fee86cf0c340dd82e106ce033e22a8589019e13dc2269287270a067c1c4848f015e2e9c1818dca87131a746e587a886cf0c340dd82e10b12033c01f86ca861b06ec170825f0a821d5212fc4db0ea219e4b1186a9017e095c183416f93d6136c3a8858d08aa1b2c896848f00aa02bc132825f0d52229441b816f06050b860dd80a505c21d141c48705014a06ec170867b061a4e8c3a284d90d5222cc40b836716ea2bbca0e430d861a06ec17088ff29fe4e8c38288a922ca0f5c8f786030e8a19ec3798f410e7223b42c9843f15ea27d457b430d91ca0b862d382e127461ada170c1bb05c202942d3830d2a6a0f5405287011166205c45888730c5a110c5cf93a717410f5627893850b262e948b942e18b4e0f5427e80a50b4e0c3438088b3102e22c443988a922ca06eca9a82e10c5a59cc2d942e189b20b8227ec703014a169c18687011166205c45888732a6a13f431694e50b67110c5ce44fd8376180c2c484550b6644b4247805507d617fc27e84868b6702942d981ba8d57164c88945b38d460cac2d945a78dbe1b8c355430d861a06ec05284b98ea20e261958cac861b0c341c483d58e0222a48b293a3179e59cc5c24389a2ba22a4052870b0c061bf40dd83890e7e) (ReplayFast.packedGroup 6 0x46eb3187eb10b6474c9a289092699036640b87b906da4bbc0c140a9994602a4673811b18960cbc06c8d7b09d60da40af8167102220546b8916510e647b4477970a82370f44196811b1b061bd40548ce701b21d1433d8d7b0e72164c1b48ee110290f4608d84191b050b1e2788a68823702a46738335127e2b9a06cc0d9065a02a46738ca3066a4bd46c140d990d2328cb3187eb23a64c5c0af81672c5e35c2054cca307a2312c1ff8d8306821b9c3a980a902362dbc36c82c7065208fc2fb8d71216a5ba46bd8d5f2ce61fac86a87f723a6226439682e32dbe166c06c45f787a2312c054811b07fe360c36c889702d235ec92d8d5e87ff1d4c054832907a2312c1ff8d5f195a5ba46b8816709aa2004899945b15cd135615a934d0bee4c5a1ffc169038e35c208dc3ff1ae20f4462582c70e1e059c08d8d5f09d213546c186e70682226c4008805100e224443088d10bda4d1421f89650cbd13563f180a9056a19ec26a47e38236357c1ff8d7102ce0f446258d7b112e360c41388fd262d046e1ff8d71015235fc19483d118961f4c6bd88971b061d246568d430cd2046a1ffc0a907fe179c6af43ff815235fc51d81bb1a8619a42bf83fe82370f44625811b139117de196822b16f1046e89991ef16dd02a6054811b1a86328c1e88c4b117235fc5f287e31af617dc335889f1b0628ec26b48b99172028c054811b1a86328c2c787530fc635ec1e88c4b07ba124c65681472c6a35c434c88972cfe360c77b912291731f8c6bd83d118962274573489f8afa225c45c89891ae122762be812d12c6516a08dc11b0bef1c3c651411b97ca19b43f18d7b0afa43fc5f283d10bee312a054c91b1afe1b64b8583d11896357c3f18d7b0afa2f942f9889d1a860e8433680a9000639f408c811b27ba25746c1489d8fc635ec2be83d1189628ec26b8d830dce24946b8889d0b2e227c466843f13d524962f9858908aa13dc951491bae160f4462582bf0fc635ec2be8be50cd6567c48d82d51a861fd438b870b0e1a360c47f8d709237160c22e8d5f2e163a0c307c2d529261fcc307850b90ae142a44ec4e9057e44cc4298fe905aa4bb4b2248698a76357a3f1c7e31ae20f446258ae7025a516c3f988570a76451c6af47e397ca0f44625962f2722057c6a192eb2a562b9a3ecc66d111917deaa18b6e87a3328c1e88d430bee2f9433692eb0e1e43fc2fb8be519460b045db45f799460f449758d4315ce04b48f687f30f6e21cc0be815f02ce35c42f38d5f2c5e35ecb0d8a8503950f4665183d1065217dc6b88753195a357cb8581b28bef0f4451d81ba87ff25ac8e643d199460f446bf8be52b3e19ac1ff822b219a057c0b387d91ae10ffe65187e31ae20ffc452814f08aa057c99386d10d92198c44e832d0bed1f8e651857723990f466518a3b0db217cc5dd95cb07a258d40a381d3170a35c4492816712350f4651d83b907ba0f446af970b0fc621a46b84bbb88462f945b78ca303b22eec3918bbd045643340af81671ae211549434bbd96de2f94af587eb10b607642f98a3b25a2053c21f8d710aee059c42f85591abe139c5df4bbb96de328c5f295eb0fd6216c0ec84230be61b6451d8bbb177a08ac968814f087e35c40b3885f0ab2357c273858f177f11b49ca933d0e5d2ef65b78ca303b21b6486681671ae21d4c0634bbb8afa15dc6bd90b51ae12edeaa38b6e87df04c482183ee975b19342014ba5826a33ea5d0c869164915862b0969c8a1f143c1f54b9b812e4b9a5c9c59702f52daea928b6a9717563c5744b6b96d607645f04b07a6ba3f6251fd31523d922569ca81d3285515e642193c688e315e4098891122ca2144238484390a2459480085b18b0216c241ec319040511ce1a08a3e88e30b4c35e94f283f3193432781f90a0a31bc32685050c9e10fc2988d23168633dc3228d1f08e62ecc372963507720e9c41e847101463bd465983351126234439691510ce2164cb3f822b17264b3483c8d02907b20f44219133102e598cafc8d031966179c31e8b0688e333dc2c186e5087e11c425f8b0719660cd45c596631a062e6c44a91509737164c5c9d73702be059c72c8d0c9717459440895f8960f0ad45d044738b0657ac33680a90fe220fc849847283f3074c327864d0c8a07e46368c6f22da22a48b28b01a17e0b5a0fcc1d30a621934327864503f247a43fa88b3160e074c8f491651022348cafc8cb283f3074c298864f0c8a2c04327864d19ee160c3a981d30db247a43f987b703f22e2c8e6866d17660ad4a6b8ba09717160c55b812d0306362c0548d0d17660ca48a641f983a6193c3268cf70b0656640fc8bb2960350ac69091c9107747a4638423d89c608f4298864d0c9e2e2c0f4861903a619149db80a10db2276c41d8b010d323a84876967f04b64b042f095990bc20af45cd8b9305a21fd44598b078e0245745834b9b97362e4e11a8e688ba31744b1b4b01847a2e4c298864d0c9e18643228b0117432de432d908c9603074c9db8b0107f20c747768b9b99663434691976718dd2c0615e81d3256520ee05084e3047a07a44ed864d1716033441d8b00960f1b846904b01819a529c11a831d1fb624e2531c6cd0da63bb41768538847b02841da845b0be6037c06680dd208a4f9c1da845b019a138c2f980a101ba411406f823d0592262cb0044e38142)))) (q (q (ReplayFast.packedGroup 6 0x46ec3bb8f3702b23f74294908100225a1c07340c38192032c06689c51e6603e475a8035027e002c84380c30d9a1b4c1fa863b210a03146fe81190a6e403c0c581b507d2070c736839903e207ac3018619047e41fc23493190f0e0f221f4c0c9019603344e28f33012603e475a803501fe41d431d90850016421c24d83f52896413c784925704921dd413d8275238642248398f7d0cb6420a0dac0ff20ea032406580cd138a3ccc07c8eb507ea18ec842805700b2512c827907f1e12092490b9318827f002c06186d30c7642140da900f0ace1c8c2c488b91e6605e48128f8f01f203fc83a813f00ae0164a25904f04e241fc124846915e504fe06181b5201e22e479981791f1e04640058e59027d06d606180c92ef5039e0739082824f030c36686d3019637f411f8243024d002e005907f0c7642142909081019a03240659025138a3ccc234841e801718ec842800b093a12644139088824f5b34839400b818618ec842800b0a4214948408fdd036a21a475a8fed220e049a0dac43301863ad40ac8f8f02324992093d27521f2403a005d07d018a0334065902513a641d413c88b91e6603e475a803500c2024c06183f501c6148429290811fba06340058793246e0564416944b1f1e5a1c0e181191cce420a061c86911723ccc31d9085036a420406183f5019a032406580c51bfa40942eb89d3088a0fa420f907f0862049c30c9083080617042a68abc883f18ec84280e3119221248dd8fb887d341d4827841f242e36fa093c3a70862175c02d861929da30e4201850f07d224ec29295e5024d111606280cd0186032c0da9081117240944e98f330c76421422e846108d2420c83f83a7088a1ddc805841e888b117406188b91e6618ec8428461210611a483f83a70ac2403c2af80c5019a032c0da9081204a274c83a849900ce37f429185250daa3f7432b81871f964222119c619289506d629080c3819a37f406180112102047621385270a3a3f0a008c0c90196033431d9085210e40944e28f3301f23ad401a80ff20ea0fd408e9083036a1174234801120fe42241d3827b046651d4805944a84674214234907f20ea08fc1248243209e41cc02d8e70836b047484180c90196033431d9085204a2714799809301f23ad403080ff20ea126c1fa81b5048641cc32d908904f6287c7ef859d256a212a0dac0c90196033431d9085204a271479980f91d6a126c1fa80e32f26228208ec63b210a409406480cb019a2714799849b073e18ec842846107ea038c11640c3a10e030c84088b91e66409407c80ff01ce11bc84140e781f23ad407f9075088a18ec842849b07ea038c00884c9108e470c45082430fc5004607f907501f2024c033863b210a126c1fa80e3019a03240628dfd08ba11a432d865720fe41cc1d38ffb04ea00443ea91b70fae1ddc90e8f53083e062c7ee805b201e04744f04011848609d40338233277606d4008904f1cce178c073818b031e403c08e8fdc888b422422288ee8c8f15347fd44458126019c31d908509360fd4071827b099e211443a80bd1992063c83e8647201d107e75a944b083e413a061d0870186111484188ef04f609d43f19088888b18ec842849b1132211c41988ef0c76421413c827b20fa422444884450a9a15447f8900e91330fd431d908501c613242308f3301ea5b5c83a40c3919a18ec842908709360fd407180930a523f74031818f01852246043907e88df3ad401a90750c76421424d83f5019611842379015047e090ca2585f7a7ce41ca061c875018621142a684c908ba11842f4908287eb224431d80cd07ea18c443485f687eb22440668899113e41fc97d861d0a523f741fa88efa0ea03fc81243f587ea233679988b981e640921fac63b210a422413d9087093a038c04983f51ea5227e31d9085082a21a475a48998a42224631d924f10d303e48124827810e42023f1c65b20e51cb634c90888c8f3f7408e93f48c770404812462d8a4a3f722fbceb5210a493c20a92fb20fd08663a186eb29924b7c39d41fb83b250b20e8c29d101e0c820a7c35501c104862b7814f03a2469c0528121225217dc8d2814f03a2469c0528121235a47bc3f8887f1db619248dc41d1829e46b40e882190dce53fca559751068207ec39688cb0ffe5b7c956889a83f752aca7f8671040907460e891a70c8a15bca7f864f128507460a780a5024219248dc87152ea21d5c8d2414f8ade07448948121029e07ec31682192a921f8a316c14f03f615bc0e891290242457436f88a721aa18b42c991510c761d4ca2786468fc74e8c8d3462da9fe52ac2b781d1225204849c291130d8a19c49b787e2829f053c8d3856f03a244a43168120829f53fca55856f03a244a409089e52a9208648ae88a721aa051e0a385f3029e08e451e83e1129d1f8e31d835c8c8f54d48d3462dae9646920e8c5f703a218b48dc91a50c8e3a448d346478c5a46e48d281d10fc622cc8b686468fc7205c90841d18c5a07441949751234a0b040fd91b92a8e1fc43fa887f11663b6c8b691a70c8f1934090462d8fc60744194862d1d260862316d75103f618b48d38647024250ac0ec91a48c5b5d440fd94ab29fe1c540f091e90fe221fc8d2897b0c160ee42f6862c8fc73dfc2fbc03f03f513ae01696bb2286116a227c135025a2ab21ffc12d14a10f462279203270d) (q (ReplayFast.packedGroup 6 0x4240079083093e409404c8035001610b42f295db210e063c06091928147028c061c45d001e420c812846108be3ccc778907e81831a9c34c813e81473c0c842400fa04a028c799800f095611ec21b8d64801f4214007907f006a030c3b9971501823ad2061c00f20fe208c3ca8fb902964202060c0c30147003c83f800d1f1e028c060908123b6421407484691f72126420781792376403c42482db040d0306051800b030d028e0518093001a3e3c01a800b1d6a03940bc900f018212cc1d685210a523b9c8438fdd04e604240c7919309523a5484440c19d6a003c83f800d1f1e00d484081fd17021dcc411879525b6030457d890b0c59003e08a800f1e65062e91f8080829714848438117801a3e3c01a8529031504560059728801f10c40068f8f006a003c08b85210a52421c7ee818f1216441c3bc8f370229003e0079085095611dc6b29024801f003c08ac1151d69003e0068f8f204a00441d39081029603a401a800d1f1e00f4040877d109a12643b9882307ee003c0d48fdd03361494843851f00ce024c050800b2c16070c25b80e1010a09cc05e907c8387420424c8035001a3e3c01e80e901021dcc03380932112070c83e82870179070e01a800d1f1e00f407480810efa21343bb8dfd245e4b4c83a8613099e3f2c201859d157106a601a8fed220e126493a88d7201e421c9238560829712fc08a924e822f148484381a9081a12cc9db800b029617a42a68117210a1394322853b07c9045e0068f8f006a002c24d85291fba370426381b5022d052e20684b3001611dc23f90851e6603a424d81b51fba5db40a541b5812600347c78035001604240c7919304e63b9c81241a98a4210340068f8f201e06a423f81791e6506a69db85e91cb219141f2418bad163f720c3c429011d05deb8a923116910036728800c829714a4927413fa11209ec83a4139897a0382006c00d0275049e32a86a70465045e99c8f32813f3ee402084690b4d003629e809f210a003429f8116801b027c842851720fe0034280803500162ac4b328eb500765c543b987750f2a207409c83c7079a420400786030806148455c8529210e16740a58fdc801b002c20784152102003475a41178a2e41fc094803508ca11a42338f33146a3ad420a9537156d027e01a800b013e145c08b853d25861394aed90871e0e10e40fe8f051f69045e04f800b095614f4272409f88ba140401a800b1bfa10e428b8eb520fe00ec812809f210207f409c88210efa3cdc0408f3301d64c4c83a409f8a22108425681ab1d6606b40cb82030eaa442c98096cd2c4500d604f8f3302323ad40728061012600d48429025001617940d5928f030a065c83e8117081a1084216908115f641fc1cd83f7237646fc143827921121a8483a411782323ad4812800b006a42142f281ab032a3f740ac8f8f032e06b4759809f1e6637f4ab4845d040627cc1c59075022e22846df82430bee413a08bd025001600d484285e50356065c83e8dfd035a046475a81951fba05647c789f3071641d413c928f210e061404f8f3301ca0184049877f10ea12a4396409f806a4214812800b1f124a4475a8061006a4214781907f204a06140c98199032e0654807908720fa3f7404a81591f1e4c4c29a907508ba11ec075827921060e74250878b0c6900d604f803525223ad201ac035204a002c08b85df0355045e01a809f204a065c0ca81171fba06b40ac8395261e3e3a01ac00b204a049c08b80350351045e04f9291204a06547ee8eb502b239447c74035824e170c08b90810932027c25f9025001637f40d2813f1d6a493c07681770cee3c6c22e8055099241fc01a884882ef37f40059025024e06942ea413f8baa1da2093c09f2522409400581ab032a3f740cb81ad013e3ad40ac8f8f0406460208bc09f2522027c25f90251bfa3ad409381171f1e0144213813f276e1bdc2fc95b0827f014429a928b0915045e08b8eb4824f28447c7811782b203e62948fdc813f045c07c8fdd013e41fc75a815914223e3a08bc09f20fe0456005843481f33ccc812819501f2463c7c7960b002103e679980f91f1e1d94812931b002103e604f907f00b2446204fc00b013e103420a808f1d69027e7998469077212fc8128119022a03e4917809e81f3409407c846901d2045c11f97932631045e812922f20fa03e475a806108d203a4a6984cb108a213408b81a5070a03e407480931bfa26a40939089050e21d405e818d0312421c7ee900f0b5205da093c5df0d3d045e81294d3070a37f4917907d1d6a018404992592dfe0614807879302f20a1c7c7908913e61a7a04fd07d013a027c050900f20e6123418f899e822b046475a90751e6604542348783106a21244508feb04864224839865b2f5e420a08ad0751d6a11a404991bb0eee3c24a2581271f1e015c09b8f8f00c200b408a81171fba403c0c38a1f21123a547dc9080824f05647ee8fb90a52420208cc00b284903e624e849b2112281484340e7801610d483f8529087a47741b59081146a413c83a8f330492188a061d2911e6500d68dd92da8017409406680c90196271407f8f3320ea049c005401182f2403a005c00b0f06032406580cd138a3ccc07c8eb5006a04fc31d908501c64c647be80ab20fe420c22e8ffa8017030c7c780c9019603344e28f3301f23ad4005908707ea) (ReplayFast.packedGroup 6 0x4e1cae293e90d3208fc0f481c3011a06920e1c67d0c8a1b644329753023906961ad929f16f505ce2f9819d0c3619140df86d9034a1a64b3f938702e6138c7d885dc82e71b642c2914d2c5e05cc891933d206506962f9819d0c361d440d28585120a05cc99e41a58be61d44b18819d0c3619340e180dd034a0c647e295c5118e116a0e1c5f3033a186c3a88645037e2394ba1836309c64e1cae2867d055a0c0a0cec53b0c3206741d186d92c0227d401f85330b9e06741d186192c0227d401f85f30c9e4814472864d0dba19149a78505254e070c34d87bd056a4e1c7fd80dd15f207e424a831d298d070e36c819d07461864b0089f5007e14cc2f9864f240a239432686dd0ea24d3cb1885050c8a4a9c1388e4d1de20154a5783a9092a070cab1939905da531c58241c381920d8c41e83191c963e920cec6190c9a193c32286d9044e14ec8a6962f2c024494095803f263605c42d6819d22a906d60e98012835f1becb0b41a9962646d45ac419badaa2bac0f08b0e8317537c5b681d917c5003e3e1800e830f264c61d4179892a466a037c06f202505de0b3916f1f9a4d142ca859906d20db4198824d266105ce36c8854829b13a45a5414b94121c14196891f1161051e02893ce82330d546d687a8822f0d543a286a909fa3fca08ac1ff001503e678289cc81cf58348cb89d681871b3c30b8518818316349c940bb9daa087c85040a3934e3b5201ac03501ce354a01ac0bb19fa028c01a8cc70c92355406080c316aa0d540ef80a30dde27ec7c88c83065a47a45ba916524da20448b084868183028c5aa8cfd006a331c3248d5503be04846ac870b1ce6349c64195ad20b608ac0af8167114a352201ac0a30c92028c3a780c3006a2f1c194831116aa0ad47e280c104d227049a840c396aa00d45e380a3185603e4194874f018657fc0738d5303be0ad4060826904e25ae43298cfd146a3a9c03e8ac481f3028c32480e71aa630ac5aa80f923ee1fe207cccc718562d546aa8a211905039e32680a28187192405140c19aaa028c0608393072e0cb41888ac518561ba4aff82bf05c633cc3fc40c181460304188917b01762b14051831116aa270467e807d0eca4f540968e6e818330ac75c95ff001643ec05dc653014702ec0518d528177355c05d850503a60204a0e8c2a8177355c0408c2b006a2f1c05d8d590dc627ec38088a9114e1ffc86a8147190635240b3889a8177355c0408c2b0dc600d45e380a31aa61b6464180bb283a1c040e988a90ffe3a1466391110b1235240b38999269902ee0518d53010230ac6ab806980d21412051cd57014a02066ab8081198e320c0518671017619ec6ac40bb866a0d72051cd570102331c64180a31ab202ec6a980c1045652646aa86e107562d52060cd570102331c64180a31ab202ec6a986f513f603043348d2706aa5614243832d053a4312060cd570102331c64180a31ab202ec6a996f316a902ee37a967f045602ec9c3843f2cfe08ac2f986d9006a2f1c4fd8121040a243c8518d4913b6059c36a934d09ce5d8205dc50503a647a43f5958523a6048a051cbff190502066418d570ce635648ae88a922ca53548f64043832e5bc201acc83047e00d45aa82c12a8e1fc443f86490c9a54046aa40359aae4e8c6a986451aaa1b8438088a922ca57ac5aa40118c922c22007ca6b03b2295a006cf871f3a0884737400b8016103408c8eb50086003c841803508421074842907f01da5c543be884d0811002e08c8eb50086003c8418099001a3e3c01a800b20fe004484384a10102105484285291fba04240c780c10d4e464c075907481030044843800b20fe00347c781191d6a010c01a8117220e1de4b8a95ed210a03ac353907480231484021400b801a3e3c08c8eb500c2010c812800f2106026401a800b010e42242518011210a03b42908529210e3f7408b8109031e1e5c3cc93cd12fa2e6c8e1827304f641f4839907506f60aec11f82591efa3cca008c04301f2002c021971b1e6612b40079083010e422425181191d6a409400890870bb60452008c1191d6a03940068f8f036a0042021c043210240940079083001a3e3c01a80a3210a020487a8eb5249e00dc076818a8103028c84280430b86039c0519085001e420c840849f1d6a493c04040a3a04a17948128043032a002c0d54081a04a003c841800d1f1e00d401b80ed02ee020483f877d109a132422e84611de23cca021d081001e420c1cf849f0146052c007908321023f7405180c32d0e10341cf849f017600347c7810900ce409404c80350016242c0a688d724ea5c640c282d9210e403c83e9279209e010c22388350eba06e483988e723ce16ec0b940c3801e420c1cf849f131a209205dcfdd2102003c841800d1f1e00d475a8037018602ecb4340c3818600347c78eb501463f74084800f210642041cf849f204a00d4206924f0bca045484388d7029726343cb4115801a3e3c0849025001e420c04c8035001637f409f84850906030479980e5232646540c6900f20fa0dfc0d740c3801a3e3c75a8fdd001e420c840849f006a030c83f40a3801a3e3c7ee800f2106420424f803508ba028c83f84631e6639e475a80c383fa011496d80bb905220b4883877d0176242a051cfdd0186421422e9081204a028c799811521e23ad209fc5db2bb50456072800d1f1e))) (q (ReplayFast.packedGroup 6 0x1d3c22c8a5d0dd611ec5228329155232b45298a5107ea292223dca49086a295c237c1e10cd6473222cc43514ae11bc522800f0cd61162237c46714b62aa452983292e020304528979914aa13a42cb89471491119e21a8a5708ce2974385915d2a6a22a4522884306521a745284467886a295c232c673014911668e68a4880df10d452b81c70cf6294ca6484e90b2601ba21ac64d14b610e438288a922ca10d452d8a4916fe4d7c226c1d30252172c28244358dc229642f88435040d11161ee853d1ced10e652d94e514a110d62aa8a48885b008c529419383261dea04fc40f013d10a6a1784d6884304bc55040d381a6113220fc1970ec106ee90d81ba87031b241c0441d8cda4d6a20dc4f108b1011601b8044800f03dc003413f820204fa000d65100010016345800484df1bdc13742af85360aba092ca7d02490e06361838087eb04d42748167128e28dc91340d981b22162125c57d0492092ca9e43e9825a54b213fc27f16520fd45a28a4d025a0fa21fbc12f205509fe085854307ee2ce409a83f5168a042c0108b3d149a2a8459d827f08362aa459b866907cd106e578866d0cd62cdc49283c687ef14fc08543f5975a042a1f4cff716310f9e32683c68217042c5a181b51686042c59b972f078e2c648f4942b0fd62d141e8d1d30245042e1e88b4302162d148ae8b291cc62c62085c10b167a05cc201410b8b862cf45a18b29125a24c41f3864516821b8408543e788062d1436f8b3d165224b4498810a87a32d0c1f38b45080619145a086e129ca1c0459c88a9114e163c1ee916507a10f9e5a186df22ba22a4453916507ce0f1ca728b390b1e0f741e8cb1922be0f421f3cb4322ba229c86a875327462bc419482b507ce2cf449986cb0b6a2cea1f3c60309b6423c50043e183a603621e8d1e9144a074c2f68206879b34f469143c9878e29d43268645182e3134b2f8bea878f31ac2fe83c7195e0cd449f8ab2878f0f1c1e683c923d21fac2fe90d50fe621cc1f083e718261fdc1e843e78bfa0c442a181ed29663444101832d0b9a25a49f943e1879a0f248f487eb0fee0f84188853f1d3204ec7c343e1879a17f460983d1967e11cc3248d1887930f242fe83d118260d040e98f0b04564b34400913328b62aca1e8c1d306222cfc32481d9175e0ad477a8f0b146a4d421e6c5fd1a3647e40968ab2879355bc5d743c78bfa0f1c65783cd17fe346a1e3c56f078e0ca489483c70ea61c541e48d1a878f17f45d783c7079b160429f8cfe879317f419480210dbe47fc8fc8e990aee3b8a1e3cd1b2ade50aa1ded5ab188503561fc80d4814f0c4405343b19e0a00fc3a2867b1f223fe415789cd090d0eae36c87450be619ec1f343a986ae27321d3cf9129b6121a1d1c69909250e7691e8eaa872f1b643a2867b148e55249c3847908fa05b49f49634870b17ccae283b50c810dfe2f9801d07c6425c8bb963527ce1a4406f845a8247291c11581230a610c7e37986db1c760996ba98978844f01cc11386531935089e113864b00e5089e64c86e100e609943278227192d0b6e3848faa80e70c7c039828f824250e401a4073851e31a416d8c9b16420dfc64c86e10dfe22c43d2838503a601cc094952115210e1616d8c9b06fe326437082658dfe22a48b2826486ff191414740018b1e000218fcc9b05b71934147ca9105b6326c1478c590e0a22a4459881711621e948b2836d23c62c82147c2db193631a464b80a5051e1d4c1bf8b91065219cc64e915d11522144656831e86ff54d445f8c9d11523a4c37f86e119310c7e01a8121078251f216dc64918d2325c5908c990a7e17bc01a83c1026a0b7a156c3bf0cd2077c8d491ee851f31a464b8c77077e19a459081df0c22220c3fa8265a20a0b5a113c1df1641008e2d58fa3044e16ac2c285410045089e2a0822684b30c7491a4045807a011472e42579ada077c5b1424daa460a3a121cae30467077c52d4207a72a1412102c8930e2d07f6a1c8aac83f30ef433a41a5a602106c0d241c39d7e42541109054834b0ec430d419da14241ac1108ed482e71d440b984db034a1aa42c686d90e4a0674ba181e3025506960e1819d02e6163436c838b0be61d4426d9631227106760ce85f30ea205cc36c858d0e4a0694132919101ea186c1f080b0834b05cc72984db0ea217ccb18858d2e860f440d285af01c1070e36c81730b1a1d4439285f304ae1efa0dfc4a70c4228520d2c19d05720adc0b986d9148506760b98e5309b61d442f996310db2163439297432d3606742d78c0719c106760b986d90b1a1d4439285f3033a4e54327829109b6186c23f8e532c6219943a882e70a465b320cec1730ea2394c36c858d0e4a186468e826700a65dc208dc167023505ce2f986d90ea21914327819d0c3606fc0b986fb044e0694b3f938727d24edcb4d8dc72d863bcc36a89d104790696327864d0c8a05cc113915702ea067429d85f31cfa186cba186d90d321a6c0d28865226e17a4ab1803f0cca14cc91081c3063a177c49c41c38ea2078c1c982e9034d06962f9819d0d3619fc33e864f11ca1d443228173044e455c37d861b037e5d0c36c81a52d86196c22d8ef30daa0ed4070823d007e579c56682e9072d06962f9861b2e8657141db8b8482e717cc0ce861b0c8a06fc472864d0c9e1b640b9812b062a0d6c8a684e30cca) (q (ReplayFast.packedGroup 6 0x97433d80430d3219c4071839903a649f48ee81050ace06b41ea83650c06000c00a814d05a243343fa88b302ce1c1456a40038082000c7408ed71d6e3b7c76e88c31d15000e91d80450156000c7a28f0d1e6a056492440458efe1e1440c87e9008a0a9c85290a7092e111a153c21f0555011683b928d2115010602083cb05f2207c20a82a70f0602ac79d40418082011400142f98796206c40f88190f0602ac7308fbd1cbd0a9e01d84150796207c41087830efa02ac0018f111e8e05648e34043847e0be417493730086002c1b289d90bc2159c7a7925307fa011413b82a70fca470c0558f4b2366396a045c5731cb2158416482cb00620f3c0e9853b0da20af427786db01920554ad9808b294e09bc29f83a5075a0ebc38d859506ae5bba2cac6650456197c33895690e064acc2ca8599002a31f456d8d348b3302a4372814d15ba2b2456a45959a8e0054574456783fa157c00a856719f249bc67845738ac20b2c16486d10df613bc36d809d006215cc0cf81552b6609bc29e83a5228604922b9c561059605c22b3c705022222a48b2883a8ac314fc29e8a79131617cc32a455f9a1a07f456d8c6e84b312547b9415382a60b2c01586fb04b25e3a1cbc019005648ca0dfc397037e035a1d5c21b0abd06fe78281c71ff659c206bc3972e86035cb1a81c70be655740b682550709053e292830e81af1584ba183970c9e291c0a78101020603f407186450e8a1bd436c94150a6217cc8ab81c7075619ec06b960705d24b4c326800b037e4a5c08541bfa05e2c0c10f82771d12369c7668ed5012a06fa2b0c6451e0a193c2058b770bea158434c865e8ac31d14ba186450c9e3c14205802f003a08542fa861b03d636b44e6816c8abf2d8c5d08b58872f19cc095839689a71c5c8a587f505820b5c59281d917290c362f7830c818b032406580c50572134c0b64395852a1aa2021c39500862bfa09cc199027115563428fa08a6f1fcc43982628a470fac02a82708a230f041f3406580ca5b02287d1ed22922dca286c12d2e61142e15a81ec89fb15fc0ef86690786183a271c5f90c6217a432f44d7a5224aa413844cf93ce4c0484641c184e201340e044cb8ce21982264cec727a9130e36b88550bbe3f1225bd1ed044d128e34280e10e760a34354421ba096086c110821f1f0512767b38e65043e3da223ac22120c9119e7cd8ed084331a6c7d0828d043108d611a840a888b1c24a2543ef87820fba21ad1e9044d064e7ed819287af17bc35a414d80d204cc3268a930ca607f429f846680d30f5c0fe8069116221cc0a68a8b086a2a4c0b995d3044d0f5e21a864f152501a60348a9922ba2a5a0a6c435152617cc2228a8d00d22a6454b915d08ea089c0a683d7151d11d621a81731525111621a8a93152e01a454c83dd0a7613bc2c7822722ba229c45890d510e628f4b1a8a8f0ae2165cb7285c50ce212fcb3f9221092510d60348a99152e4574458887311521c2c475953514be210c54684350a76089c06793a7151d10d61678a8a80d32a5c0348a93086a11120a7cf051b5a053a222d3a314be00fc37988eb2e5e2a2c1d8892f040101a654b9271152e11d4034817314e20afc371844529ca2a32222d163088901a623a8a7100d22a5a23aca9708ea2a3c0118227093a2a2c282857b03a6128c52f866d26b1128e011803f0e8a5ba42d0449d88ea23fc547447590261bcc475835508ea10a41d38a8688eb2a5c4758645152a1b8438088a922ca05cc11385710e8a1c342a68a8b0a0a074c3ec8a5f007e19cc0f381e9289e0c7423a859108fb0b4415e898a88f717bc8f781df28bd119e54683c10b020f9e09a835f83be0b5c16f850b0fe507f623d83e7156e0d7c1e385f302e6119c103812103f9119e1f38ab703a60fe4233847d07ce0c7455b813315360d7c1e3867b148e1914ac29387282a2ad419693b70016028c370821f0ed511f623d83e7156e0d7c1e385f30ce62ae4544942b23f2074c103844e88f704cc1f3835f078e29d418c864524ba045455a43e787ce0d7e1af8a610cd6078401088c5151220344a685830aee0ee45568aab10162aba1afc60308062ae41af8ab715125c0c099435f88f62a6c194860308062ae4501856f02662a240ef91cd0cd22aac1af80c103762ab45588a23155d11ee21a860308062ae454482c12c8d119e55c942b151110e687291cd0e2e0a740e988072c4209a221ac1df026510b61948cac87ff19a42bd892287eb21ec0ef91c4825f04bc1ff413380de14fc216406f80de2c4421a8a5700de1c5452d83f514ba04cc52c89d514910fd603783f5004615f452a442d962201ba1fac6b700dd0bde0378a51024215cc216413394b601bc38a843514ae28b40e9801300de296c0998a510bf2143435b413380de14042bf85730242293c9c88a5280df04cc037843514ae0bdc3e58a51149e19a43248a592f32182217bc53f0267296c21a8a5700de0bdc527406f949201bc52d87ed07ea292c0378a5b0e0a22cc40b88b110e610e4233871b063a2384099853d04fe3d7c23d8a55035a445c1b4916f06da3a5c26384c3032209e48c1447b8e3a1c64183443980de10e2233c06f14b610d452b93a3148a539485b8a5088b319ac462406f80de150c52a406f80de0fd452e8a4b0a7e5e647fb8a4880df194c29f827f00de29421fac46714b6) (ReplayFast.packedGroup 6 0x5c405c8f14820719341948aa90e123f1410181c5032e040c4f68ef4820702540498ec704ba05c478a40a1945615f40488a410e160254049810312da043438b88a31dfa1ee43f08841140e060405091bc821b25b4336866b13e224945184103814e179c50340a7812a024c7ec809f8f62474c7cb89b481230254049809f012226d47cb8803100a1f7c41f87b70afa3f640c08a070252450c05086db0b0e44444b640a18772026404980971df628c420e83dd13e1024604880a1014e24dc4b940a78122025404980971f2e200c40287df0f6e3bec1f4864d12190286049889d11d23e5c40091332a862382048c0950122161c9e988e312a64ffc1f440918afa025404980a1030202443da40a1825a04d447d409190a644cc048914905a61af4283897f014e258204fc091012a024c515809f12ce029c554898713d2160c7c58906813f027c04a8097219a089a04fc1d91281026e8bf838c80831b6c2a5403d869617ea012c0250a7606b2012c003062a0092018c02703e1009601e8025002e14f4001809f0a7600c41e39019013602943348f00806314f4a8c853b01423c7400b8003007e08fc08184ab09ca03f40209297016609c41d693b700ae0e5c0184103820640fa04fc0251e3a00f400b853d000608fc81e809f207e118404d8103820640ec3118d672071040e81f80e90126040c81c923926321dfcb3285290a420dacad08fd3208240bc81b806311ed040e1d29516813f00f401f86db0a2a4b0204dc3c7014a33da01ec025002e14f400184ef0a7606b418d8f731e3a040c81d810d207a09bc01e85870f3d00f6001853d002e14ec18d81ad1ee6009478e81032076043481e826f073e127c01e823f0a02026c81c809f207e03a423080ab0efe2064223409f863606b4ab48b0d085e055c1b0865c81373c7404f903f2ad2026a137c31b035a1404b5d903908c6027c81f9569161a0d8481b8b47014a04b455f410d800614ec0d6831b004a040c81d8f1d0a7a1404137810d005a5aec31e9039013e40fa086c0030a7a14ec13781ad06360094081903b1e3a13bc28082990a3240e404f903f248203f494b810c85334af44fc90e7009e4824086426f887e14ec18d81ad0b0e4a948a183fb07724af44fc8e67009e004ca388b0515c62b7455f86690855040e29d81ad002e14f4001823f0a52148408184b30bd24edc2758a7922864af416641039fa641040c78f7302123c74049903d094209bc96180e30206568407e902f206e51c413c919284df40f47e99041031e3dcc08480631e3a00f449c903f01d20a64230827301561e0c3cc815104de252c81b426f868a0cdc661409ba1b224e2012ce79002e14f40018025025214d42d1809b0a2e48e41e380a504dd026e0018316804b000c18b853b002e14f40018e79035a009404d83c7014a2c1204dd239252e03dc9614025835a39e404d96bb257a3c0c02a933900620324ad083a502ae51c40fe80251d5d09be6598d232542305a00bc6db00060d9c004c6db0006099429f853d007e1d243288cad2dd2116c476800906fe1952004c6db00060994328803f0e925ba4656845b25d2005c01f80090f8e1d2465696e9004e1944001845b006223b4137853b09de1b6c74f97c3023e0c7a137c2b3270e07c413880f702d9005e01f80090a7e1bcc00183190f55002600b8008847b22f413441c5856a2b047e240b3a44609c2013c02f016500260139743001102ce30080b2827307c40e280b38472010a045c2b516f1017639f8ead082a41c2020d239252e2c34456400983e250fa001c5610596000c0048136802b028422140098006015c028803f04e21b6c35285150e49000e2b082cb05921b4437d803f0006005466e91432dd2541400493f6802b00542b086d109de000c18085e90cbe007474a40158ac2000c368909709de0c0400e853f0082010c00a825500b6146429e871b12525a6c22d40158ac21b44001801d09de0c040208043046e14fc00b853b002600540568e7900aa14f42af80450cbe577c37d8eed05da14e409c8e56808b5a7431e8a62808719848118664802b000c01f8271002a144c29e976b00b9005629d803f0db64dbc0d6800309de146402783010ac2004c29f80410a7a157c368801d007e0054b4e863d29820bb490440418ac2000c00b82cb05921b4437d803f0b0e33747ae914308ae541400489cd04e10056020865e8007158416482cb000600544fc853d042214fc49440418db6144c34b40158ac20b24165803f000650fc018853d09e6084429d86d109de1b6c8a185190e3614fc009855f002a0234020804304de1952021c15505f60bb41c84041835a0c7432a8407252d0056009855f007e4a6c1658175059250fc01886d10a4214941db865b0df6005439d96f50ca900561db84b515c21744706819901662b62001c5610da25d6429e85610da20b24165853b0df600fc36d8031079e000c20d80150a4214941db84b500820fe406b8ae10ba245140cc804305d608f2021ceed28e207f2020c2c903e100562b082c905960052001c56105920b2c0018015869e07c2001c56100060bf417d82c9059600c41e785731cb21b4429483b7047a07c2001c08b0ae639642b082c9059600c41e781d30a761b4415e86fb007e13bc11f85010a7214fc1d283ad075e101425d865f0cca038c338822b04aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc21981d914da0ad4785941528960c640018a11092a086a050c0a1048602840e9809f17b1028603480a114da01bc8f487f10fd61fd443f885b016e1154b6d80a91db6249457140b78e1e29b404f8add15aa15c405c8b8b016e2b2c38b866b15c6059c2f98557272a10fcae240b9812610a455340b7813e2b741708ae88143027c56e8093154e1d4c48b83290d961c4c6568ad515d22b2c0a691e90fd6216c170409f81262a9c0b98ae3013e136c050806f029a47a43f8887f0fbe029c53687d302de2b2c56a84950365029e3358edb0152588c33c822b04a22802050c1730485027e0b98ae3157e19a4037814d03be47a43f8887f28f202a43258a3903f9024e0348093013e568c55f80a115c619a411991cc8143024c56a80a10be6024c56a836502ce029c0e9963507b607f40b98645269e06b418e9655254e4822053d05b219a3aa457440a182362b2a04fc09f15d219ec053814d0582024c56a816701420a744078322814f0cb4ac28a828143024c56a814d02ce0d9448b811725b2230204fc14d01263f9456a4099863a026204dc3d10fd5025e1ee880a8127024c0e38ae8812b1c3c1608a250d7e1dc43f5860723d1024e0348a5b066a0b0486b8a6d012a2afc1b2831d0e4e024c1b2816f0131025619a82c121ae29b41b2831d012a19a45718173012e026609d81ad04b1025e19a872706ca024a04ac3350582435c53680970afe025436d8aca812f1c2c10240958af62b7401f914c8127000c29d835b063602460d6903680bb15f42ce85c6800f028404f87ff0fb6001c04980971f2e01744a98efb013617cc048820680bb029c04f87ff00ba074c04a809b07ba58d204ac09f014e01743ff8f97016d017622e87ff1f2e001c280885d22ca21ec04a809905ae0b4409486bb0d7a1ac402e809b0c1a437c1dc8715101615644d240a78ffe3e5c04f9165133a029c4a980b9297e000c4b940b98ffe3e5c00381d30a0a026c05bc1df124d029e3ff87db000e024c04b8efb014e026c0e980b18be6081a053c093012e5dd2050c8a90e0a001a04fc7ff01ea1ecc050409b9f2e26aa048c95310ba45943ed80950132024c04b81d304a60b4438a866d0d7a26742ac95c508aa269202ec99d0002268a003c0070136027c053896726961ed43d188e3025a2474a90865312b1001e04f864d000e07840ec8944800f027c0c08649013607b404f80990126025c4c780071e523cbca0a8f270cb63cc43108f2d0ca64eda003c09b03da024404a8099012e1da40588007201a415c0a38193282a5d7c82988e101ce3ac2003c09b0ed2001c02e40b18ca6027a02ec093012e0df49db805d11e60f1c0968ef88137027c29f80b7013e026c3a186eb0162024405c89f711f62b6c4d140b98172283c4df8471120102de05880b7020615dc2c089f68207152404f40b7813e152404a809926921ec442d91d3016e4d1407acf97134502de0588f971349026e05880950132024c04d8a1d016e040c50540b78a7e027a04dc0b70162027c04d81730162024404a809701ea26fc50989a5064a20048999495127903d604f874d01623e0436b80950132024c07a8171007e1c942c5810313f905c62bb809501264abc3dc817e81eb05c443187b9007e02540498fd901e905c604a8099268a00fc07ac09f0e9a1b5c39280c10b16278a05bc0b101224d2c3d8857d016d02c607a8171016226da0b8c0b10046089c04f853f013e1d0c37580b10122265c4d1847111d102c607a809f280205c40588549145d02c60588023025a241a0b8d401012a024c0e6802302e200d20e6c0f5012a024c0b88a0a81eb024407a803f013e0254049874b2dd226f44cb8171960e3e5a07ac0f50e16025404b857d26961ec43dc91d3064a05c44ce92af13560606326809e82e300fc04f8589225103d604f8091012a024c07a89c3132e3e5c40287b71fb215244de40f5813e03d42a1822681eb025404b8335064a2004899893f01ea05cc48340f5921a52544a080a78a86027e0538a2b013e4d2a053c0a70a76281a073c0f501cd04360e6960e820f068c5d340b7812a025c8e980b7137e287419289a4816f474c42d80950132025c7e7855926ea26da048c0910a8602da050c095014102de083896d0122024c04b89b51f2e200c3ef8efb016d041e04887d3014e281a081d34510c61ee47ec40b782e628c2050c0931fb102460508091016e24540508091016e286456d89b4816f02dc05c81030a7e23ea081c0b90a8a15c404c80950206155c2ac86bd0d5e1ae42738fcf0b261d3c36b853f0dda282c31589552062268c4bf832d0a9e1fe417281430a7249ec34482650815040e04a88630f720fa205cc1351f6502de480853f13ee04c44d280b1a71e3e5a050c0911456026e507853f006a241c0988fb2812302440508653020619343a786d70e121924383898f226e026c22a8423016e02c434c912d00aa5d6a058c867291602c4367801914d102de04c8093012e3cfc7b08f9f0d323d5479c409b812a024c05c809b016e041c78a84ff0d9e479c2b1931b0cbe1a6c1c64107ad9a0ac45868394816f024c04b8f3c813719dc795809b016d02e604a8093012e02e479e92cf202102e67cf80b901b60d3467496cc81733e7c04a8093017256bc0838ce902e24244b668f15000e58c205cc09501265b1c89784ff0036) (q (ReplayFast.packedGroup 6 0xbdc282864d0131007e32682f7062a05cc322864f024e58d400f976f146a3ff2093d4150f8a085c76791c12c11007e32781730a0a1934322963500160ef409383b9003e005c0d44127801602a40ff8127182e30942628466803f14140b9864d2a1a19141de864f05ee2c4c59995f116e20cec00f42f9a3d2369217bc2fb05ee0be419481730db24dbc001859085f70ad41868a0105f6484c057865b1dea186424642fb8ea60bdc90d864f085a0c5c0b9803d05f50c5e15a830d0cfa2802186c2b50ea61a6418b830d29064e1a186c64f02e647941868fc4862f1a643a983290db211e49c3430d8d32193c17b82f902e61b648f2959905e60ba458a938685ef193417b883c85fb040c5b142f78ea61b64194872505fa423432782f702e64e1c8bf924085fb193418c82f705fa0a541018fc5032e0d8a184ca351de90bf617b82b506523c2c13682fd294e45fc5bc42fd856a1b64194826d0ea61c9424092d085f743ec10142f98c9e179c32681730a950bde0e3921b0f8e005c0b986d9222224ac2c842ed8ea60ca436c80131dea1c94244963485d71bd40a542e583c21162171ca9f18aa0b041728ccd05c6192c66586e1058a47c2171c2e316590b965968c550ca60b8e2208ca885c316fc7c696ee852759c41da867b148e1d143798531037e5a7c1498429249901961a886871d75001e0038064859f001c96342cd800e3c3a0fac00703e902f600380bc8567001c50f42ab800e48da087c007021d0a9e0038fe2854b001c3c4429f800e1d6a14cc007243909be00391be84cb001c8f94259800e1d8a129c0070ebd094600390e2848b001c2764243a8e201ba119c25f0ca9081610281df04fd081629d820522ba22a42278ebc840b180c2018d05026254c20fcc83b28562e220f8cb99176a57e45c441b582e619520b7d2cb044d021609a882b05a901167e282b5010a239c84684d915810046301801103da546c0b78727008a0044b0c8a81232e583400087430dd606d438484a301f60e720dac16f0a4215d20b7c0112a3605bc0da866b144e220c3fa82d703a314fc22841b58022299c384872700222bdca8d860303da000403e8eab1382407a0b7c649008a00443018cd517aa07840f68b61053e412208bc3f11f4501160228b3506a63e8434d8116808b0044184816f1e0a01120b7c2b90dd6004436b816d09ba4ada08bc70907190116349816b0aa90046375942f002219ec7c881a3299100460088f05008903e63848eec808b1bac4e68487139a1d0c37586d701961a1c2518fa1052600fc76c826c802301143848010808b011407bc7090985026e51a81c0808b005c01f8591225100463938001081a1bac30186d70c92026c3538699299214842e99683095e139429f803f0a4a146c07b83e5002209c41c0898307aa011432f409b8e4e026c6d6853f0a86004204dd42f01f205b2008c0f50dd604843a18011006a30a4662891122ca47bc5a94011800200441e0812128fa0fbc42c81df0fea4eac585401181ea29ec324870900222b4c08a82f6800303d400081170806194c6b6816f0ca607342a08121285e192c054867b0e8a49dc78285311ff206d40b68d0901350736a1780c50f8d05be08b84030ca635b42a386531ad250bc3258b6303be05bc66b809b0dea0d54649927723d20ffc8b28d3510220e9a04dc297013505be3298b6303be50bc32580a9261619cc5eb887902dd06d650d89cd17ae0c345b1419390fe51e45b141178c9e2eb4686409b81522d8c18a81151875000637e80010136045c3228d0b0dc2064c085916d114e1fdc3398c0f057e07fc171832d1079064e04d86451a161b8437e8bab0e02042c45481d922ca47a463341178002193c04dc40308ca539429e8d4a8003000408b840318ce141416081d301360b4208bc1170326193c6474193836a570a08bc193197219a496e8c57022e547432591ff0dc233520c9c193059e31d20c9c2c1014a1bd41aa942f1f220ce41968d09045607440b64117854a1c044549165036a47a2000c001080614f40c98c8f0c9632443708117028d064e160817f29ca2d4c32581df0f5e35320c0d4e5178905fea728d4a800305fc3278c670c8a0b04a728d0b19f61b848b1800082ff193c5d58cab0c8a342c37088ab053e09fa0b8c1ed002505bea5f920e828f1c04454916523d20476a728c80822f077c58f4103a9ca2d4a07ac10301ea35d2081c10329ca3542081c1030a7a343a081cb65020635d438288a922ca04746b781df022d04760818d75023a53940588d50823b040c6ba8705115245940e98117a3d23252081c6490c9a35bc5b281df15ae19346b78b651ae654ec3f8887f19760f0408140f58c9a35bc07a81038a7e354207ec65b091903d628080f5245603f207ac50101e903f65b286531a1e0f041af813115ad03d66a88135245635d449082892a6e1c0438880e7908622a205cc9810f1e091482c40b381663a1a050c4af1361027e98080fd2aa1024e256811c804736040118d7680df024c571806f013e2b740508abf0af6053405bc6692399024e327809f15ba028455f81fd00de024c55380b901ce0ca415a826d029a08ac05b90cc81cf2afc2bd8a6d0cda473403440b983fa01bc0508abf01262a9c1d0814d23d21fac8e984d5016f059c56a85e703f22b2a037c093154e074c12196350c8a) (ReplayFast.packedGroup 6 0x341202fc325078e009c18f833700be189c33483170042223c43f947904fd017e039832915525c040008d05026a06cc6384027862e01cc010864d078e17bc0bd81d3284201cc19b80b701ee193419482b527a6026c0bd8ec704fe074c1e3874b047e18743348027010a017c6338cef23d2163c3f58ba527aa33ec3fb867508e60f14607831122f6002c7ce90eb1cdd017e039864d07aa3b1c19b82b5065209fc1e385ef0dca08fc18b861d0dae00842f38aa919da4f5402f8c63012a072c42184e70ff221bc23986ed181608f4188825d04c6133c57a8fa8810b33c42c48d06804f01cc19b80b701ee19340bd81d3078e1534013866900e64f4c67882270b1e0b040428034804f01cc32683c70cd205ec05b83d5066e0ad4194827f03a617bc372802102c6318c4e5802702720b048f48adf00661fc43f5822b10fe221465d81bd0489058e0398337016e4f4c2c78163067231920b1c135154102de039864d078e05ec0b181d3062e314410280b7194d08160bd816318a226ec13f81d300e619341e385ef0dca1b5c76383d523d21fc43f5887f0fee289465d847309ce0ee45fd8a690dde32ac73684e90e6a32a20bdc27f02f60cdc30e820518a2187419b817b063e0acc10289bb019e32ac19ccadb03f90ace039864d078e05ec19b83170c3a00841028ea5194d0816039864d27a60ca415a8f0b01365054222417b80e619341e38337062e1b5c010827f03be05ec491803f0cd203048a68c632ece33ba0bdc36500e619341e381df0a7e06b409d844f1ed5058e13f817b02c60d9416c861d1d7207fc189800a82f700fc19b416384fe01cc32683c70e961b9418b816300e619341e385ef0dca0cdc18b80730c9a0f1c0e98021284219a4894827f02f60814159800319d90ace67781fd2cba318a102c58719da017c1f38ff7040905ee039874b0dae030465680c702f62e947fb8c6682f705ecbb38c6482f713a40bd813505ae1fac512822682f710840fe416380e61b5c0108977124619a460580c1195a031c6088c0d181e04d44218597102221bc46585c902f60db4395816305650cde039827f0a7e01cc3268073062e00841e381ed03be0f5c5d48ac70e123e1c09881fc864b193403943178e2a01cc32683c7062e09fca3c81df11061fd4580431780e619341e382c104fe1c54a3c81df28ed0b1e3248072840b318c1e18c6483f314fc03941f18a7e150c090410ba83a113430f407380e60f1c18b80a500e60c5c16381f9040a0f1c18b87051166205c20181f1062e1c144598817021657e4001886c82170c5c0858c50840b01cc2018317058e2ed401083c70e0a22a4421800323ad07e618b80730e0a47d41e3840300421d4c10281f906520cdc44683250cd20f346568626866f15bc09086db221d0c960fc8003062e01cc1e3844f23be09fa0fcc31700e6100c1e382c70e0a22a48b281f8840b08140fe41f996b607e2085d70302150b1e9d183c680e70c5c0108705115247d48b2832502e609fcaf5807320321f646314073847e090418b87051152459413f95eb066e4cf40b98073058e21b2039c3170e0a22a48b2827f2a8e1af4af585f318e201cc5a58c66866f17cc18b820710d90c9612083170e0a22a48b285f3003e53945d4820703a607e218bc3170abd01ae3f5957f00d6433218bc32502e634542be8317176609fc0ec8c6f239a19b44928cf6864b0c5c5d98021078e0c944a68d0309e2161cabe857d0b06345425c8cf6864b0c5c5d983c703c219ac010894d1a0613c42c3957d10fa15f42c187dd18de345467b91e909b61fc443f80a704fd0c5e00f831719ee160c63782c10042100c1e38d230cd24abcb7e8d031126179c6594317862e0c7e1208402862f2774067d391019d0c3601a9663044d052e47281230de60c3401a82e30e8a052a186c8e5024250e217dc1d308690a8e34785fe8483007c14941cd839a1bc43a48689217a2fa44d6869505f502e64c080b904823d0a0e6c30d0546073432a430d8cf63b947d094c902d60d449f182fb936605b2151c2f70525048e15182f702450a8e1498122852344ac3824123839a048a133d513086907a6a76852282473d040f482671f461a5437881230ed9099e0f48f4102d61a0437887490b7a06a20f4ce931e81079ea2d8bf483531d2439d8867142d048e2db86f30cf64cba06bc335007e10e200fc1a9003e186432782f702e6048c523853104aa08dc0b6956901ae0d62091c1230352193417b801f0c2a079c0f481d30c9e191436c826701520a4463e8c6f18be574c437887722ca205c1688369057a3a3c7254291852229cc6594291a3d21fcc43982911a8e574c69142918dca453cad6867104564942133c123003e079c0d4861503d2074c3278705116221cc45491650db2180ca0e91e905a20af474783c92ba62fb2091c64d05ee007c30a81d30c8a05cc11384350fd61fd48e988b302461c1416080a919be35f4adf86e5229e08ac26541a984ce06a433f88d884cf007c30c86d904ce095412e80fd270e0a4435182a2852311e435440fd8d3203f2133c01f0c2a1b6433092d10d361a5c240826c8353007c30c86150e46448c13383a30cc1007e0d4801f0db200fc7fe96350d361a9494093868353007c32786d90be658d49ca848908fe0a4434b9386824f1d147f983a90d51007e00f800302e6))) (q (ReplayFast.packedGroup 6 0x3b6003819f013a010401d840d0d86366c6ce849f073e197c18180e309c2367c116845f0862366205bc4370d51021e36c86d701fd00be01d8437008200ec20680070b26009c36c87210e321b6c354864b24fa19c4aea89a1282a09a400d802f00be36346fc8ded1bea417c6f58def00c2126413a82f505de37146f8818d16620a948dd845d07da3ee46f9405f8db21b5c36d8b6b0296017a039c7370536041a033c3151c4d017e088818a80ab00ec206802700aa386c8758e0280ab009cb96803b081a05548758e070812382201dc03b0082366c01080551b32103c0338d9e80ab017c36c86db07ca00ec02a80732592009c00385930db21c8438c86d70db63634138811316d6052c319818b23d61b7c09093832a25015630e86d90db60f940138d91000e1c6424280551b921aa46cf83eb1b3a12f434186330272125c1ea8d8f1b1a043c0c289c51b1101ce36d86d907ca117401d92c91b0a009c6c88d8d058609ec33c8da280831484003403b800e148401080070b261b6436b86db0076010420a84112532391c2e981210522167a020c0210db21b6c1f2800702b204fc6f0403b800e1b5c36d803b0082174c2a5404180821b6c72390fb00e5010600385d71bc500ee01080070826010426d85d71bc9001e04386db0db200ec36b800707ca136c2a5403b800e021c076803b016e04f426d8021004e376c2088de30db21b5c36d86550e6618dcb93413d810e010636b8040816f03b46f04087886e001a033c0ed1b1100ee00386d70db600ec21b854a807717946c440078076364c01d813d1b0e14a46cd80671b3e368424d81390dae001c6cc8fb923760c6417882f5037a365a003c03b027a361c6cf8da1093604e438f86d90e321b5c36d84310a960f9459585c30bd611748f084cd24fe365c4228d8f0322001a01dc13d004e1c6435486d90dae1b6c030972d02ee06cc01d840d082610540bd83e51656021c22e80b71c9238742a591e10936170c71b8163099900ee01084270042009c21881d71c5a38ac70a839b007618bc110821f1bde49f400541d7804e1b5c18c82f105ea075c71e8e1b1c8638d4701849904f2064410f81f483af009c01d81d71c92387471b8e050936064413c821f0555075e01d8061004e12647dc839b237618bc0e581bd1c46087c70541cb804e380410f8e18837b009c0c882a704de09e46fd41b3804e5cb436b8e4f1c5e14a472384a50366008421883191c820bc417a92db1c7238248dd82a68367393c2528e2f004e3884b96871f0db21c6436b86db081a10442a58e410bd62cac93f91e11c1238e410f82770322075c106417b8a5205620bbc6c10d8a374488e89190042021c20a8dcc82c7211413c80bc82b338f472084131b3105560138e211b22098470f413d8286009c38c86a90db21b0436b86c5223a246431886548273009cb9680ef1b2104c609a8c2c8227044c0988d8d043e37a2098c22106f1044e0138d911bda08746fd40ed8dae1b6cbc540e59c4a009c70d8e1d1bda044c6fd40bf804e03ac0728daa812b02546cc80471b19025601d80391be502161e18502804f009c3618095010a14a434d932a810b025405f8085004e1b04363830b06ea5c2204ac0bf010a009c30e86c70c6618dc0988095027237741ba813d1bc6379c6e18ddf02b20a1c0c68db502aa103421884371bc2379407682cc82ab1b6436d80210f361a9c630413d86d6362204ac0bf010a1b6417a80950a1637ba04ac0bf010a009c3198ee503a60ad404a413183ee0a7436b813100de04cc111870482730e1c1bd93968263021436c82b5001d02fe36b8319004e192c01086a70d360214a1986c30d8238cc71780bf0c8638b47ab84131b2502fe04286d9017e07b46f782b90f8e062c2908e310e52389c1bd8ddc81ff392c0528ce4818f08740054027804e1b6436b843d0ca903065b58db6804f009c042c6d7017e0c7404280ff1bb9021636196110575009e36182b9004e5d643e340278dae1b6405f81ed0562009c5b58084804f02fc36c81ed0562009c042cdef280a3752013c0bf004e030436c818b29c60b6401380850262002c3fe80c6826302fc16c82b1004e1b04363940506ea0c3c0aa8dd7018f02fc36c800f0dbe01fc1b2821d018e04441ae8191050639ec3e4880912260d1a063c21d00720a147e087cd234220b43b9871f0db21b5c3538655091e10344d48fd52e0e10047234085817e0ac404240c18dae1b640f686db0632364c6f7800b16d6066c007821d014a46245ab407380e6008205bce2f00e7104c7164027817e009ca09828b0db6085c109801b0056017c09e8073010b364ca028d8880e7150405f86db00e6052c38288a922ca1a6c04a84270109025636c82f505fe14946f78e331c4e38c4394818a810b24642c986db02421b6486e826680e702fc36c86d716d601bc6e78def1b6e05641c382f51b85017e36c86d70ca9009e3e0801b223d0086010854300e500860fc82c703fa009c0108d0b1a0204c40d98c6c80430c7c039864d004e00841e3805f058e34846808cb110862044afc8c6c80bf0f1c039864904fe01cc01380211a2634044a683ff17622aa467a402784fe009c18f8c7100be32d419283c7066e01cc5ba8757292a19a43f587f322ca1d2c67c885b0f6e21cc408803f13be01cc36b80c7018232b40008d1702ee) (q (ReplayFast.packedGroup 6 0x597c454806d10863202036c01100cf53940b98d4a80ab150c008c01101ea0154033806d03a23fdc0a6406d80aa019c00880f5025a3fdc036807300422c7c043c12d03be55d4a9040738ca60152036c12d1fee01b2008c0550c9a1c9c008800115a22d7c220806c80cf019c29f805480cf00e4171803900aa193466997450ca600842888b2e80ab00e402a8cd729ca0b8c0438cd300ce4e8c03940878072539417182410be603d410381d32856315a039c003173d015602a8d69051201cc07a82410cf6019cac2832d26c901ce02a8d6905121c0402a8e63044d015602a8c9300aa01cc0338c8f29ca4e8c6408003171d01ce02a82410be603d4a728c81040e074c8ae941d11522fc48b2847c80ab0b0402a81d323d21fcc8b288731022570ca9195f90fde03d4196832f187602d49124055858201cc959807323d2459440882c12bf21fbc07a832d065e01547c8407380e6095c043824101e9021e19a893f00dd01ce009807300be052c3828e6301e901ce03387051166205c45888731cc645bc1b480f50b260a0202fd6fb0b95015637a8c3a80831ab438240398072010402f80550e0a01cc5e888a922ca2d74af58226808301cc02f8055024603d40b980410e0a22a48b29535206a323a020cbd3171e5c0c57b403980e6170c02f8055024601040098703288607bc1c280388083021c039804100be015409180f50dbe108c04180952a6a323cb2f8ad0812b017c02a812301ea1b7c5c7965f14cd020eba18082810f01cc02f8055024603d436f8147020607640c040738082017c02a812301ea1b7c001814703a60bb403981df0205020e8ab85f309de163c236872e80e7017c0bf805480db1934647405f8a7e04ec02083110dde193432986490042049402f812d00ca39bc03e8b5f16a63eec58f4065946a55b449c405f95a205347dd8ac280ab2d8c02a805f0fa6001c02a82f71ada324c02f832900de04b41608d4f09fa0c1c69a405f808219cc02f8d6d2a4635a464982c124ee0154194804105b203d43a982b500de04b412691ed0cd21fcc69a87a50f6e21cc3c08cad02fa060c0c483431a9e0594b0d85c702b6126c074825280bf0bdc02acc9300aa35b45b1864f00421104037405580aa02a45eb866b03c247a40c987f080ab2f5c0208c9300aa05cc6b681e123d21fc443f87df02e635b437c8bd71e322d8c03284e280ab324ca91864508de35b2020c0550082017c0368c3b1ada4a746a782bf01062f5c039802100021c2c53788431a6a221c26c864b211a2d8c1dd80a8810704d433581e105aa1fd403994cf000101ce1e091a280bf017c036c05500cf029461b861f025a2b4202fc055008230ec6b6805f065235b43a98b6323de1fd43e99523195a49dc9578d3480bf010461d8bd703c2017c5b194bf0fe221fc3ef80670a8e0082033c1e1055a34d4032c4db014d017e0208bd71876548c3358b6308f602a402f87270de2000415683711a69017e80481b080ab010402a8c3b0ea60bdc02f80650526191407a8c9301520d0492e8cad16c62d4408a836f0706409a032c04102e6548c17b8bd71876353c12080f50c9e1b9c010813518760afc5b19149234607643f887f323f6222442b86450a0e02a45a886b9044a1044314405f808205cca9182f717ae30ec224927703622d8a02ac12301ea015400981d305ee50740b9870316fa3d6c60e405582460bdc07a80410be6015444a810b17e10156302941d0302076417e40418a8614fc090805f0ca6008402080550ca600845858b53057e0f04ab5405f8a7e194c0108ac314f60afc8d183c10c9a2b4202ac64d16bd010622895210f4245941fb9149185100ee0ed8228807334cc225866b177100be01782d9014a0afc37189af154900be017814b0072163c003812b040100e6017814b002e05c2017c2d90dc6029438088a922ca4f24a2d8ae4804f03bc2e64007805e00e400380270db21c8436b86db07f228d4138849503ca030201cc02f000e1c7c1fc8f5f002500de09a8034805f10f4003c03b0a8200ec0138719016e001c01b81a3007200bc013871f097a01cc39b829b2512196c1b195e705b20d940208d931c2a002c7eb8e0e80830d9416c8037004e0ddc6c48ddb005e375c7eb8dd8806f010401786c70dae00dc0d78066806f009c0208e19005e380413b8d9701d6072c01d840d0db21b6c1b282a90fce1ddc3c69311006e37c42648dbc8083015427d869900810156360802f000e1b1c0a78721004e1c6436b808706320e3a020c02702d900e60038039013a00ec02084e109be1364050893b06aa019403640418072001c01d80270a8205b449d4039800e00bc020803b081a164c013871901da041c0878113012a02fc354972d0ce2020c3be884d00aa08fc07280390876017c6fa40e581da02fc01d9295020e00bc0878113012a1034013972d01061df44268055000e067c38c86a9052a12f433889c5047e001c2c9805f1ba902fe01d8107021e0254017811301da001c04e8041081a009c27084d901421a6413980bf0eb208fca3a80e4817f00bc08980410076103401380bf007210ec70e8df501fe36c2087c03b252a001c0cf84370db23b1c9108007004e1c7c38c86c50d52336c08285d702da1e7c7064107886200ea01cc02f022600ec20680271c3e381c6fb8db304ee00e407fc24928e9) (ReplayFast.packedGroup 6 0x4354454885d22ca009c7db846b061900b603f825f00fe17e43228fff021e1be407684e70162030406185f92eb21be407680cb01b608ec107802d0b6644bc11740c38b1a19e43a884db23d60b9c081913881831c1445491650dfa05da058c5f90002052c3828645004e2d2c7db407f80fe17e408780011ffe052c37c80ed09ce1c1445390d5115221748b28645004e3edc009846b05f501fe2fc810f0df203b4229801327d25b6c3a89483076500b62fc868d041e4caa00cc02b003200b4068405f80be009c5918705115245948f6812d14ad017e03f864f0182025438288a922ca017c0588b2702462c5c3a282ea8163193c06087051152459405881d305ae04a416886bd00fe017c45888730042030cae98b1a8187163c1ee80c322862d2c00040b18162030202fd1e903a6017a060c0c101d21b7c049935e81d3052c3b740c1a9ca2c72052c5930103234c000407f8e0a22a48b2808100fe12da040c173004e2d9c59187051152459401396630a762d5a02fc05f0a0901ce3278094804f029401381890e0a22a406081d322ca01ccb978080818301cc0094081a3d231ca013c003004d01ce01380a5000603a401386030dfa08cc07480210296029438288a910a21ffc30186fd1ba6195411596db08aa0004abc808100e60302074c53d0296029438288a721aa22a48b2802709b203a407581bb056a2804000867102623af425b81df2dca49aa098c14b0e0a229c86a86fd04625b9409840eb8296029437e80eb058a08c40988087066a1692098c135010103ae38288a908ba3af40ef8705115245948f68121044e24840c682e281d3009c073c58d0262060409540878e0a229c86a835d22d24504338816e804f4e8c30187051152459401396e103be47b403fc12d0265009e013860300fe1c14454916523d23af457683f5077204a409a8e75171901a62b280008083396400040278e0a22a48b2802723d203a4073870f2172064c29e80210656163c0ac8aef0afa1c14454916523d2077c4598817116221cc9d1889306d245bc4b8836d00820ccc198849b098e0942013c0a50e0a22cc40b93a3170e0da419684190e0a22cc40b80e927462e1c1b4836d04f215f44a880e7116221cc37e8b97067e14f401087d100d2009c043825081cf4e8c0a588d501d6039c38240e981d2066c195813883371c14454916510f6004c0e981930cd222d20c9c01303a61c14454916510f622d433596a681d3180c0748704831b1c14459881711521ecc50482dd06d9062638288a910a245942d8858112b5060e0cb89cf11b905de0409513209905be355800081d70b8c0a58bcf17fe0e2205ad79702dd008e05a8d5b026a16040118188816b14ec05a4023804602d664f82c101d6338c6bb806f02ee4bcc0968adb26120b4c00080b50fe6179c69f87b710ae21cc6ad818328fa11a4131417780de327c979812d261202d43d340eb831a01bc096817719c6327c075893f00020cb43a29066832300fc2c880ee820f041ca9c953c82ef05dc37981c7085205520bbca330cf61c4c0e69599260a19540bb84c0831b327c6c08ff7025a2b8a083c715049e060c3da87b72266205416b824b06d9008e29d85c315c604b46ad818d0046161464f91ed0fd61fcc8b291d30f6e2044b1795f902be338c9a68fd9020e091c5f0418d95c6000464f965d1ab502d6160812d05a61fcc43987b70e2a35dc56d83e90002057c05a93fc83134c2464f40d983a603620c0c58d020d04be01f80ee812704bcbcc4007800e024a0bfc007186905f6003834882f7001c9b74177800e4be20b1c00722990566003820082ab001c95b414f800e57320a6c0070bb1051e0039110827f001c74d413d800e2fca09cc007060d04c60038532824b001cb63411d800e5b32089c0072d6d0446003968e821f001c4ba410b800e1772083c00710a9040e003838a81ff001c96040f5800e43f2077c0070e4903b600386d481d7362c64f40e99152459413340e58da6276c028873481834f0464540a78b12000204ed3a700690256036809502e6077204ac06d0dfa008404a86450be6081c463933d10ca029c04e8a0d026d027630c88c70be6450c021921f009a027405fc6990c7a4e1a053c06d012a17cc10386190dfa05cc53b8e76813b0c647764095803e01b6052802f80da02540178c04812b02545fa809d014e025400b82c103364aca05bc67b11b5029e036802f18922ffc5fa409d80da00bc04e4095805e01b604a80a5024602dc454916513fe5aa403640958a7602940538001024602dc45491651372048c05280b7116221cc9d38094814f029409180b71152459405391ed0c3e2fd2053c123014a02dc05388a8816f457472240a7814a048c8b28095014e229c8ae40a78dfa029c53f89890129029e0f380688143037c258409d985a04c4b544095989223e45724073954622c2036d1491859019e38288b110e60a3c01cd3a71321004677680208003000401c80110a8601ba02ac3c1004100e602a814b00721c1407a8e63023900e638288a922ca015401c82e32cc6315a02ac53b0021000602a80210a7a0004008806700d90006036805500020084a72812d23be14f45a9406d80aa00843298055000200e466b812d1fee324a02ac0110a76114402a806d253a353c1fb87a10c7d01b600885c30512052c07a870b22ba)))) (q (q (ReplayFast.packedGroup 6 0x21fc76d82410045013602d8296809309040118669011606bc03b81df0026017402489ef0099022e011866900b602a4a6e8023013647bc045409b804619a402d80a90bde182c43f88e5017a01742bd8f62811747a4033405b80b61e7203bc8e501d1016e3fd805b051a045c03b82b7007e19147e480d301c101de3fd805b051a1bc47d19623023a14b4440405b8ff6045c34087450d52134426e89d12c45014e2628020808b15e40604043803e008a019c35b06b21d1434386a880270ad43a980330d520bdc009908e80670ca40858032807b0ca417b8043061100ce00480130a95002600183290282004c19482b505ee1d4c00486a90caa18c40778329013600c601083190a263bb2004c01306521d4c41e8009239e45fc65684e48027004c0188033046e014c06e864b06520ad43a9803d2b32080c7738199032a01bc21b86a920ba0c6426b865b03e615b4000853d0276049c10d8adb00b900f60198031046e014c06e921b065200f40224013806200cc11b805300b60374194921b056a1d4c00984df132a078c0d38393007b00f418c405ba4364c2a029d21b0921004e29e82f70c960ca40bd856f03a6014c3a982b50066097402d808b015208ac0118127002601dc0cd89c68117136407e86a880ef049c0b785ef002601dc0c089c680ef049c03794210cd2036c0398843219a058451f834302ca1e84437834102ba056c8b780770b36094a009c0bd00b2004c01740538066097417b8838802719a4009403380620ca40bd921b056a0bdc13682692316014c2408ec7106d00c606280af00660ad4194826d015a0714045826902f6486c17b8adf07aa00c4763917f0c0204f42ae88368067032c06480c500660d8c41e403385ee0ad4194817b24361d4c325941509c21aa432c8239015e058c0768ef511760bdc15a832902f6486c3a980f109c2192c06280af04721aa432c941502c603b40828ef51d8e4c6c41c805b006601bc16c816f0cb6038c011823f01e6179c0938179106202ac06d80590f06210c24e87990f423d940ad40f38a7a1642076c32901e602b4312839305e60ba4076813f09ea1642078c0f10381058e15a87530d520ca40bd82f70046486c0b1858b03c6049c09d81bb1cf207020ddc10504ba086c0dd8059078600ba057c2b50ea6138435482f7242602bc07e83d91071073604180d1112e01ca002c0052e1902d600280b4804700140114187800a061a04cc0050131072e0028242837b001447a406f800a01ba0ddc005075506ce00284d2836300141de4179800a05e2054c005015106be0028b6a833f0014af8419b800a1d020c9c0051205063600287ac831300144784181800a34ea0bbc005205905c6002929c82df001413e414b800a3172098c0050f4d049e0028494824b00147254123800a384a087c0052bd103ae002952281d30014a8640e5800a317a06dc0051a5903460028c24819f00145e040c1800a330205fc005186102f60028b68816700145b840b1800a2f3204ec00517bd02560028ba2811300145f34087800a25ba042c00519d5020e0028d4681030014652407f800a358a039c00518f901b60028b9480cf00145fb405f800a322202ec005164901660028b4e809f001457e404d800a2cca024c005162500be0028b58805b04b45c94027953a057c1f440138af60212002c02d004e00bc00280270e0a000c45491650092004c0e989ff05ad01260028003007e3f2401389ff0e0a22c443988a910a2000c0a5803f004e033c09c80011f6e451c04e4043946a43a405940398b2e0202016c01f000b017c01680050072076401389ff2a6100e6002802d004e401a002c02d0a7a1bf40028654805b017c01681d90be609040b9803900e61c14454916505a210d435e82bd124a262c0008b4b05f100b6021801303a600b438288a922ca47a416b8135171900b6021802d0025010e03984230106010c09188d50e0a47d4327802102e611740138121111a1d9c3dd81210e0a22c443988af105e22a48b2800500be0a3ca72973b1796257c5e78b8d0fa2021c02e942b2c520d0c0ea825905320fcc263807b082d010e0b980390be609040398043040e231c0414043800a1c144598817116221cc22e805f004e0484a728bcb173a257c01a8bcf0dc245bc1b488ab2042173419e82a1017a19ba01cc1730026074c2f98005118e1c14454916505a20af4016864f00424b5c4328039008602fc90f804d21f63bb201cc5f3021e0252016c1d30e0a22a48b282d1057a17cc327898b01290016002864500d90016322802d02e200b400286452c4619e4b6d875100fe0302016c005005a0b2400ac25f2c4619e43a8960f23d5001605880050bf25d6433c8049002a046409340158c8a1c1445491650ffe00b40589623045619e40448001009e0b2c16496db002a0af436988b110e60b4c0138129060200e2027d3c1044d012605886790112000401682cb05925b6c00a890f2c4617e4bac82bd0da61c1445390d51152459437c864500be07b413381251f3e583cac2804f0b6a1c6c38e8048809f009caa38be28093017c01380ff00920f7c027805900cd0126013849301ca0144024806780ce086a060c01307aa095431e86a8816300b415e870511524594a44801280ff058c12d8012805b00b42fc810f00023ffc37c80ed09ce1c14322814b114e) (q (ReplayFast.packedGroup 6 0x8c3358035002e13643258013015202240d785ef0dca009c011866b009e01b4058818900560b7c3f583b9144a13a400d4035804e008c3358035005b005c0164035807e04e404c4027803e009c0208173006a017c11380f30b2e400c8a3843f109e5b6c9c390d52c2602a201ac04102e6046c01a80ed02ce01ac0154041802e022403f8081004e0c9c0ec80b2806303cc0fd81bc805b01b404a81891fee0222013c5f3004d00ae8f480f305ad009e057802a804b001425b401b814e02fc2454009826a01fa001c53f0012004c0014009803607b40018009097e14fc00d853d0caa004c6e98a790cf2043450040038a7e000c18d8017024a0d6c29d80908013009c012858f001204ac07f4027804a009c73a81290a7614fc2c7801b0092008c00b8013005a05bca734027803614fc02480250012008c00183b908ee005c00984db02de5b6c05497170cd6063404e85370a1d009629f801b0a7a14ec01280170062008c024806900b6013402040098a7e000c18c853f004e41a4004853f003606ba013c53f000614ec0134041810e52e407b4031803614fc01281308037000c29f853d009614ec9ce801f0c8a00c430c801b2c160c643098017029e14ac292811f022601040ab800b01ba55a40d8864701d6014c0e6401bacaa0c641dc8017018a072c2898eb3020605bc10b944b003500c6322801f0a7a14fc025939d0a76000c277851906321c8c028805700b2019c032803080cf476c0334059800614fc29e804b0a764e7400f864509de146402880570e460c6400b85210a4e2ddc088800b0362016404f8067829a072a02cc0b7063201bc02c806587f258d202cc1cb11be082c33b85971dd2020a02bc0c901ba55a4a128031203a102a028c04b09de14649ce853b0a7a14fc001852900a20324ab494250061014600f8157267a58d2025c04b00ae007cb68404b8a2e58d2013c31b035a40fa00dc19f00b1000e013864d0036009c37d800309de084407a81ea8037009c1f19635004e000c00d804b0ea600742779503016e163c2f99293227e019ca41404b804e028429d806f017a012c02b8051035a019406784bf01560c740cf807d1d2d033e0d683e30c8a0c7481c903f1d2e0694070903a817b14ec05e40a180de04b4050853b035a266a05ec1ad00de04b44cd40a1804e000c09b8a11014217c499e861a8143054c09b40658c9e009e29f80270b1e000c09880230a7a000c05b870d0b1e162c2b788a310e6019404e80cf00a6098a032c0b70e1a15bc446913300ca01ba013c53f004d021ea5c809c804f009c29d801702de0124001802309de55f4016c049025201b46c593090262028407880bf1caa02f4944402789de14fc016802680cb04b4a58402d8092005c0b78064804f14fc0018017011214ec04e80870a7a01240138053019e13cc27783010a7e01bc3978a9d02be00b41f480f10f72164c43b85c6804f000c00b80890e16012429d809d010e13bc037898504c604c4437830109e61ecc013872e81ef0634131879110e103ce09a805e81d703ac86340f1817e038a077c53b0a86049a076c0b103b200ba075d0c90aa2405a074c049296900960048024818b06b418d85170395016602c88b7009d01a606780830e160b92015c0bf014e4a4c062806900564612071c0af00d1000605380bf00010086207802081c3104401040d388260082068c415004101d603a802080f301e4010407b80f6008203ec07d0041032e2a68174800315a400040c58ad6000205fc455000102f62dc8000816f161c00040af89ee0002056c0f70025022e391808a8157163cb15409f884a027a04dc063059d025e09d8b8281171c6c1574067803e16b201cc59300710196abe80228093019429d804880cb052c024939102e1012602480eb01d2025c0904049804603a409080eb0e2a05dc0c981df2562203201dc03b29ee1f3a00bc049002d016e1df8020809b04b40374049809206fc1aa86f500b61d1433d942f0ce63e4405b81cf0656068c21f84b502b203842b796cb0ab600040aa8487195a046407d804d0ca6008489b80f8809b1c340548023035e17bca10866b00da217c05840498e8a04bc026942f0762005c4728745038e0122026c6f5002d0126001819080671c2481d40178092005c375805b0e8a194c78281a100ee00cc28d8739250a199c5a68b3500ca008432687090d3250940268eec80cb005c37580490e8a016c3298f0500ee00cc28d873909f20084033864d007e0c4c06a80650d3207a4776407782fe102a019c0170dd601240d085390066194c010870900ca05b43a391db252d00ce00b865300ce0124375864d00b61d141f2821505c23e444a4806508ee00ca033c53f002d01960248219002d012600b853f009101360f680211ace10cca38800f0739012678280170dd605ac024867b035101260e38745002e1bac39e8049009a1c2409d8064809b013400b864d00920f9402d8b09038e23942c8814703da1c24a25873300bb04ec0498fa6809b05ac7ac40498ca6005e02d8745002e5ab47619324802f005c02d80a9009a004c18a800b0092019c02e802f02d223fc000406783fe019c05f8169030d005e00b804d8de650bc33d82930092016c05b8f910346195426c816d051a4f4415181a88093016c054804900b203440268115062a004c06795430fe2) (ReplayFast.packedGroup 5 0x5600a8007800e0b6a00ac001000604ec01380211cde1bb406880151f4e147497d895701be3e1c0be80c6804359548ed808f011a3e9c7d580cd003a00842058fa88057034400a92fb00b900a6000802b0ca600a2015c1f1000100a6000813307ee1e8401485430002000c09d8093000e3eac09980270dda3dcc0ad956d06e644347598143002a21ac03b40298002005c32680290006024c09d81ed1f0e062c04b8025225204cc1fb886f0006024ca8993a7014e14bc978402980021934001813b01260ca47e2803d056a080ca3093d3015a39bc0cb808b221a05340c18fab2592034402e40278c920002012c5430001007e00189fe800f001c2f2810100060d9400f956d0276024c09981ab251e1a643538e6f1f5e3e747d68079030a018413d82a909521fa4132401f800e007c1948203032e053200fc0010c9a001c0f680010bca04040d58eb32ada19243538195032e512c4358216800f000400b80030c9a19247e2801f23b607b4353838d004a512cafe8fbf039200a4003800f00350096001813b0047024c7b9401f8002000c32683e5090611dc59595b91e0624e48c280cb01c5006e832906301c23aaa00ace6f01a63ea2009c65300010026764906104424262002c669000900060018000800b016cb8b4001824e005c002801302de002409080010365002600b800501de05cc00981af02de00040744005800a005c042870b05c6000402487170fea598c0724005802e012400a801b000a00b4004816f020d002600b80310011006e00d801502e606bc0118049026a005c00094b50e161acca878088800b012400080052612089a00dc015009202c4000801700fe1c2c4458811242200ba00ac01702de0124000888d0e2e44cc00a80f305ae00fc1f0401580020124984801702de012400080d7001100060008015026205cc2a58001002a193c09840158002006c00a8001002e1c4400f80230cd2036c04183350026011200ac01300020054060401b80e600563348042800300ac00b801b004e008c160800100fe01548d1400180560b0400a802700461c5401280010152588cb6d822b087e02fc05a83210b2e2014403886111a24f842a940258056006c16080350026009c0118715021e0cd402a812329c100063728035002600ac012800122a2232c4689165102e47b4afc81228003057c2c9816700010096372802b058200541918801100e44cc4688025159e02948a840358056006c01380230cd61c54058805505820624a7040158036039c0da86f72c46005411d80c3023900ae01380230cd601b400d802700461c5400980e500be01540798675145200fc06c401b804e))) (q (ReplayFast.packedGroup 4 0x1628f852900e2004c0038033289600f4a0a817d01c22c3400284770cc500263538699005a004c0388003009600d4006803d001203846b38005800a006a006c007006601140f6853901ea00fc56f9415046e00dc182400980f601f4038800705b20674a258fd1001a505408481c3007a129c0a48009003e5da4afe404b8d320512024c003004500d6003841f0069001676582212135000600380df000a0002022c0070c725024751404380521cc47b940078006004c01380250046005c00387310a1a010c0ff800b008a3b0c7678eb90011001e09d8006804704ec0148022808b28d486789351eae02e41358db8808708c4286833b0071010600580bb01461884a1e403d88ea4272002c00507a500064358000807300141624037800a590201ac00523a100ce377800080631c24000402f807e456a015c005000240fc2a181ac805300140d6401f80021c24019925501c240e200ac03f01a9001e00080050a864402002c0010e12000400280030276009c2a18653004239bc00a807d1ee6443400380030276009c010802b1cdd00560008653000a000c09d801502650016000864d0002000c014812d0ca6009c398801704621b9407780370242025c00f83d7000a299455d82030072233a016c64d000100a60008653005204d400080030276) (q (ReplayFast.packedGroup 3 0x2400185290a4200340078001000e0b6411a840b003a0e640468ecb1cfe3b4c737804700c6063c08481510f2e0a7c0db81b90016505475f400f9d560004104400d87aa0004205400380120014009800d002600540098509004200b400280030242025c01189ff1b7200ec01c400d802200d474b4009800a10cc0148e96800b004c0018071009201f403a80050056034c068802d00120044964976920ca0874007802f0015002600985290a420004955823508163f9c85d8fa707320f540c7810920c6075404d4005800e012400c8071000600cc01686990d4e0024294851f000a4f540f680f5007e2b7ca0a80410085) (ReplayFast.packedGroup 0 0x188017004a009c0028013005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39148 : (runProg 6 (evenMask 217) (s39148,get4 s39148 0) p39148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h76 h78 h84 h90 h93 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39148 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3593,(R Z7299 u16 16),(R u1 Z5 1)⟩,⟨Z932,Z4570,Z932,Z932⟩,⟨(R u107 Z1796 107),Z5435,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6414,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z163,Z3782,(R Z7590 u28 28),Z163⟩,⟨(R u7 Z1145 7),(R Z4808 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1959,(R Z5543 u93 93),Z1959,Z1959⟩,⟨(R u120 Z2856 120),Z6756,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4019 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1385,(R (R Z5088 u84 84) u93 93),Z1385,Z1385⟩,⟨Z2136,Z5667,Z2136,Z2136⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6894,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4332,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1643,Z5216,Z1643,Z1643⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5862,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3373,(R Z7081 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7406 u16 16),(R u65 Z26 65)⟩,⟨Z982,Z4650,Z982,Z982⟩,⟨(R u108 Z1849 108),Z5458,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2632,Z6514,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3837,(R Z7696 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,(R Z4830 u76 76),Z1199,Z1199⟩,⟨(R u7 Z1992 7),(R Z5576 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2914 120),(R Z6788 u16 16),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4130 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R (R Z5108 u84 84) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5701,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3206 126),(R Z6938 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4382 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1674 1),Z5240,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2423 u43 43),Z6018,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3433,Z7121,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,(R (R Z7450 u16 16) u28 28),(R u1 Z42 1)⟩,⟨Z1077,Z4731,Z1077,Z1077⟩,⟨Z1873,Z5489,Z1873,Z1873⟩,⟨Z2659,Z6610,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),Z3877,(R Z7749 u28 28),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4858 u76 76),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2031,Z5606,Z2031,Z2031⟩,⟨(R u121 Z2949 121),(R Z6829 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4163 u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1566,(R Z5133 u84 84),Z1566,Z1566⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5742,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R Z3263 u125 125),Z6977,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z843 65),Z4442,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1726,Z5266,Z1726,Z1726⟩,⟨Z2451,Z6151,Z2451,Z2451⟩,⟨Z3491,Z7157,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3739,(R Z7522 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R Z4772 u76 76),Z1113,Z1113⟩,⟨Z1928,(R Z5520 u93 93),Z1928,Z1928⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6726,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3979 u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1360,(R Z4889 u76 76),Z1360,Z1360⟩,⟨(R u120 Z2075 120),Z5637,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u57 Z3020 57),Z6860,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4215,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1604,(R Z5167 u84 84),Z1604,Z1604⟩,⟨Z2336,Z5782,Z2336,Z2336⟩,⟨Z3323,Z7046,Z3323,Z3323⟩⟩,⟨⟨(R u26 Z882 26),Z4510,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,⟨Z2495,(R Z6318 u16 16),Z2495,Z2495⟩,⟨Z3534,(R Z7238 u28 28),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3610,Z7309,(R u1 Z13 1)⟩,⟨Z941,Z4584,Z941,Z941⟩,⟨(R u107 Z1808 107),Z5442,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6430,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨(R Z189 u76 76),Z3789,(R Z7596 u28 28),(R Z189 u76 76)⟩,⟨(R u71 Z1158 71),(R (R Z4814 u76 76) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1968,(R Z5549 u93 93),Z1968,Z1968⟩,⟨(R u117 Z2862 117),(R Z6769 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4024 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,(R Z5092 u84 84),Z1390,Z1390⟩,⟨(R (R Z2160 u44 44) u58 58),Z5681,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z6900,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z719 7),Z4344,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R Z5223 u93 93),Z1650,Z1650⟩,⟨(R u126 Z2382 126),(R Z5970 u16 16),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,Z7088,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7415 u16 16),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4666,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 Z1853 108),Z5465,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2637 u52 52),(R Z6535 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u14 Z267 14),Z3859,Z7713,(R u14 Z267 14)⟩,⟨(R Z1207 u56 56),(R Z4837 u76 76),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1997 7),Z5588,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6794,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z440,(R (R Z4136 u84 84) u93 93),Z440,Z440⟩,⟨(R u126 Z1541 126),(R Z5115 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5711,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3231,Z6947,Z3231,Z3231⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4395 u93 93),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u65 Z1694 65),Z5248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z6047,Z2429,Z2429⟩,⟨Z3443,(R Z7130 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R Z7467 u16 16),(R u65 Z62 65)⟩,⟨Z1088,(R (R (R Z4754 u76 76) u84 84) u93 93),Z1088,Z1088⟩,⟨(R Z1895 u53 53),Z5498,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6642,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z320 71),Z3881,(R Z7760 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z4863 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,Z5611,Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R Z6839 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z514,(R Z4170 u84 84),Z514,Z514⟩,⟨Z1579,(R Z5140 u84 84),Z1579,Z1579⟩,⟨(R u108 Z2280 108),Z5761,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3294 126),(R Z6992 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4462,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5271,Z1735,Z1735⟩,⟨(R (R Z2478 u16 16) u64 64),Z6190,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3503,(R Z7173 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R Z7526 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u118 118),(R Z4777 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1937,(R Z5525 u93 93),Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z6734,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3995 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1368,(R Z4903 u76 76),Z1368,Z1368⟩,⟨(R u57 Z2089 57),Z5646,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6869,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z615,Z4232,Z615,Z615⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5176 u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2345 u125 125),Z5821,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3328,Z7057,Z3328,Z3328⟩⟩,⟨⟨Z909,Z4527,Z909,Z909⟩,⟨Z1761,(R Z5418 u93 93),Z1761,Z1761⟩,⟨Z2500,Z6350,Z2500,Z2500⟩,⟨Z3550,(R Z7250 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3615,(R Z7333 u28 28),(R u1 Z17 1)⟩,⟨(R Z964 u84 84),Z4624,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,Z5447,Z1822,Z1822⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6455 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨Z194,Z3818,Z7613,Z194⟩,⟨(R u71 Z1167 71),(R (R Z4819 u76 76) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1975 u118 118),(R Z5561 u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u117 Z2866 117),(R Z6779 u16 16),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4032 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1427,(R Z5097 u84 84),Z1427,Z1427⟩,⟨(R u108 Z2166 108),Z5687,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u62 Z3181 62),Z6912,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z725 7),Z4362,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,(R Z5228 u93 93),Z1655,Z1655⟩,⟨(R Z2396 u78 78),Z5986,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3388,Z7099,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,(R Z7436 u16 16),(R u65 Z34 65)⟩,⟨Z1044,Z4687,Z1044,Z1044⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5471,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2645 116),(R Z6558 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3863,(R Z7736 u28 28),(R Z294 u78 78)⟩,⟨(R u120 Z1217 120),(R Z4842 u76 76),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2013 71),Z5593,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2941 57),Z6800,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4143 u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1555,(R Z5120 u84 84),Z1555,Z1555⟩,⟨(R u107 Z2232 107),Z5725,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3254,Z6958,Z3254,Z3254⟩⟩,⟨⟨(R Z809 u76 76),(R Z4404 u93 93),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),Z5253,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2435,Z6074,Z2435,Z2435⟩,⟨Z3451,Z7138,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7494,(R u65 Z66 65)⟩,⟨(R Z1098 u30 30),(R (R Z4758 u76 76) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1902,(R Z5509 u93 93),Z1902,Z1902⟩,⟨(R u116 Z2706 116),Z6706,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3886,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z4877 u76 76),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2059 120),Z5625,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2962 121),(R Z6843 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4197 u93 93),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1588,(R Z5147 u84 84),Z1588,Z1588⟩,⟨Z2310,Z5767,Z2310,Z2310⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6996 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z859,Z4474,Z859,Z859⟩,⟨Z1744,Z5285,Z1744,Z1744⟩,⟨Z2482,Z6214,Z2482,Z2482⟩,⟨Z3512,(R Z7191 u16 16),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z7547,Z141⟩,⟨(R Z1128 u118 118),(R (R Z4799 u76 76) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1946,(R Z5531 u93 93),Z1946,Z1946⟩,⟨Z2825,Z6740,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z361 71),(R Z4002 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z5061 u84 84),Z1373,Z1373⟩,⟨(R u121 Z2115 121),Z5656,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3055 121),(R Z6886 u16 16),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4249,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1634,(R Z5192 u84 84),Z1634,Z1634⟩,⟨(R u62 Z2351 62),Z5830,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3341,(R Z7071 u16 16),Z3341,Z3341⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4547,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1765,(R Z5423 u93 93),Z1765,Z1765⟩,⟨(R u121 Z2535 121),Z6366,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7266,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7359 u28 28),(R u65 Z21 65)⟩,⟨Z969,Z4643,Z969,Z969⟩,⟨(R (R Z1844 u44 44) u52 52),Z5453,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2602 116),Z6498,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,(R Z7688 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z4825 u76 76) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),(R Z5567 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6784 u16 16),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4046 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5103 u84 84) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2187,Z5693,Z2187,Z2187⟩,⟨(R u126 Z3200 126),(R Z6933 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4374 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z5235,Z1659,Z1659⟩,⟨Z2405,Z5998,Z2405,Z2405⟩,⟨Z3425,Z7106,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R (R Z7445 u16 16) u28 28),(R u1 Z38 1)⟩,⟨(R u117 Z1056 117),Z4703,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u108 Z1862 108),Z5483,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2651,Z6582,Z2651,Z2651⟩⟩,⟨⟨(R Z298 u78 78),Z3873,(R Z7743 u28 28),(R Z298 u78 78)⟩,⟨(R u120 Z1228 120),(R Z4848 u76 76),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2021 71),Z5600,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6811,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4151 u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1559,(R Z5128 u84 84),Z1559,Z1559⟩,⟨(R u107 Z2241 107),Z5732,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3258 u125 125),Z6965,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u1 Z817 1),Z4422,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1712,Z5260,Z1712,Z1712⟩,⟨(R u107 Z2440 107),(R Z6130 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3458,Z7151,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z4763 u76 76) u84 84),Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z5514 u93 93),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2758 117),Z6719,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3918 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z4883 u76 76),Z1341,Z1341⟩,⟨(R u120 Z2068 120),Z5631,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6849,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,Z4207,Z548,Z548⟩,⟨(R Z1600 u93 93),(R Z5155 u84 84),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2320,Z5773,Z2320,Z2320⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z875 26),Z4494,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1751,Z5291,Z1751,Z1751⟩,⟨Z2488,(R Z6302 u16 16),Z2488,Z2488⟩,⟨Z3525,(R Z7197 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z159,Z3775,Z7581,Z159⟩,⟨(R u7 Z1137 7),(R Z4803 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1952,(R Z5536 u93 93),Z1952,Z1952⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6745,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4010 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1378,(R Z5066 u84 84),Z1378,Z1378⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5662,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3059 121),Z6890,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u14 Z657 14),Z4322,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1639,Z5211,Z1639,Z1639⟩,⟨(R u62 Z2360 62),Z5842,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3355,(R Z7075 u16 16),Z3355,Z3355⟩⟩,⟨⟨Z919,Z4560,Z919,Z919⟩,⟨Z1788,(R Z5430 u93 93),Z1788,Z1788⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,(R Z7294 u16 16),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3594,(R Z7300 u16 16),(R u1 Z6 1)⟩,⟨Z935,Z4571,Z935,Z935⟩,⟨(R u107 Z1799 107),Z5436,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2560,Z6418,Z2560,Z2560⟩⟩,⟨⟨Z164,Z3783,(R Z7591 u28 28),Z164⟩,⟨(R u7 Z1146 7),(R Z4811 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1961,(R Z5544 u93 93),Z1961,Z1961⟩,⟨(R u120 Z2858 120),Z6757,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4021 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1386,(R Z5089 u84 84),Z1386,Z1386⟩,⟨Z2145,Z5670,Z2145,Z2145⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6895,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4340,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1644,Z5220,Z1644,Z1644⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5868,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3375,Z7082,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7412 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4652,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u116 Z1850 116),Z5459,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2633,Z6522,Z2633,Z2633⟩⟩,⟨⟨Z247,Z3840,Z7698,Z247⟩,⟨Z1203,(R Z4831 u76 76),Z1203,Z1203⟩,⟨(R u7 Z1993 7),(R Z5579 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6790 u16 16),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4131 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R Z5109 u84 84) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5707,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3209 126),(R Z6939 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4383 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),Z5245,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2426 u43 43),Z6026,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3434,Z7123,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R Z7461 u16 16),(R u1 Z43 1)⟩,⟨Z1079,Z4732,Z1079,Z1079⟩,⟨Z1876,Z5492,Z1876,Z1876⟩,⟨Z2665,Z6618,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z3878,(R Z7751 u28 28),(R u7 Z317 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z4860 u76 76),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2035,Z5607,Z2035,Z2035⟩,⟨(R u121 Z2951 121),Z6832,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z493,(R Z4166 u84 84),Z493,Z493⟩,⟨Z1568,(R Z5136 u84 84),Z1568,Z1568⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5745,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3291 126),(R Z6982 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4443,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5267,Z1729,Z1729⟩,⟨Z2454,(R Z6174 u16 16),Z2454,Z2454⟩,⟨Z3498,Z7158,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3741,(R Z7523 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R Z4773 u76 76),Z1114,Z1114⟩,⟨Z1931,(R Z5521 u93 93),Z1931,Z1931⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6731,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z3983 u76 76),Z334,Z334⟩,⟨(R Z1363 u28 28),(R Z4892 u76 76),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u120 Z2076 120),Z5641,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z3022 57),Z6862,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z603 14),Z4216,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1605 u93 93),(R Z5170 u84 84),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2339,Z5788,Z2339,Z2339⟩,⟨Z3325,Z7048,Z3325,Z3325⟩⟩,⟨⟨(R u26 Z884 26),Z4515,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1758,Z5302,Z1758,Z1758⟩,⟨(R u108 Z2497 108),(R Z6322 u16 16),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3545,Z7241,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3611,(R Z7310 u28 28),(R u1 Z14 1)⟩,⟨Z942,Z4587,Z942,Z942⟩,⟨Z1814,Z5443,Z1814,Z1814⟩,⟨(R (R Z2582 u52 52) u58 58),Z6438,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨(R Z190 u84 84),Z3810,Z7597,(R Z190 u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z4815 u76 76) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1971 u118 118),(R Z5550 u93 93),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2863 117),Z6771,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4026 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,(R Z5094 u84 84),Z1391,Z1391⟩,⟨(R Z2161 u58 58),Z5682,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6902 u16 16),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4348,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1652,(R Z5224 u93 93),Z1652,Z1652⟩,⟨(R u126 Z2386 126),(R Z5971 u16 16),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3384,Z7090,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7416 u16 16),(R u65 Z31 65)⟩,⟨Z1023,Z4667,Z1023,Z1023⟩,⟨(R u116 Z1854 116),Z5466,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2638 u52 52),(R Z6538 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨Z270,Z3860,Z7715,Z270⟩,⟨(R Z1208 u56 56),(R Z4838 u76 76),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u71 Z2007 71),Z5590,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2938 57),(R Z6796 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4138 u84 84),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R Z5116 u84 84),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5712,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R Z3232 u64 64),(R Z6949 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4399 u93 93),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u65 Z1695 65),Z5250,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2430,Z6058,Z2430,Z2430⟩,⟨Z3445,(R Z7132 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R Z7469 u16 16),(R u65 Z63 65)⟩,⟨Z1089,(R (R Z4755 u76 76) u84 84),Z1089,Z1089⟩,⟨(R Z1897 u53 53),Z5501,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6650,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),Z3882,(R Z7762 u28 28),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z4866 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2053 u56 56),Z5612,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),(R Z6840 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4172 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1584,(R Z5141 u84 84),Z1584,Z1584⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5762,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6993 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4469,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1737,Z5272,Z1737,Z1737⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6194 u28 28),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3505,(R Z7178 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R Z7530 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),(R Z4778 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1940,(R Z5526 u93 93),Z1940,Z1940⟩,⟨(R u62 Z2790 62),Z6735,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3996 u76 76) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,(R Z5058 u84 84),Z1369,Z1369⟩,⟨(R u57 Z2100 57),Z5652,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3045 121),Z6882,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z618,Z4236,Z618,Z618⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5181 u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2346 u125 125),Z5822,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3333,(R Z7068 u16 16),Z3333,Z3333⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4528,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1762,(R Z5419 u93 93),Z1762,Z1762⟩,⟨Z2504,Z6354,Z2504,Z2504⟩,⟨Z3563,(R Z7252 u28 28),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7353 u28 28),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),Z4627,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,Z5448,Z1825,Z1825⟩,⟨(R u116 Z2589 116),Z6490,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3821,Z7615,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4820 u76 76) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1976 u118 118),(R Z5564 u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2868,(R Z6780 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z405 1),(R Z4042 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5100 u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u108 Z2173 108),Z5688,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u62 Z3182 62),Z6918,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u71 Z733 71),Z4364,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1656,(R Z5229 u93 93),Z1656,Z1656⟩,⟨Z2401,(R Z5990 u28 28),Z2401,Z2401⟩,⟨Z3390,Z7100,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z35,Z3663,(R Z7437 u16 16),Z35⟩,⟨(R Z1046 u53 53),Z4688,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 Z1859 108),Z5472,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2646 116),(R Z6566 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R Z295 u78 78),Z3864,(R Z7740 u28 28),(R Z295 u78 78)⟩,⟨Z1222,(R Z4843 u76 76),Z1222,Z1222⟩,⟨(R u71 Z2016 71),Z5596,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2942 57),Z6801,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4144 u84 84),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1556,(R Z5125 u84 84),Z1556,Z1556⟩,⟨(R u107 Z2233 107),Z5726,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3255,(R Z6961 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4414 u93 93),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u65 Z1703 65),Z5256,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2437,Z6078,Z2437,Z2437⟩,⟨Z3452,Z7145,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,Z7495,(R u65 Z67 65)⟩,⟨(R Z1101 u30 30),(R (R Z4760 u76 76) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1903 117),(R Z5510 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6713,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3895 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z4878 u76 76),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u120 Z2062 120),Z5626,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2963 121),(R Z6845 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4199 u93 93),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1589,(R Z5149 u84 84),Z1589,Z1589⟩,⟨Z2316,Z5768,Z2316,Z2316⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7001,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z864,Z4482,Z864,Z864⟩,⟨Z1746,Z5286,Z1746,Z1746⟩,⟨(R u108 Z2485 108),Z6230,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3519,(R (R Z7192 u16 16) u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z156,Z3762,(R Z7568 u28 28),Z156⟩,⟨Z1129,(R Z4800 u76 76),Z1129,Z1129⟩,⟨Z1949,(R Z5532 u93 93),Z1949,Z1949⟩,⟨(R (R Z2848 u53 53) u56 56),Z6741,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4003 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,(R Z5062 u84 84),Z1374,Z1374⟩,⟨(R u121 Z2117 121),Z5657,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6887,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4315 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1635,(R Z5208 u93 93),Z1635,Z1635⟩,⟨(R u62 Z2354 62),Z5831,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3351,(R (R Z7072 u16 16) u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z915 u90 90),Z4548,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1768,(R Z5424 u93 93),Z1768,Z1768⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6370,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3569,Z7267,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7398 u16 16),(R u65 Z22 65)⟩,⟨Z971,Z4644,Z971,Z971⟩,⟨Z1845,Z5454,Z1845,Z1845⟩,⟨(R Z2611 u118 118),Z6502,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R Z7689 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z4826 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),(R Z5570 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6785 u16 16),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4122 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5104 u84 84) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5696,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3202 126),(R Z6934 u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4377 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5236,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2409,Z6002,Z2409,Z2409⟩,⟨Z3427,Z7110,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3672,(R (R Z7446 u16 16) u28 28),(R u1 Z39 1)⟩,⟨(R u117 Z1062 117),Z4704,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u116 Z1863 116),Z5486,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2655,Z6598,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3874,(R Z7745 u28 28),(R u7 Z304 7)⟩,⟨(R Z1229 u84 84),(R Z4849 u76 76),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2022 71),Z5601,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6813,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4158 u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1560,(R Z5130 u84 84),Z1560,Z1560⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5736,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3259 u125 125),Z6966,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u1 Z823 1),Z4424,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1718,Z5261,Z1718,Z1718⟩,⟨Z2441,(R Z6131 u28 28),Z2441,Z2441⟩,⟨Z3477,Z7152,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,Z7515,(R u65 Z71 65)⟩,⟨Z1107,(R (R Z4766 u76 76) u84 84),Z1107,Z1107⟩,⟨Z1919,(R Z5515 u93 93),Z1919,Z1919⟩,⟨(R u117 Z2761 117),(R Z6721 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z330 71),Z3931,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1352,(R Z4884 u76 76),Z1352,Z1352⟩,⟨(R u120 Z2070 120),Z5632,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6853,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4211,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R Z1601 u93 93),(R Z5156 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2323,Z5777,Z2323,Z2323⟩,⟨Z3319,(R Z7038 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z877,Z4506,Z877,Z877⟩,⟨Z1752,Z5292,Z1752,Z1752⟩,⟨Z2489,(R Z6306 u16 16),Z2489,Z2489⟩,⟨Z3528,(R Z7205 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z160,Z3776,Z7583,Z160⟩,⟨(R u7 Z1139 7),(R Z4805 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1954,(R Z5537 u93 93),Z1954,Z1954⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6747,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4011 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,(R Z5067 u84 84),Z1379,Z1379⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5664,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6891 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u14 Z659 14),Z4328,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1640,Z5212,Z1640,Z1640⟩,⟨(R u62 Z2362 62),Z5845,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3357,(R Z7076 u16 16),Z3357,Z3357⟩⟩,⟨⟨Z921,Z4564,Z921,Z921⟩,⟨(R Z1789 u43 43),Z5431,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2547 121),Z6406,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z7295 u16 16),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7302 u16 16),(R u1 Z7 1)⟩,⟨Z938,Z4582,Z938,Z938⟩,⟨(R u107 Z1802 107),Z5437,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2570,Z6422,Z2570,Z2570⟩⟩,⟨⟨Z166,Z3784,(R Z7592 u28 28),Z166⟩,⟨(R u7 Z1148 7),(R Z4812 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1963,(R Z5545 u93 93),Z1963,Z1963⟩,⟨(R u120 Z2859 120),Z6761,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z386,(R Z4022 u76 76),Z386,Z386⟩,⟨Z1388,(R Z5090 u84 84),Z1388,Z1388⟩,⟨(R (R Z2157 u44 44) u58 58),Z5671,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6896,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4342,Z705,Z705⟩,⟨Z1646,Z5221,Z1646,Z1646⟩,⟨(R u126 Z2377 126),Z5954,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,Z7084,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R (R Z7413 u16 16) u28 28),(R u65 Z28 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4654,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1851,Z5462,Z1851,Z1851⟩,⟨(R Z2634 u52 52),Z6530,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z263,Z3854,Z7706,Z263⟩,⟨(R Z1205 u56 56),(R Z4832 u76 76),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1995 7),(R Z5586 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6792 u16 16),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4134 u84 84) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R (R Z5113 u84 84) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5709,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z6941 u16 16),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z794,(R Z4391 u93 93),Z794,Z794⟩,⟨(R u65 Z1689 65),Z5246,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u43 43),Z6030,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3437,(R Z7128 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R Z7463 u16 16),(R u1 Z44 1)⟩,⟨Z1082,(R (R Z4751 u76 76) u84 84),Z1082,Z1082⟩,⟨Z1893,Z5493,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6626,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),Z3879,(R Z7753 u28 28),(R u71 Z318 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4861 u76 76),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2041,Z5609,Z2041,Z2041⟩,⟨(R u121 Z2952 121),Z6833,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z496,(R Z4167 u84 84),Z496,Z496⟩,⟨Z1571,(R Z5137 u84 84),Z1571,Z1571⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5746,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6984,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4446,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1732,Z5269,Z1732,Z1732⟩,⟨(R (R Z2475 u44 44) u64 64),Z6178,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3500,Z7164,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,(R Z7524 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1116,(R Z4774 u76 76),Z1116,Z1116⟩,⟨Z1935,(R Z5522 u93 93),Z1935,Z1935⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6732,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3990 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),(R Z4893 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2078,Z5642,Z2078,Z2078⟩,⟨(R u57 Z3029 57),Z6864,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u14 Z605 14),Z4224,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1606,(R Z5171 u84 84),Z1606,Z1606⟩,⟨(R Z2342 u125 125),Z5817,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,(R Z7053 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z887,Z4516,Z887,Z887⟩,⟨Z1759,Z5305,Z1759,Z1759⟩,⟨(R u108 Z2498 108),(R Z6330 u16 16),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3546,(R Z7248 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7314,(R u1 Z15 1)⟩,⟨Z943,Z4588,Z943,Z943⟩,⟨Z1818,Z5444,Z1818,Z1818⟩,⟨(R (R Z2584 u52 52) u58 58),Z6446,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3811,Z7598,(R (R Z191 u76 76) u84 84)⟩,⟨(R u71 Z1163 71),(R (R Z4816 u76 76) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u118 118),(R Z5559 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2864 117),Z6772,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4027 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5095 u84 84),Z1392,Z1392⟩,⟨(R (R Z2162 u44 44) u58 58),Z5685,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6909,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4350,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1653,(R Z5225 u93 93),Z1653,Z1653⟩,⟨(R u126 Z2388 126),Z5974,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7096,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7418 u16 16),(R u65 Z32 65)⟩,⟨Z1025,Z4670,Z1025,Z1025⟩,⟨(R u108 Z1855 108),Z5467,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2642 116),(R Z6542 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z285,Z3861,(R Z7733 u28 28),Z285⟩,⟨Z1210,(R Z4839 u76 76),Z1210,Z1210⟩,⟨(R u71 Z2010 71),Z5591,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2939 57),Z6798,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4141 u84 84),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1553,(R Z5117 u84 84),Z1553,Z1553⟩,⟨(R u107 Z2226 107),Z5715,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3233 u64 64),Z6952,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4400 u93 93),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),Z5251,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2433 107),(R Z6062 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3446,(R Z7134 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R Z7474 u16 16),(R u65 Z64 65)⟩,⟨Z1092,(R (R Z4756 u76 76) u84 84),Z1092,Z1092⟩,⟨Z1899,Z5502,Z1899,Z1899⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6670,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z3883,Z7809,(R u71 Z322 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z4867 u76 76),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2054 u56 56),Z5615,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),(R Z6841 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4182 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1585,(R Z5142 u84 84),Z1585,Z1585⟩,⟨Z2295,Z5763,Z2295,Z2295⟩,⟨(R u126 Z3302 126),(R Z6994 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4470,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1738,Z5275,Z1738,Z1738⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),Z6202,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,⟨Z3506,(R Z7188 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,Z7539,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u118 118),(R Z4782 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1943,(R Z5527 u93 93),Z1943,Z1943⟩,⟨(R u62 Z2792 62),Z6737,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3998 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R (R Z5059 u84 84) u93 93),Z1370,Z1370⟩,⟨(R u57 Z2102 57),Z5653,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6884,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z625,Z4247,Z625,Z625⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5182 u84 84),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2347 u125 125),Z5826,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3337,(R Z7069 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4532,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1763,(R Z5420 u93 93),Z1763,Z1763⟩,⟨Z2507,Z6358,Z2507,Z2507⟩,⟨Z3564,(R Z7254 u28 28),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R Z7356 u28 28),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),Z4628,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1831,Z5449,Z1831,Z1831⟩,⟨(R u116 Z2590 116),(R Z6494 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R Z7633 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4821 u76 76) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,(R Z5565 u93 93),Z1977,Z1977⟩,⟨Z2869,(R Z6782 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z415 65),(R Z4043 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5101 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2175 108),Z5691,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u62 Z3191 62),(R Z6922 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4370 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1657,(R Z5233 u93 93),Z1657,Z1657⟩,⟨Z2403,(R Z5991 u28 28),Z2403,Z2403⟩,⟨Z3422,Z7101,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7439 u16 16),(R u1 Z36 1)⟩,⟨(R Z1049 u53 53),Z4692,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u116 Z1860 116),Z5481,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2647 116),Z6570,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z296,Z3866,(R Z7741 u28 28),Z296⟩,⟨(R u120 Z1223 120),(R Z4844 u76 76),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2018 71),Z5597,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),(R Z6808 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4146 u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨Z1557,(R Z5126 u84 84),Z1557,Z1557⟩,⟨(R u107 Z2234 107),Z5730,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3256,Z6963,Z3256,Z3256⟩⟩,⟨⟨Z811,(R Z4415 u93 93),Z811,Z811⟩,⟨(R u65 Z1704 65),Z5257,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2438 107),(R Z6110 u16 16),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3454,Z7146,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R Z7502 u28 28),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z4761 u76 76) u84 84),Z1103,Z1103⟩,⟨(R u117 Z1905 117),(R Z5511 u93 93),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6716 u16 16),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3903 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z4881 u76 76),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u120 Z2064 120),Z5627,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6847 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4200 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1597,(R Z5150 u84 84),Z1597,Z1597⟩,⟨Z2318,Z5769,Z2318,Z2318⟩,⟨(R u126 Z3306 126),Z7016,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u26 Z866 26),Z4486,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1749,Z5287,Z1749,Z1749⟩,⟨(R u108 Z2486 108),(R Z6294 u16 16),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3521,(R Z7194 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z157,Z3763,(R Z7578 u28 28),Z157⟩,⟨(R u7 Z1132 7),(R Z4801 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1950,(R Z5534 u93 93),Z1950,Z1950⟩,⟨(R (R Z2849 u53 53) u56 56),Z6742,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4004 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,(R Z5063 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z5658,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3057 121),Z6888,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4316 u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1637,Z5209,Z1637,Z1637⟩,⟨(R u62 Z2356 62),Z5837,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3352,(R Z7073 u16 16),Z3352,Z3352⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4550,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1771,(R Z5425 u93 93),Z1771,Z1771⟩,⟨(R u121 Z2541 121),Z6374,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z7278,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7400 u16 16),(R u65 Z23 65)⟩,⟨Z973,Z4647,Z973,Z973⟩,⟨(R u108 Z1846 108),Z5456,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2613,Z6506,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R Z7690 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z4827 u76 76),Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z5571 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2912 120),(R Z6786 u16 16),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4123 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5105 u84 84) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5697,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3203 126),(R (R Z6936 u16 16) u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4379 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5237,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2411,Z6006,Z2411,Z2411⟩,⟨Z3428,(R Z7118 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3674,(R (R Z7447 u16 16) u28 28),(R u1 Z40 1)⟩,⟨(R Z1070 u93 93),Z4707,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5487,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2656,Z6602,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R Z7747 u28 28),(R u7 Z308 7)⟩,⟨Z1235,(R Z4852 u76 76),Z1235,Z1235⟩,⟨(R u71 Z2023 71),Z5602,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6815,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4159 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1562,(R Z5131 u84 84),Z1562,Z1562⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5737,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3260 u125 125),(R Z6972 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z833,Z4431,Z833,Z833⟩,⟨Z1723,Z5262,Z1723,Z1723⟩,⟨(R u107 Z2444 107),Z6134,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3488,Z7153,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z7516,Z87⟩,⟨Z1108,(R (R Z4767 u76 76) u84 84),Z1108,Z1108⟩,⟨Z1924,(R Z5516 u93 93),Z1924,Z1924⟩,⟨(R u117 Z2764 117),Z6723,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z331 71),Z3966,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1358,(R Z4887 u76 76),Z1358,Z1358⟩,⟨(R u120 Z2072 120),Z5633,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4212,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1602 u93 93),(R Z5165 u84 84),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2326,Z5778,Z2326,Z2326⟩,⟨Z3321,Z7040,Z3321,Z3321⟩⟩,⟨⟨(R u26 Z878 26),Z4508,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z1755,Z5293,Z1755,Z1755⟩,⟨(R u108 Z2491 108),(R (R Z6310 u16 16) u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3530,(R Z7217 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z161,Z3778,(R Z7588 u28 28),Z161⟩,⟨(R u7 Z1141 7),(R Z4806 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1955,(R Z5540 u93 93),Z1955,Z1955⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6749 u16 16),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4017 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R Z5071 u84 84),Z1381,Z1381⟩,⟨(R u121 Z2126 121),Z5665,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,Z6892,Z3071,Z3071⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),Z4330,(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1641,Z5214,Z1641,Z1641⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5852,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3359,(R Z7077 u16 16),Z3359,Z3359⟩⟩,⟨⟨Z922,Z4567,Z922,Z922⟩,⟨(R Z1790 u43 43),Z5432,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),(R Z6410 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,(R (R Z7297 u16 16) u28 28),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3596,Z7308,(R u1 Z12 1)⟩,⟨Z940,Z4583,Z940,Z940⟩,⟨(R u107 Z1805 107),Z5441,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2579,Z6426,Z2579,Z2579⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3786,(R Z7594 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z4813 u76 76) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1965,(R Z5546 u93 93),Z1965,Z1965⟩,⟨(R u120 Z2860 120),(R Z6764 u16 16),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z387,(R Z4023 u76 76),Z387,Z387⟩,⟨Z1389,(R Z5091 u84 84),Z1389,Z1389⟩,⟨(R (R Z2159 u44 44) u58 58),Z5680,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6898,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z716 7),Z4343,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1649,(R Z5222 u93 93),Z1649,Z1649⟩,⟨(R u126 Z2380 126),Z5962,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,(R Z7085 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,(R Z7414 u16 16),(R u65 Z29 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4655,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5463,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R Z2635 u52 52),(R Z6534 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z266,Z3858,Z7707,Z266⟩,⟨(R Z1206 u56 56),(R Z4836 u76 76),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1996 7),Z5587,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z6793,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z436,(R (R Z4135 u84 84) u93 93),Z436,Z436⟩,⟨(R Z1472 u30 30),(R (R Z5114 u84 84) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5710,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3211,Z6946,Z3211,Z3211⟩⟩,⟨⟨Z804,(R Z4394 u93 93),Z804,Z804⟩,⟨(R u65 Z1692 65),Z5247,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2428 107),Z6031,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3439,(R Z7129 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R Z7465 u16 16),(R u1 Z45 1)⟩,⟨Z1086,(R (R Z4753 u76 76) u84 84),Z1086,Z1086⟩,⟨(R Z1894 u53 53),Z5497,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2694 116),Z6634,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3880,(R Z7754 u28 28),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z4862 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2048,Z5610,Z2048,Z2048⟩,⟨(R u121 Z2953 121),Z6834,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z499,(R Z4168 u84 84),Z499,Z499⟩,⟨Z1574,(R Z5138 u84 84),Z1574,Z1574⟩,⟨(R u108 Z2279 108),Z5752,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3293 126),Z6987,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4450,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z5270,Z1734,Z1734⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6182,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,⟨Z3501,Z7166,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R Z7525 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1119,(R Z4776 u76 76),Z1119,Z1119⟩,⟨Z1936,(R Z5524 u93 93),Z1936,Z1936⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6733 u16 16),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z3992 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R Z4896 u76 76),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2083,Z5645,Z2083,Z2083⟩,⟨(R u57 Z3031 57),Z6866,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4227,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5172 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),Z5818,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3327,Z7055,Z3327,Z3327⟩⟩,⟨⟨Z897,Z4524,Z897,Z897⟩,⟨Z1760,Z5312,Z1760,Z1760⟩,⟨(R u108 Z2499 108),(R Z6346 u16 16),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3547,(R Z7249 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7322 u28 28),(R u1 Z16 1)⟩,⟨Z961,Z4623,Z961,Z961⟩,⟨Z1819,Z5446,Z1819,Z1819⟩,⟨(R Z2585 u58 58),(R Z6454 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3816,Z7612,(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z4818 u76 76) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1974 u118 118),(R Z5560 u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2865 117),Z6776,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4030 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1393,(R Z5096 u84 84),Z1393,Z1393⟩,⟨(R u108 Z2164 108),Z5686,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6911,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4351,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R Z5227 u93 93),Z1654,Z1654⟩,⟨(R u126 Z2391 126),Z5978,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,(R Z7097 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3656,(R (R Z7434 u16 16) u28 28),(R u65 Z33 65)⟩,⟨Z1028,Z4671,Z1028,Z1028⟩,⟨Z1857,Z5468,Z1857,Z1857⟩,⟨(R u116 Z2643 116),(R Z6550 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z289,Z3862,(R Z7734 u28 28),Z289⟩,⟨(R u120 Z1212 120),(R Z4841 u76 76),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2012 71),Z5592,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2940 57),Z6799,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4142 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1554,(R Z5119 u84 84),Z1554,Z1554⟩,⟨(R u107 Z2230 107),Z5716,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),Z6953,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z808 u78 78),(R Z4403 u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1700 65),Z5252,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2434 107),(R Z6063 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3447,(R Z7136 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z4757 u76 76) u84 84),Z1095,Z1095⟩,⟨(R u117 Z1900 117),Z5508,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6678,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u26 Z1296 26),(R Z4876 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2055 u56 56),Z5616,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6842 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4196,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1586,(R Z5146 u84 84),Z1586,Z1586⟩,⟨Z2308,Z5766,Z2308,Z2308⟩,⟨(R u126 Z3303 126),(R Z6995 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z856 65),Z4472,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,Z5276,Z1743,Z1743⟩,⟨(R u108 Z2481 108),Z6206,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3509,(R Z7189 u16 16),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,Z7541,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u118 118),(R Z4783 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1945,(R Z5530 u93 93),Z1945,Z1945⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6738 u28 28),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4000 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,(R Z5060 u84 84),Z1372,Z1372⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5655,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z3048 121),Z6885,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z638,Z4248,Z638,Z638⟩,⟨Z1633,(R Z5185 u84 84),Z1633,Z1633⟩,⟨Z2348,Z5827,Z2348,Z2348⟩,⟨Z3339,(R Z7070 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R Z913 u84 84),Z4546,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1764,(R Z5421 u93 93),Z1764,Z1764⟩,⟨(R u57 Z2509 57),(R Z6362 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z7256 u28 28),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R Z7357 u28 28),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),Z4642,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5452,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2596,(R Z6495 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R Z7647 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z4824 u76 76) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),(R Z5566 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6783 u16 16) u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5102 u84 84) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u108 Z2177 108),Z5692,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6932 u16 16),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4371 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1658,(R Z5234 u93 93),Z1658,Z1658⟩,⟨Z2404,Z5994,Z2404,Z2404⟩,⟨Z3424,Z7102,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R (R Z7444 u16 16) u28 28),(R u1 Z37 1)⟩,⟨(R u117 Z1053 117),Z4702,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5482,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2649 116),Z6574,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z297 u78 78),Z3868,(R Z7742 u28 28),(R Z297 u78 78)⟩,⟨(R u120 Z1224 120),(R Z4847 u76 76),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2019 71),Z5598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z6810,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4150 u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1558,(R Z5127 u84 84),Z1558,Z1558⟩,⟨(R u107 Z2235 107),Z5731,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3257,Z6964,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z814 1),(R Z4419 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1706,Z5258,Z1706,Z1706⟩,⟨(R u107 Z2439 107),Z6114,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3456,Z7147,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,Z7506,(R u65 Z69 65)⟩,⟨Z1104,(R (R Z4762 u76 76) u84 84),Z1104,Z1104⟩,⟨(R u117 Z1911 117),(R Z5513 u93 93),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2757 117),Z6717,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z328 71),Z3915,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z4882 u76 76),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2067,Z5630,Z2067,Z2067⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6848,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z540 u76 76),Z4206,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1598,(R Z5151 u84 84),Z1598,Z1598⟩,⟨Z2319,Z5772,Z2319,Z2319⟩,⟨Z3317,Z7017,Z3317,Z3317⟩⟩,⟨⟨(R u26 Z873 26),Z4490,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1750,Z5290,Z1750,Z1750⟩,⟨(R u108 Z2487 108),(R Z6298 u16 16),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3524,(R Z7195 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z158,Z3764,Z7580,Z158⟩,⟨(R u7 Z1135 7),(R Z4802 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1951,(R Z5535 u93 93),Z1951,Z1951⟩,⟨(R Z2850 u56 56),Z6743,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4006 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1376,(R Z5065 u84 84),Z1376,Z1376⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5661,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6889,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z651 u93 93),Z4321,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1638,Z5210,Z1638,Z1638⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5841,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3353,(R Z7074 u16 16),Z3353,Z3353⟩⟩,⟨⟨Z917,Z4559,Z917,Z917⟩,⟨(R Z1787 u43 43),(R Z5429 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),Z6378,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,(R Z7293 u16 16),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R (R Z7401 u16 16) u28 28),(R u65 Z25 65)⟩,⟨Z976,Z4648,Z976,Z976⟩,⟨(R u116 Z1847 116),Z5457,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2629,Z6510,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R Z7692 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,(R Z4828 u76 76),Z1193,Z1193⟩,⟨(R u7 Z1990 7),(R Z5575 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2913 120),(R Z6787 u16 16),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4124 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5107 u84 84) u93 93),Z1461,Z1461⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5700,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6937 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4380 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z5239,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2415,Z6010,Z2415,Z2415⟩,⟨Z3430,Z7120,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,(R (R Z7448 u16 16) u28 28),(R u1 Z41 1)⟩,⟨Z1076,Z4730,Z1076,Z1076⟩,⟨Z1871,Z5488,Z1871,Z1871⟩,⟨Z2658,Z6606,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),Z3876,(R Z7748 u28 28),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4857 u76 76),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2030,Z5603,Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6819 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4162 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1563,(R Z5132 u84 84),Z1563,Z1563⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5741,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3261 u125 125),Z6976,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z840 65),Z4439,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1724,Z5263,Z1724,Z1724⟩,⟨(R u107 Z2446 107),Z6138,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3489,Z7155,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z7517,Z88⟩,⟨Z1110,(R (R Z4770 u76 76) u93 93),Z1110,Z1110⟩,⟨Z1925,(R Z5519 u93 93),Z1925,Z1925⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6725,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3978 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1359,(R Z4888 u76 76),Z1359,Z1359⟩,⟨(R u120 Z2073 120),Z5636,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z3019 57),Z6858,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z599,Z4213,Z599,Z599⟩,⟨(R Z1603 u93 93),(R Z5166 u84 84),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2332,Z5781,Z2332,Z2332⟩,⟨Z3322,(R Z7043 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z879 26),Z4509,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1756,Z5296,Z1756,Z1756⟩,⟨(R u108 Z2493 108),(R Z6314 u16 16),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3531,Z7220,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3780,(R Z7589 u28 28),Z162⟩,⟨(R u7 Z1143 7),(R Z4807 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1957,(R Z5541 u93 93),Z1957,Z1957⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6754 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4018 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,(R Z5072 u84 84),Z1384,Z1384⟩,⟨(R u121 Z2128 121),Z5666,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6893,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4331,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1642,Z5215,Z1642,Z1642⟩,⟨(R u62 Z2365 62),Z5855,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,(R Z7079 u16 16),Z3372,Z3372⟩⟩,⟨⟨Z926,Z4568,Z926,Z926⟩,⟨(R Z1791 u43 43),Z5433,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6411 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,(R Z7298 u16 16),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39148 ok39148)
